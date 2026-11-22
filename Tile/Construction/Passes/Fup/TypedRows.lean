/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.TypedTables
public import Tile.Construction.Passes.Fup.G4Anchor
import all Tile.Construction.Passes.Fup.TypedTables
import all Tile.Construction.Passes.Fup.G4Anchor
import all Tile.Construction.Passes.Fup.G4Faces
import all Tile.Construction.Passes.Fup.G4Length
import all Tile.Construction.Passes.Fup.TypedFamily
import all Tile.Construction.Passes.Fup.G4Codec
import all Tile.Construction.Passes.Fup.G4Rows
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
# Row numerals of the typed pass-`0` tables, by offset

`Tile.Construction.Passes.Fup.TypedTables.rowOf t` is the first index of `faces t` in `templates0`.
The templates are duplicate-free (`templates0_nodup`, from the anchor keys of
`Tile.Construction.Passes.Fup.G4Anchor.allT_nodup`), so a tile whose faces are those of template
tile `allT[k]` sits at row `k` (`rowOf_eq`).  The template tiles are the pieces in order
(`Tile.Construction.Passes.Fup.G4Faces.tilesP`: station `0`, station `1`'s bit-dependent tiles, the
route; parity `e` then `o`), so the rows a consumer names are piece positions:

* the launch tile `(-1,1,1)`, the head of every station: row `0` (`e`), `433` (`o`);
* the decision fork `(31,1,0)`, the last tile of every station: row `141` (`e`), `578` (`o`);
* the head of the route's tail `first` (`(0,2,0)` in its frame): row `208` (`e`), `651` (`o`).

Each is one comparison of a station tile with a station-`0` tile; `rowOf` is never evaluated.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR MoveR LR)
open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)
open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces
    passLab)
open Tile.Construction.Passes.Fup.G4Rows (portCode luLab)
open Tile.Construction.Passes.Fup.G4Codec (isLaunch)
open Tile.Construction.Passes.Fup.G4Length (stationBitDep_length_even stationBitDep_length_odd
    templates0_length)
open Tile.Construction.Passes.Fup.G4Faces (tilesP allT templates0_eq len_s0e len_s0o
    tilesP_length_even)
open Tile.Construction.Passes.Fup.G4Anchor (keyT rk afdC allT_nodup)
open Tile.Construction.Passes.Fup.TypedTables (rowOf rowOf_lt rowOf_link entOf stationT firstT segT
    headT
  stationT_link firstT_link segT_link headT_link stationT_mem route_mem)

/-! ## The templates are duplicate-free -/

/-- The anchor key read off a face list (`keyT t = keyF (faces t)`). -/
def keyF (r : List (Option FLab)) : ℕ :=
  7889 * rk (afdC fun i => portCode ((r.getD i none).map (passLab 0))) +
    (fun i => portCode ((r.getD i none).map (passLab 0)))
      (afdC fun i => portCode ((r.getD i none).map (passLab 0)))

theorem templates0_nodup : templates0.Nodup := by
  rw [templates0_eq]
  exact List.Nodup.of_map keyF (by rw [List.map_map]; exact allT_nodup)

/-- **The offset rule**: a tile with the faces of template tile `k` sits at row `k`. -/
theorem rowOf_eq {t u : PhysicalTile 3 FLab} (k : ℕ) (hu : allT[k]? = some u)
    (hf : faces u = faces t) :
    rowOf t = k := by
  have hget : templates0[k]? = some (faces t) := by
    rw [templates0_eq, List.getElem?_map, hu, ← hf]
    rfl
  have hk : k < templates0.length := by
    refine Nat.lt_of_not_le fun hc => ?_
    rw [List.getElem?_eq_none hc] at hget
    cases hget
  have hmem : faces t ∈ templates0 := List.mem_of_getElem? hget
  have hl := rowOf_lt t hmem
  have h1 := rowOf_link t hmem
  rw [List.getElem?_eq_getElem hl] at h1
  rw [List.getElem?_eq_getElem hk] at hget
  have e1 := Option.some.inj h1
  have e2 := Option.some.inj hget
  have hpw := List.pairwise_iff_getElem.mp templates0_nodup
  rcases Nat.lt_trichotomy (rowOf t) k with hlt | heq | hgt
  · exact absurd (e1.trans e2.symm) (hpw _ _ hl hk hlt)
  · exact heq
  · exact absurd (e2.trans e1.symm) (hpw _ _ hk hl hgt)

/-! ## Entries from one tile comparison -/

/-- The entry of move `o` (if any) is at cell `(x,y,z)`, and its tile has the faces of `u`. -/
def entCk {α : Type} (g : α → FLab) (dx x y z : ℤ) :
    Option (Position 3 × PhysicalTile 3 α) → Option (PhysicalTile 3 FLab) → Bool
  | some m, some u => decide (m.1 0 + dx = x ∧ m.1 1 = y ∧ m.1 2 = z) &&
                          decide (faces (relabel g m.2) = faces u)
  | _, _ => false

theorem entCk_spec {α : Type} (g : α → FLab) (dx x y z : ℤ) (k : ℕ)
    (o : Option (Position 3 × PhysicalTile 3 α)) (h : entCk g dx x y z o allT[k]? = true) :
    o.map (entOf dx g) = some (x, y, z, k) := by
  match o, hu : allT[k]?, h with
  | some m, some u, h =>
    simp only [entCk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1, h2⟩, hf⟩ := h
    show some (m.1 0 + dx, m.1 1, m.1 2, rowOf (relabel g m.2)) = some (x, y, z, k)
    rw [h0, h1, h2, rowOf_eq k hu hf.symm]
  | none, _, h => exact absurd h Bool.false_ne_true
  | some _, none, h => exact absurd h Bool.false_ne_true

/-! ## Piece positions in `allT` -/

/-- Row of the launch tile (head of station `0`). -/
def launchIdx : Parity → ℕ
  | .even => 0
  | .odd => 433

/-- Row of the head of the route's tail. -/
def resetIdx : Parity → ℕ
  | .even => 208
  | .odd => 651

theorem s0e_lt (i : ℕ) (h : i < 142) :
    (stationTiles .even false ++ (stationTiles .even true).filter tileBitDep)[i]? =
      (stationTiles .even false)[i]? :=
  List.getElem?_append_left (by rw [len_s0e]; exact h)

theorem s0o_lt (i : ℕ) (h : i < 146) :
    (stationTiles .odd false ++ (stationTiles .odd true).filter tileBitDep)[i]? =
      (stationTiles .odd false)[i]? :=
  List.getElem?_append_left (by rw [len_s0o]; exact h)

theorem allT_even (i : ℕ) (h : i < 433) : allT[i]? = (tilesP .even)[i]? :=
  List.getElem?_append_left (by rw [tilesP_length_even]; exact h)

theorem allT_odd (i : ℕ) : allT[433 + i]? = (tilesP .odd)[i]? := by
  unfold allT
  rw [List.getElem?_append_right (by rw [tilesP_length_even]; exact Nat.le_add_right 433 i),
    tilesP_length_even, Nat.add_sub_cancel_left]

/-- `allT` at an odd offset, with the index given as an equation (no numeral is unfolded). -/
theorem allT_odd' (i k : ℕ) (h : k = 433 + i) : allT[k]? = (tilesP .odd)[i]? := by
  subst h
  exact allT_odd i

theorem tilesP_station0 (p : Parity) (i : ℕ)
    (h : i < (stationTiles p false ++ (stationTiles p true).filter tileBitDep).length) :
    (tilesP p)[i]? = (stationTiles p false ++ (stationTiles p true).filter tileBitDep)[i]? :=
  List.getElem?_append_left h

theorem len_e01 : (stationTiles .even false ++ (stationTiles .even true).filter tileBitDep).length =
    208 := by
  rw [List.length_append, len_s0e, stationBitDep_length_even]

theorem len_o01 : (stationTiles .odd false ++ (stationTiles .odd true).filter tileBitDep).length =
    218 := by
  rw [List.length_append, len_s0o, stationBitDep_length_odd]

theorem tilesP_route (p : Parity) :
    (tilesP p)[(stationTiles p false ++ (stationTiles p true).filter tileBitDep).length]? =
      (routeTiles p)[0]? := by
  unfold tilesP
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]

theorem allT_launch : ∀ p : Parity, allT[launchIdx p]? = (stationTiles p false)[0]?
  | .even => by
    show allT[0]? = _
    rw [allT_even 0 (by decide),
      tilesP_station0 .even 0 (by rw [len_e01]; decide), s0e_lt 0 (by decide)]
  | .odd => by
    show allT[433]? = _
    rw [allT_odd' 0 433 (by omega),
      tilesP_station0 .odd 0 (by rw [len_o01]; decide), s0o_lt 0 (by decide)]

theorem allT_reset : ∀ p : Parity, allT[resetIdx p]? = (routeTiles p)[0]?
  | .even => by
    show allT[208]? = _
    rw [allT_even 208 (by decide), ← tilesP_route .even, len_e01]
  | .odd => by
    show allT[651]? = _
    rw [allT_odd' 218 651 (by omega), ← tilesP_route .odd, len_o01]

/-! ## The three row facts -/

/-- One comparison per station: its head is the launch tile at `(-1,1,1)`. -/
theorem launchCk (p : Parity) (b : Bool) :
    entCk (stL p b) 0 (-1) 1 1 (stationL p b b)[0]? (stationTiles p false)[0]? = true := by
  cases p <;> cases b <;> decide +kernel

/-- One comparison per parity: the tail's head sits at `(0,2,0)` in its frame. -/
theorem resetCk (p : Parity) :
    entCk (rtL p) (-31) 0 2 0 TR[0]? (routeTiles p)[0]? = true := by
  cases p <;> decide +kernel

theorem stationT_head (p : Parity) (b : Bool) :
    (stationT p b)[0]? = some ((-1 : ℤ), (1 : ℤ), (1 : ℤ), launchIdx p) := by
  unfold stationT
  rw [List.getElem?_map]
  exact entCk_spec _ _ _ _ _ _ _ (by rw [allT_launch]; exact launchCk p b)

theorem firstT_head (p : Parity) :
    (firstT p)[0]? = some ((0 : ℤ), (2 : ℤ), (0 : ℤ), resetIdx p) := by
  unfold firstT
  rw [List.getElem?_map]
  exact entCk_spec _ _ _ _ _ _ _ (by rw [allT_reset]; exact resetCk p)

/-! ## Every row is a template row -/

theorem row_lt_of_get {r : ℕ} {x : List (Option FLab)} (h : templates0[r]? = some x) : r < 876 := by
  rw [← templates0_length]
  refine Nat.lt_of_not_le fun hc => ?_
  rw [List.getElem?_eq_none hc] at h
  cases h

theorem stationT_row_lt (p : Parity) (b : Bool) : ∀ e ∈ stationT p b, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := stationT_link p b e he
  exact row_lt_of_get h

theorem firstT_row_lt (p : Parity) : ∀ e ∈ firstT p, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := firstT_link p e he
  exact row_lt_of_get h

theorem segT_row_lt (p : Parity) (east : Bool) : ∀ e ∈ segT p east, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := segT_link p east e he
  exact row_lt_of_get h

theorem headT_row_lt (p : Parity) : ∀ e ∈ headT p, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := headT_link p e he
  exact row_lt_of_get h

/-! ## The launch rows `432`, `875` and the LU rows `0`, `433`

A row fixes the tile's faces (`rowOf_faces`), so a tile whose face `i` differs from template `k`'s
face `i` is not at row `k` (`rowOf_ne_of`).  Templates `432`/`875` (the head's last tile) carry a
launch label on `zp`, templates `0`/`433` (the launch tile) the LU input on `zm` (one tile check
each).  No station label is a launch (`stL` is a GLab label), no route label but `.launch` is
(`isLaunch_rtL`), and no route label is an LU input (`rtL_ne_lu`): so no body tile sits at a launch
row, and no route tile at an LU row.  Of the station tiles only the launch tile `(-1,1,1)` carries
an LU input (`luPosB`, one check per station). -/

theorem rowOf_faces {t u : PhysicalTile 3 FLab} {k : ℕ} (hmem : faces t ∈ templates0)
    (h : rowOf t = k) (hu : allT[k]? = some u) : faces u = faces t := by
  have h1 := rowOf_link t hmem
  rw [h, templates0_eq, List.getElem?_map, hu] at h1
  exact Option.some.inj h1

theorem rowOf_ne_of {t u : PhysicalTile 3 FLab} {k i : ℕ} (hmem : faces t ∈ templates0)
    (hu : allT[k]? = some u) (hne : (faces t).getD i none ≠ (faces u).getD i none) : rowOf t ≠ k :=
  fun h => hne (by rw [rowOf_faces hmem h hu])

theorem allT_route (p : Parity) (i : ℕ) (hi : i < 225) : allT[resetIdx p + i]? =
    (routeTiles p)[i]? := by
  cases p
  · show allT[208 + i]? = _
    rw [allT_even (208 + i) (by omega)]
    unfold tilesP
    rw [List.getElem?_append_right (by rw [len_e01]; omega), len_e01, Nat.add_sub_cancel_left]
  · rw [show resetIdx .odd + i = 433 + (218 + i) by show 651 + i = 433 + (218 + i); omega, allT_odd]
    unfold tilesP
    rw [List.getElem?_append_right (by rw [len_o01]; omega), len_o01, Nat.add_sub_cancel_left]

/-- Row of the head's last tile. -/
def lastIdx (p : Parity) : ℕ := resetIdx p + 224

/-- Face `i` of a tile, if it is the label `x`-test. -/
def faceB (i : ℕ) (f : FLab → Bool) : Option (PhysicalTile 3 FLab) → Bool
  | some u => match (faces u).getD i none with
    | some x => f x
    | none => false
  | none => false

theorem faceB_spec {i : ℕ} {f : FLab → Bool} {o : Option (PhysicalTile 3 FLab)}
    (h : faceB i f o = true) :
    ∃ u, o = some u ∧ ∃ x, (faces u).getD i none = some x ∧ f x = true := by
  match o, h with
  | some u, h =>
    refine ⟨u, rfl, ?_⟩
    cases hx : (faces u).getD i none with
    | none => simp only [faceB, hx, Bool.false_eq_true] at h
    | some x =>
      simp only [faceB, hx] at h
      exact ⟨x, rfl, h⟩
  | none, h => cases h

theorem lastCk (p : Parity) : faceB 5 isLaunch (routeTiles p)[224]? = true := by
  cases p <;> decide +kernel

/-- The LU input of either parity. -/
def isLUd (x : FLab) : Bool := decide (x = luLab .even) || decide (x = luLab .odd)

theorem launchCkLU (p : Parity) : faceB 4 isLUd (stationTiles p false)[0]? = true := by
  cases p <;> decide +kernel

theorem isLaunch_rtL (p : Parity) (l : LR) (hl : l ≠ .launch) : isLaunch (rtL p l) = false := by
  unfold rtL
  split
  · rfl
  · cases l <;> first | rfl | exact absurd rfl hl

/-- A reader `lo` label (the LU input is one). -/
def isLoLab : FLab → Bool
  | .inl (.rdr _ _ (.lo _ _)) => true
  | _ => false

theorem rtL_ne_lu (p : Parity) (l : LR) : isLUd (rtL p l) = false := by
  have hlo : isLoLab (rtL p l) = false := by
    unfold rtL
    split
    · rfl
    · rfl
  have hne : ∀ q : Parity, rtL p l ≠ luLab q := fun q h => by
    have h' := congrArg isLoLab h
    rw [hlo] at h'
    cases h'
  unfold isLUd
  rw [decide_eq_false (hne .even), decide_eq_false (hne .odd)]
  rfl

/-- No move of a body route piece carries the launch label on `zp`. -/
def noLaunchB (l : List MoveR) : Bool := l.all fun m => decide (m.2 zp ≠ some LR.launch)

theorem noLaunch_TR : noLaunchB TR = true := by decide +kernel
theorem noLaunch_LoR (east : Bool) : noLaunchB (LoR east) = true := by cases east <;> decide +kernel
theorem noLaunch_WR : noLaunchB WR = true := by decide +kernel
theorem noLaunch_HR : noLaunchB HR.dropLast = true := by decide +kernel

theorem noLaunch_of {l : List MoveR} (h : noLaunchB l = true) {m : MoveR} (hm : m ∈ l) :
    m.2 zp ≠ some LR.launch :=
  of_decide_eq_true (List.all_eq_true.mp h m hm)

/-- A launch template's `zp` face is not that of a tile without launch labels. -/
theorem rowOf_ne_last {t : PhysicalTile 3 FLab} (p : Parity) (hmem : faces t ∈ templates0)
    (ht : ∀ y, (faces t).getD 5 none = some y → isLaunch y = false) : rowOf t ≠ lastIdx p := by
  obtain ⟨u, hu, x, hx, hl⟩ := faceB_spec (lastCk p)
  rw [← allT_route p 224 (by decide)] at hu
  refine rowOf_ne_of (i := 5) hmem hu ?_
  rw [hx]
  intro h
  rw [ht x h] at hl
  cases hl

theorem rowOf_ne_launch {t : PhysicalTile 3 FLab} (p : Parity) (hmem : faces t ∈ templates0)
    (ht : ∀ y, (faces t).getD 4 none = some y → isLUd y = false) : rowOf t ≠ launchIdx p := by
  obtain ⟨u, hu, x, hx, hl⟩ := faceB_spec (launchCkLU p)
  rw [← allT_launch p] at hu
  refine rowOf_ne_of (i := 4) hmem hu ?_
  rw [hx]
  intro h
  rw [ht x h] at hl
  cases hl

theorem st_noLaunch (p : Parity) (b : Bool) (t' : PhysicalTile 3
    Tile.Construction.Passes.Lift.Lift1J.LL) :
    ∀ y, (faces (relabel (stL p b) t')).getD 5 none = some y → isLaunch y = false := by
  intro y hy
  change (t' zp).map (stL p b) = some y at hy
  cases hl : t' zp with
  | none => rw [hl] at hy; cases hy
  | some l => rw [hl] at hy; cases hy; rfl

theorem rt_noLaunch (p : Parity) (m : MoveR) (hm : m.2 zp ≠ some LR.launch) :
    ∀ y, (faces (relabel (rtL p) m.2)).getD 5 none = some y → isLaunch y = false := by
  intro y hy
  change (m.2 zp).map (rtL p) = some y at hy
  cases hl : m.2 zp with
  | none => rw [hl] at hy; cases hy
  | some l =>
    rw [hl] at hy
    cases hy
    exact isLaunch_rtL p l fun h => hm (by rw [hl, h])

theorem rt_noLU (p : Parity) (t' : PhysicalTile 3 LR) :
    ∀ y, (faces (relabel (rtL p) t')).getD 4 none = some y → isLUd y = false := by
  intro y hy
  change (t' zm).map (rtL p) = some y at hy
  cases hl : t' zm with
  | none => rw [hl] at hy; cases hy
  | some l => rw [hl] at hy; cases hy; exact rtL_ne_lu p l

/-- Both launch rows, for a tile without launch labels on `zp`. -/
theorem rowOf_ne_lasts {t : PhysicalTile 3 FLab} (hmem : faces t ∈ templates0)
    (ht : ∀ y, (faces t).getD 5 none = some y → isLaunch y = false) :
    rowOf t ≠ 432 ∧ rowOf t ≠ 875 :=
  ⟨rowOf_ne_last .even hmem ht, rowOf_ne_last .odd hmem ht⟩

theorem stationT_row_ne (p : Parity) (b : Bool) :
    ∀ e ∈ stationT p b, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠ 875 := by
  intro e he
  obtain ⟨m, hm, rfl, _⟩ := stationT_link p b e he
  exact rowOf_ne_lasts (stationT_mem p b m hm) (st_noLaunch p b m.2)

theorem route_mem_TR (p : Parity) {m : MoveR} (hm : m ∈ TR) : faces (relabel (rtL p) m.2) ∈
    templates0 :=
  route_mem p m (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hm))))

theorem route_mem_seg (p : Parity) (east : Bool) {m : MoveR} (hm : m ∈ LoR east ++ WR) :
    faces (relabel (rtL p) m.2) ∈ templates0 :=
  route_mem p m (by
    simp only [List.mem_append] at hm ⊢
    cases east <;> rcases hm with hm | hm <;> simp [hm])

theorem route_mem_HR (p : Parity) {m : MoveR} (hm : m ∈ HR) : faces (relabel (rtL p) m.2) ∈
    templates0 :=
  route_mem p m (by simp only [List.mem_append]; exact Or.inr hm)

theorem firstT_row_ne (p : Parity) : ∀ e ∈ firstT p, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠ 875 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact rowOf_ne_lasts (route_mem_TR p hm) (rt_noLaunch p m (noLaunch_of noLaunch_TR hm))

theorem segT_row_ne (p : Parity) (east : Bool) : ∀ e ∈ segT p east, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠
    875 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  have hn : m.2 zp ≠ some LR.launch := by
    rcases List.mem_append.mp hm with h | h
    · exact noLaunch_of (noLaunch_LoR east) h
    · exact noLaunch_of noLaunch_WR h
  exact rowOf_ne_lasts (route_mem_seg p east hm) (rt_noLaunch p m hn)

theorem mem_dropLast_map {α β : Type} (f : α → β) :
    ∀ (l : List α) {b : β}, b ∈ (l.map f).dropLast → ∃ a ∈ l.dropLast, f a = b
  | [], b, h => by
    change b ∈ [] at h
    cases h
  | [_], b, h => by
    change b ∈ [] at h
    cases h
  | a :: a' :: l, b, h => by
    change b ∈ f a :: ((a' :: l).map f).dropLast at h
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨a, ?_, rfl⟩
      show a ∈ a :: (a' :: l).dropLast
      exact List.mem_cons.mpr (Or.inl rfl)
    · obtain ⟨c, hc, rfl⟩ := mem_dropLast_map f (a' :: l) h
      refine ⟨c, ?_, rfl⟩
      show c ∈ a :: (a' :: l).dropLast
      exact List.mem_cons_of_mem _ hc

theorem headT_dropLast_row_ne (p : Parity) :
    ∀ e ∈ (headT p).dropLast, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠ 875 := by
  intro e he
  unfold headT at he
  obtain ⟨m, hm, rfl⟩ := mem_dropLast_map _ HR he
  exact rowOf_ne_lasts (route_mem_HR p (List.dropLast_subset _ hm))
    (rt_noLaunch p m (noLaunch_of noLaunch_HR hm))

/-- No route tile sits at an LU row. -/
theorem route_row_ne_lu (p : Parity) (m : MoveR) (hmem : faces (relabel (rtL p) m.2) ∈ templates0) :
    rowOf (relabel (rtL p) m.2) ≠ 0 ∧ rowOf (relabel (rtL p) m.2) ≠ 433 :=
  ⟨rowOf_ne_launch .even hmem (rt_noLU p m.2), rowOf_ne_launch .odd hmem (rt_noLU p m.2)⟩

theorem firstT_row_ne_lu (p : Parity) : ∀ e ∈ firstT p, e.2.2.2 ≠ 0 ∧ e.2.2.2 ≠ 433 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact route_row_ne_lu p m (route_mem_TR p hm)

theorem segT_row_ne_lu (p : Parity) (east : Bool) : ∀ e ∈ segT p east, e.2.2.2 ≠ 0 ∧ e.2.2.2 ≠
    433 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact route_row_ne_lu p m (route_mem_seg p east hm)

theorem headT_row_ne_lu (p : Parity) : ∀ e ∈ headT p, e.2.2.2 ≠ 0 ∧ e.2.2.2 ≠ 433 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact route_row_ne_lu p m (route_mem_HR p hm)

/-- Of a station's moves only the launch at `(-1,1,1)` has an LU input on `zm`. -/
def luPosB (p : Parity) (b : Bool) : Bool :=
  (stationL p b b).all fun m => match m.2 zm with
    | some l => !isLUd (stL p b l) || decide (m.1 0 = -1 ∧ m.1 1 = 1 ∧ m.1 2 = 1)
    | none => true

theorem luPos_all (p : Parity) (b : Bool) : luPosB p b = true := by
  cases p <;> cases b <;> decide +kernel

/-- A station entry at an LU row is the launch tile `(-1,1,1)`. -/
theorem stationT_lu_cell (p : Parity) (b : Bool) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ stationT p b)
    (hr : e.2.2.2 = 0 ∨ e.2.2.2 = 433) : e.1 = -1 ∧ e.2.1 = 1 ∧ e.2.2.1 = 1 := by
  obtain ⟨m, hm, rfl, _⟩ := stationT_link p b e he
  have hmem := stationT_mem p b m hm
  -- the tile's `zm` face is the LU input of the template at its row
  have hlu : ∃ y, (faces (relabel (stL p b) m.2)).getD 4 none = some y ∧ isLUd y = true := by
    have key : ∀ q : Parity, rowOf (relabel (stL p b) m.2) = launchIdx q →
        ∃ y, (faces (relabel (stL p b) m.2)).getD 4 none = some y ∧ isLUd y = true := by
      intro q hq
      obtain ⟨u, hu, x, hx, hl⟩ := faceB_spec (launchCkLU q)
      rw [← allT_launch q] at hu
      rw [← rowOf_faces hmem hq hu]
      exact ⟨x, hx, hl⟩
    rcases hr with h | h
    · exact key .even h
    · exact key .odd h
  obtain ⟨y, hy, hl⟩ := hlu
  change (m.2 zm).map (stL p b) = some y at hy
  have hc := List.all_eq_true.mp (luPos_all p b) m hm
  cases hz : m.2 zm with
  | none => rw [hz] at hy; cases hy
  | some l =>
    rw [hz] at hy
    cases hy
    rw [hz] at hc
    simp only [hl, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
    refine ⟨?_, hc.2.1, hc.2.2⟩
    show m.1 0 + 0 = -1
    rw [Int.add_zero]
    exact hc.1

end Tile.Construction.Passes.Fup.TypedRows
