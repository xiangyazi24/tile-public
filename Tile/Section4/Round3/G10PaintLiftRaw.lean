/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.G10PaintLiftStation
public import Tile.Section4.Round3.G10PaintLiftRoute

@[expose] public section


/-!
# G10 paint, LIFT keyed route: the unsheared local route and its spellings

`R5Lift1RouteJ` mirrors the LIFT_1 keyed route with context-free labels `LR`
and proves `shearedRoute_eq`: the sheared source route is the sheared local
route `routeR n` spelled by `spellR p k`.  The copy passes LIFT_2/3
(`LiftCopyR5Family`) use the **same** local route with a different spelling
(`copySpell`, and the pass's own launch on the last tile), so the spelling
has to be a parameter.  This module provides:

* `rawR n`: the unsheared local route (tail block, `n` segments, head);
  `routePieceN_raw`: the source LIFT_1 route is `rawR n` spelled by
  `spellR p k`.
* `shear_rawR`: for **any** base spelling, the shear of the spelled `rawR n`
  is the spelled `routeR n` (the proof of `shearedRoute_eq`, with the
  spelling abstracted; the shear commutes with spelling by
  `shearMoves_relabelR`).
* `clean_blocks`, `launch_blocks` (kernel-checked on the five fixed blocks):
  no raw tile carries a shear or missing label, and the launch label
  `.launch` occurs only on the `+z` face of the head's last tile.  Hence two
  spellings that agree off `.launch` give the same raw tiles except for that
  face (`relabel_rawInit`), which is what `LiftCopyR5Family.setLastLaunch`
  overrides (`setLastLaunch_append`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.G10PaintLiftRaw

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.LiftLft1R5Shear (shearMoves setFace)
open Tile.Section4.U4.LiftLft1R5Route (RouteKey routePieceN)
open Tile.Section4.Round3.R5OutBtermLiftJ (P dirs mem_dirs)
open Tile.Section4.Round3.R5Lift1J (Parity relabel relabelMove relabel_relabel tx shearMoves_tx)
open Tile.Section4.Round3.R5Lift1RouteJ (LR MoveR spellWR baseR spellR txR TR LoR WR HR routeR
  tailPieceR tailForkTileR lowerPieceR westPieceR westTileR middleForkTileR headPieceR
  serialPiece_eq tailPiece_eq headPiece_eq tailForkTile_eq TB LoB WB HB routePieceN_blocks
  lowR_blocks Low_of_lowR head_of_headLowR below_WR shear_flatMap shear_app shear_id Low_tx
  Low_append Low shearMoves_relabelR)
open Tile.Section4.Round3.G10PaintChain

noncomputable section

/-! ## 1. The unsheared local route -/

/-- The unsheared tail block: the reset tail and the tail fork, frame `x = 31`. -/
def TBr : List MoveR := tailPieceR 31 ++ [(pos 31 8 5, tailForkTileR)]

/-- The unsheared lower path of a segment, frame `x = 31`. -/
def LoBr (first : Bool) : List MoveR := lowerPieceR first 31

/-- **The unsheared local route** over `n` stations: the tail block at the last
station, the segments (lower path, west chain, middle fork) at `32 i`, the head. -/
def rawR (n : ℕ) : List MoveR :=
  TBr.map (txR (32 * (n : ℤ) - 32)) ++
    (List.range n).reverse.flatMap (fun i =>
      (LoBr (decide (i + 1 = n)) ++ WR).map (txR (32 * (i : ℤ)))) ++
    headPieceR

/-- Spelling commutes with the `x`-shift. -/
theorem tx_relabel (g : LR → String) (d : ℤ) (X : List MoveR) :
    (X.map (txR d)).map (relabelMove g) = (X.map (relabelMove g)).map (tx d) := by
  simp only [List.map_map]
  rfl

/-- The spelled raw route, block by block. -/
theorem rawR_map (g : LR → String) (n : ℕ) :
    (rawR n).map (relabelMove g) =
      (TBr.map (relabelMove g)).map (tx (32 * (n : ℤ) - 32)) ++
        (List.range n).reverse.flatMap (fun i =>
          ((LoBr (decide (i + 1 = n))).map (relabelMove g) ++ WR.map (relabelMove g)).map
            (tx (32 * (i : ℤ)))) ++
        headPieceR.map (relabelMove g) := by
  simp only [rawR, List.map_append, List.map_flatMap, tx_relabel]

/-! ## 2. The source LIFT_1 route is the spelled raw route -/

theorem TB_eq (p : Parity) (k : RouteKey) : TB p k = TBr.map (relabelMove (spellR p k)) := by
  simp [TB, TBr, tailPiece_eq, tailForkTile_eq, relabelMove]

theorem LoB_eq (p : Parity) (k : RouteKey) (f : Bool) :
    LoB p k f = (LoBr f).map (relabelMove (spellR p k)) := by
  simp only [LoB, LoBr, LiftLft1R5Route.lowerPiece, lowerPieceR, ← serialPiece_eq]
  rfl

theorem WB_eq (p : Parity) (k : RouteKey) : WB p k = WR.map (relabelMove (spellR p k)) := by
  simp only [WB, WR, List.map_append, LiftLft1R5Route.westPiece, westPieceR, List.map_map]
  congr 1
  · congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [LiftLft1R5Route.westTile, westTileR, relabel]
    split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [LiftLft1R5Route.middleForkTile, middleForkTileR, relabel]
    split_ifs <;> rfl

/-- **The source LIFT_1 route is the raw route spelled by `spellR p k`.** -/
theorem routePieceN_raw (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) :
    routePieceN p k n = (rawR n).map (relabelMove (spellR p k)) := by
  rw [routePieceN_blocks p k n hn, rawR_map, TB_eq, WB_eq,
    show HB p k = headPieceR.map (relabelMove (spellR p k)) from headPiece_eq p k]
  simp only [LoB_eq]

/-! ## 3. The shear of a spelled raw route -/

/-- The sheared tail block, at any shift. -/
theorem shear_TB (base : LR → String) (d : ℤ) :
    shearMoves ((TBr.map (relabelMove (spellWR base))).map (tx d)) =
      (TR.map (txR d)).map (relabelMove (spellWR base)) := by
  rw [shearMoves_tx, shearMoves_relabelR base, tx_relabel]
  rfl

/-- The sheared segment (lower path, west chain, middle fork), at any shift. -/
theorem shear_seg (base : LR → String) (f : Bool) (d : ℤ) :
    shearMoves (((LoBr f).map (relabelMove (spellWR base))).map (tx d) ++
        (WR.map (relabelMove (spellWR base))).map (tx d)) =
      ((LoR f).map (txR d)).map (relabelMove (spellWR base)) ++
        (WR.map (txR d)).map (relabelMove (spellWR base)) := by
  obtain ⟨-, l2, l3, l4, -⟩ := lowR_blocks
  have LLo : Low ((LoBr f).map (relabelMove (spellWR base))) := by
    cases f
    · exact Low_of_lowR _ _ l3
    · exact Low_of_lowR _ _ l2
  have LW : Low (WR.map (relabelMove (spellWR base))) := Low_of_lowR _ _ l4
  have hWlow : ∀ m ∈ WR.map (relabelMove (spellWR base)), m.1 1 < 13 := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact below_WR x hx
  rw [← List.map_append, shearMoves_tx, shear_app LLo LW.1, shear_id _ hWlow,
    shearMoves_relabelR base, tx_relabel, tx_relabel, List.map_append]
  rfl

/-- The sheared head. -/
theorem shear_head (base : LR → String) :
    shearMoves (headPieceR.map (relabelMove (spellWR base))) =
      HR.map (relabelMove (spellWR base)) := by
  rw [shearMoves_relabelR base]
  rfl

/-- **The shear of the spelled raw route is the spelled sheared route**, for any
base spelling (`R5Lift1RouteJ.shearedRoute_eq` with the spelling abstracted). -/
theorem shear_rawR (base : LR → String) (n : ℕ) :
    shearMoves ((rawR n).map (relabelMove (spellWR base))) =
      (routeR n).map (relabelMove (spellWR base)) := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lowR_blocks
  have LT : Low (TBr.map (relabelMove (spellWR base))) := Low_of_lowR _ _ l1
  have LLo : ∀ f, Low ((LoBr f).map (relabelMove (spellWR base))) := by
    intro f
    cases f
    · exact Low_of_lowR _ _ l3
    · exact Low_of_lowR _ _ l2
  have LW : Low (WR.map (relabelMove (spellWR base))) := Low_of_lowR _ _ l4
  have LH : ∀ b B, headPieceR.map (relabelMove (spellWR base)) = b :: B → b.1 1 < 13 :=
    head_of_headLowR _ _ l5
  have hseg := shear_flatMap (fun i =>
      ((LoBr (decide (i + 1 = n))).map (relabelMove (spellWR base)) ++
        WR.map (relabelMove (spellWR base))).map (tx (32 * (i : ℤ))))
    (fun i => Low_tx (Low_append (LLo _) LW) _) (List.range n).reverse
  rw [rawR_map, shear_app (Low_append (Low_tx LT _) hseg.2) LH, shear_app (Low_tx LT _) hseg.2.1,
    hseg.1, shear_TB, shear_head]
  simp only [routeR, List.map_append, List.map_flatMap, shear_seg]

/-! ## 4. Clean tiles and the launch label -/

/-- A local label that is neither a shear bridge label nor the missing marker. -/
def cleanL : LR → Bool
  | .shear _ _ => false
  | .missing => false
  | _ => true

/-- Every face of the tile is blank or clean. -/
def cleanTile (t : PhysicalTile 3 LR) : Bool := dirs.all fun e => (t e).all cleanL

/-- No face of the tile carries the launch label. -/
def noLaunch (t : PhysicalTile 3 LR) : Bool := dirs.all fun e => decide (t e ≠ some LR.launch)

/-- The launch label is exactly on the `+z` face. -/
def launchZp (t : PhysicalTile 3 LR) : Bool :=
  dirs.all fun e => decide ((t e = some LR.launch) ↔ e = zp)

/-- **The five raw blocks are clean** (no shear or missing label), kernel-checked. -/
theorem clean_blocks :
    TBr.all (fun m => cleanTile m.2) = true ∧ (LoBr true).all (fun m => cleanTile m.2) = true ∧
    (LoBr false).all (fun m => cleanTile m.2) = true ∧ WR.all (fun m => cleanTile m.2) = true ∧
    headPieceR.all (fun m => cleanTile m.2) = true := by
  decide

/-- **The launch label occurs only on the head's last tile, on `+z`**, kernel-checked. -/
theorem launch_blocks :
    TBr.all (fun m => noLaunch m.2) = true ∧ (LoBr true).all (fun m => noLaunch m.2) = true ∧
    (LoBr false).all (fun m => noLaunch m.2) = true ∧ WR.all (fun m => noLaunch m.2) = true ∧
    headPieceR.dropLast.all (fun m => noLaunch m.2) = true ∧
    headPieceR.getLast?.all (fun m => launchZp m.2) = true := by
  decide

theorem headPieceR_ne : headPieceR ≠ [] := by
  intro h
  have : headPieceR.length = 0 := by rw [h]; rfl
  exact absurd this (by decide)

/-- The spelling of a clean label is its base spelling. -/
theorem spellWR_clean (base : LR → String) (l : LR) (hl : cleanL l = true) :
    spellWR base l = base l := by
  cases l <;> first | rfl | (simp [cleanL] at hl)

/-- Two spellings that agree on the clean labels of a clean tile relabel it alike. -/
theorem relabel_clean {g g' : LR → String} (t : PhysicalTile 3 LR) (ht : cleanTile t = true)
    (hgg' : ∀ l, cleanL l = true → g l = g' l) : relabel g t = relabel g' t := by
  funext e
  have he := List.all_eq_true.mp ht e (mem_dirs e)
  simp only [relabel]
  cases h : t e with
  | none => rfl
  | some l =>
      rw [h] at he
      simp only [Option.all_some] at he
      simp [hgg' l he]

/-- The tiles of the raw route minus the head's last tile. -/
def rawInit (n : ℕ) : List MoveR :=
  TBr.map (txR (32 * (n : ℤ) - 32)) ++
    (List.range n).reverse.flatMap (fun i =>
      (LoBr (decide (i + 1 = n)) ++ WR).map (txR (32 * (i : ℤ)))) ++
    headPieceR.dropLast

theorem rawR_split (n : ℕ) :
    rawR n = rawInit n ++ [headPieceR.getLast headPieceR_ne] := by
  simp only [rawR, rawInit, List.append_assoc, List.dropLast_append_getLast]

/-- Every tile of `rawInit n` is a tile of one of the fixed blocks. -/
theorem mem_rawInit (n : ℕ) (m : MoveR) (hm : m ∈ rawInit n) :
    ∃ x ∈ TBr ++ LoBr true ++ LoBr false ++ WR ++ headPieceR.dropLast, x.2 = m.2 := by
  simp only [rawInit, List.mem_append, List.mem_flatMap, List.mem_map] at hm
  rcases hm with (⟨x, hx, rfl⟩ | ⟨i, -, x, hx, rfl⟩) | hx
  · exact ⟨x, by simp [hx], rfl⟩
  · rcases hx with hx | hx
    · cases h : decide (i + 1 = n)
      · rw [h] at hx; exact ⟨x, by simp [hx], rfl⟩
      · rw [h] at hx; exact ⟨x, by simp [hx], rfl⟩
    · exact ⟨x, by simp [hx], rfl⟩
  · exact ⟨m, by simp [hx], rfl⟩

theorem rawInit_clean (n : ℕ) (m : MoveR) (hm : m ∈ rawInit n) : cleanTile m.2 = true := by
  obtain ⟨x, hx, hxm⟩ := mem_rawInit n m hm
  rw [← hxm]
  obtain ⟨c1, c2, c3, c4, c5⟩ := clean_blocks
  simp only [List.mem_append] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact List.all_eq_true.mp c1 x hx
  · exact List.all_eq_true.mp c2 x hx
  · exact List.all_eq_true.mp c3 x hx
  · exact List.all_eq_true.mp c4 x hx
  · exact List.all_eq_true.mp c5 x (List.mem_of_mem_dropLast hx)

theorem rawInit_noLaunch (n : ℕ) (m : MoveR) (hm : m ∈ rawInit n) : noLaunch m.2 = true := by
  obtain ⟨x, hx, hxm⟩ := mem_rawInit n m hm
  rw [← hxm]
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := launch_blocks
  simp only [List.mem_append] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact List.all_eq_true.mp c1 x hx
  · exact List.all_eq_true.mp c2 x hx
  · exact List.all_eq_true.mp c3 x hx
  · exact List.all_eq_true.mp c4 x hx
  · exact List.all_eq_true.mp c5 x hx

theorem last_clean : cleanTile (headPieceR.getLast headPieceR_ne).2 = true :=
  List.all_eq_true.mp clean_blocks.2.2.2.2 _ (List.getLast_mem headPieceR_ne)

theorem last_launchZp : launchZp (headPieceR.getLast headPieceR_ne).2 = true := by
  have h := launch_blocks.2.2.2.2.2
  rw [List.getLast?_eq_some_getLast headPieceR_ne, Option.all_some] at h
  exact h

/-- **Spellings agreeing off `.launch` give the same raw tiles**, except for the
head's last tile, which carries the launch on `+z`. -/
theorem relabel_rawInit (n : ℕ) {g g' : LR → String}
    (hgg' : ∀ l, cleanL l = true → l ≠ .launch → g l = g' l) (m : MoveR) (hm : m ∈ rawInit n) :
    relabel g m.2 = relabel g' m.2 := by
  have hc := rawInit_clean n m hm
  have hl := rawInit_noLaunch n m hm
  funext e
  have hce := List.all_eq_true.mp hc e (mem_dirs e)
  have hle := List.all_eq_true.mp hl e (mem_dirs e)
  simp only [relabel]
  have hle' := of_decide_eq_true hle
  cases h : m.2 e with
  | none => rfl
  | some l =>
      rw [h] at hce hle'
      simp only [Option.all_some] at hce
      have hl' : l ≠ .launch := fun hl' => hle' (by rw [hl'])
      simp [hgg' l hce hl']

/-- The head's last tile, relabelled with its `+z` face overridden, is the tile
relabelled by the spelling sending `.launch` to the override. -/
theorem relabel_last {g g' : LR → String} (launch : String)
    (hgg' : ∀ l, cleanL l = true → l ≠ .launch → g l = g' l) (hlaunch : g' .launch = launch) :
    setFace (relabel g (headPieceR.getLast headPieceR_ne).2) zp (some launch) =
      relabel g' (headPieceR.getLast headPieceR_ne).2 := by
  have hc := last_clean
  have hz := last_launchZp
  funext e
  have hce := List.all_eq_true.mp hc e (mem_dirs e)
  have hze := List.all_eq_true.mp hz e (mem_dirs e)
  have hze' := of_decide_eq_true hze
  simp only [setFace, relabel]
  by_cases he : e = zp
  · subst he
    rw [if_pos rfl, hze'.mpr rfl, Option.map_some, hlaunch]
  · rw [if_neg he]
    have hnl : (headPieceR.getLast headPieceR_ne).2 e ≠ some .launch :=
      fun h' => he (hze'.mp h')
    cases h : (headPieceR.getLast headPieceR_ne).2 e with
    | none => rfl
    | some l =>
        rw [h] at hce hnl
        simp only [Option.all_some] at hce
        have hl' : l ≠ .launch := fun hl' => hnl (by rw [hl'])
        simp [hgg' l hce hl']

/-- `setLastLaunch` overrides exactly the last move's `+z` face. -/
theorem setLastLaunch_append (m : SMove) (launch : String) :
    ∀ (A : List SMove), LiftCopyR5Family.setLastLaunch (A ++ [m]) launch =
      A ++ [(m.1, setFace m.2 zp (some launch))]
  | [] => rfl
  | [a] => rfl
  | a :: a' :: A => by
      rw [show (a :: a' :: A) ++ [m] = a :: ((a' :: A) ++ [m]) from rfl,
        show LiftCopyR5Family.setLastLaunch (a :: ((a' :: A) ++ [m])) launch =
          a :: LiftCopyR5Family.setLastLaunch ((a' :: A) ++ [m]) launch from rfl,
        setLastLaunch_append m launch (a' :: A)]
      rfl

end

end Tile.Section4.Round3.G10PaintLiftRaw

#print axioms Tile.Section4.Round3.G10PaintLiftRaw.routePieceN_raw
#print axioms Tile.Section4.Round3.G10PaintLiftRaw.shear_rawR
#print axioms Tile.Section4.Round3.G10PaintLiftRaw.shear_seg
#print axioms Tile.Section4.Round3.G10PaintLiftRaw.clean_blocks
#print axioms Tile.Section4.Round3.G10PaintLiftRaw.launch_blocks
#print axioms Tile.Section4.Round3.G10PaintLiftRaw.relabel_rawInit
#print axioms Tile.Section4.Round3.G10PaintLiftRaw.relabel_last
#print axioms Tile.Section4.Round3.G10PaintLiftRaw.setLastLaunch_append
