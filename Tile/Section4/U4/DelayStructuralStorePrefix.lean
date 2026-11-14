/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralIndexedRoute
public import Tile.Section4.U4.DelayStructuralStoreDecoder
public import Tile.Section4.U4.DelayStructuralReaderRoute

@[expose] public section


/-! Odd DELAY reader route extended through the second native store start.
This consumes the exact typed whole-family `.saSa2` receiver theorem. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralStorePrefix

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralReader
open Tile.Section4.U4.DelayStructuralReaderRoute
open Tile.Section4.U4.DelayStructuralStore
open Tile.Section4.U4.DelayStructuralStoreDecoder
open Tile.Section4.U4.DelayStructuralInventory

def oddReaderStorePrefix (μ : Mode) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  readerStoreRoute μ .odd s b ++
    [(pos (-1) (sourceStartY b) 0, startSecondTile μ .odd s b)]

/-- The tenth source placement is the odd second start tile. -/
theorem oddReaderStorePrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hparent : pos (-1) 1 0 ∈ occupied)
    (hguard : pos 2 (if b then 0 else 2) 0 ∈ occupied)
    (hreaderVac : ∀ r : Role, readerPos b r ∉ occupied)
    (hstartVac : pos 0 (sourceStartY b) 0 ∉ occupied)
    (hsecondVac : pos (-1) (sourceStartY b) 0 ∉ occupied) :
    RouteOK S (canonicalIndex S.tileSet) occupied
      (oddReaderStorePrefix μ s b) := by
  have hln := hreaderVac .ln
  have hpb := hreaderVac .pb
  have hbl := hreaderVac .bl
  have hen := hreaderVac .en
  have hbranch := hreaderVac .branch
  have hback := hreaderVac .branchBack
  have hlow := hreaderVac .branchLow
  simp only [oddReaderStorePrefix, readerStoreRoute, List.append, RouteOK]
  refine ⟨⟨xp, lu_ln_localStep S hstock hpositive μ .odd s b occupied hparent hln⟩,
    ⟨⟨xp, ln_pb_localStep S hstock hpositive μ .odd s b _ ?_ ?_⟩,
    ⟨⟨zm, pb_bl_localStep S hstock hpositive μ .odd s b _ ?_ ?_⟩,
    ⟨⟨xp, bl_en_localStep S hstock hpositive μ .odd s b _ ?_ ?_⟩,
    ⟨⟨if b then yp else ym,
      en_branch_localStep S hstock hpositive μ .odd s b _ ?_ ?_ ?_⟩,
    ⟨⟨xm, branch_back_localStep S hstock hpositive μ .odd s b _ ?_ ?_⟩,
    ⟨⟨if b then yp else ym,
      back_low_localStep S hstock hpositive μ .odd s b _ ?_ ?_⟩,
    ⟨⟨xm, low_store_localStep S hstock hpositive μ .odd s b _ ?_ ?_⟩,
    ⟨⟨xm, odd_startSecond_localStep S hstock hpositive μ s b _ ?_ ?_⟩,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals
    simp only [Finset.mem_insert]
    cases b <;> simp_all [readerPos, branchY, sourceStartY, pos]

/-- The last source store start: even uses SA, odd its extra SA2 cell. -/
def riseMove (μ : Mode) (p : Parity) (s : DState) (b : Bool) : PhysicalMove 3 Label :=
  (pos (storeX p) (sourceStartY b) 0,
    if p == .odd then startSecondTile μ p s b else startTile μ p s b)

/-- Common reader prefix up to the source cell that rises into the store. -/
def readerRisePrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  match p with
  | .even => readerStoreRoute μ p s b
  | .odd => oddReaderStorePrefix μ s b

theorem readerRisePrefix_split (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (readerRisePrefix μ p s b).dropLast ++ [riseMove μ p s b] =
      readerRisePrefix μ p s b := by
  cases p <;> simp [readerRisePrefix,oddReaderStorePrefix,readerStoreRoute,riseMove,storeX]

/-- Reuse the reader route and the existing odd optional-cell proof. -/
theorem readerRisePrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (A : Finset (Position 3))
    (hparent : pos (-1) 1 0 ∈ A)
    (hguard : pos 2 (if b then 0 else 2) 0 ∈ A)
    (hreaderVac : ∀ r : Role, readerPos b r ∉ A)
    (hstartVac : pos 0 (sourceStartY b) 0 ∉ A)
    (hsecondVac : p = .odd → pos (-1) (sourceStartY b) 0 ∉ A) :
    RouteOK S (canonicalIndex S.tileSet) A (readerRisePrefix μ p s b) := by
  cases p with
  | even =>
    exact readerStore_route S hstock hpositive μ .even s b A
      hparent hguard hreaderVac hstartVac
  | odd =>
    exact oddReaderStorePrefix_route S hstock hpositive μ s b A
      hparent hguard hreaderVac hstartVac (hsecondVac rfl)

#print axioms readerRisePrefix_route

#check oddReaderStorePrefix_route
#print axioms oddReaderStorePrefix_route

end Tile.Section4.U4.DelayStructuralStorePrefix
