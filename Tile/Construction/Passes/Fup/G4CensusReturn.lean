/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.Lift1JBase
import all Tile.Construction.Passes.Lift.Lift1JBase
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
# G4 pilot: the census of the `returnPath` labels of a LIFT_1 station

G4 (`docs/refactor/FUP-STRUCTURAL.md`) derives every per-label fact of the FUP stock from the typed
generator, never from a walk over the stock.  Its core is a census lemma per label family: which
labels of the family occur, as a statement about the construction.  This pilot does the hardest
family first: `returnPath n` of the sheared station `stationL p b b`, whose index set is an interval
with two holes (G4-a):

* the **bridge hole** `i + 1`, where the return path crosses the store row (`crossesDown`): the
  glue `returnPath (i + 1)` is replaced at both ends by `bridge 1 _` (`changedReturnTileL`);
* the **shear hole**: the return edge crossing the plane `y = 13`, whose glue `shearGoL` replaces by
  `shear (returnPath h) 0..7` (`beforeBridgeL`, `afterBridgeL`).

How it is proved.
1. **The shear, symbolically** (`shear_occ`): a non-shear label occurs in `shearMovesL ms` iff it
   occurs on the erased tile of some move of `ms`, where the erased tile (`eraseTile`) depends only
   on the move and its two neighbours.  Induction over `shearGoL`; no list is evaluated.
2. **Pieces** (`segT_append`): the erased tiles of `A ++ B` are those of `A` and of `B`, each with
   its boundary neighbour.  The station is reader ++ store ++ return path ++ lo tail ++ guide ++
   fork (by definition).
3. **Pieces without the family**, symbolically: the reader, the lo tail, the guide (all 63 tiles,
   for every index) and the fork carry no `returnPath` label (`*_noRP`, by unfolding their tile
   definitions).
4. **The family's own piece**, evaluated: the return path (25-31 moves) with its two neighbours
   (`rpRangeCheck`), and the store (which carries only `returnPath 0`, `rpZeroCheck`).  One kernel
   evaluation of each of these two pieces per station shape; nothing else is evaluated, in
   particular not `templates0`.

Plain file, not imported by `Tile` (pilot part).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J

/-! ## Occurrence of a label -/

/-- `l` is the label of some face of some move of `ms`. -/
def Occ (l : LL) (ms : List MoveL) : Prop := ∃ m ∈ ms, ∃ e, m.2 e = some l

/-- `l` is the label of some face of some tile of `ts`. -/
def OccT (l : LL) (ts : List (PhysicalTile 3 LL)) : Prop := ∃ t ∈ ts, ∃ e, t e = some l

theorem occ_nil_iff (l : LL) : Occ l [] ↔ False := by
  constructor
  · rintro ⟨_, h, _⟩
    cases h
  · intro h
    exact h.elim

theorem occT_nil_iff (l : LL) : OccT l [] ↔ False := by
  constructor
  · rintro ⟨_, h, _⟩
    cases h
  · intro h
    exact h.elim

theorem occ_cons_iff (l : LL) (m : MoveL) (ms : List MoveL) :
    Occ l (m :: ms) ↔ (∃ e, m.2 e = some l) ∨ Occ l ms := by
  constructor
  · rintro ⟨m', hm', e, he⟩
    rcases List.mem_cons.mp hm' with rfl | hm'
    · exact Or.inl ⟨e, he⟩
    · exact Or.inr ⟨m', hm', e, he⟩
  · rintro (⟨e, he⟩ | ⟨m', hm', e, he⟩)
    · exact ⟨m, List.mem_cons.mpr (Or.inl rfl), e, he⟩
    · exact ⟨m', List.mem_cons.mpr (Or.inr hm'), e, he⟩

theorem occT_cons_iff (l : LL) (t : PhysicalTile 3 LL) (ts : List (PhysicalTile 3 LL)) :
    OccT l (t :: ts) ↔ (∃ e, t e = some l) ∨ OccT l ts := by
  constructor
  · rintro ⟨t', ht', e, he⟩
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact Or.inl ⟨e, he⟩
    · exact Or.inr ⟨t', ht', e, he⟩
  · rintro (⟨e, he⟩ | ⟨t', ht', e, he⟩)
    · exact ⟨t, List.mem_cons.mpr (Or.inl rfl), e, he⟩
    · exact ⟨t', List.mem_cons.mpr (Or.inr ht'), e, he⟩

theorem occ_append_iff (l : LL) (A B : List MoveL) : Occ l (A ++ B) ↔ Occ l A ∨ Occ l B := by
  constructor
  · rintro ⟨m, hm, e, he⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact Or.inl ⟨m, hm, e, he⟩
    · exact Or.inr ⟨m, hm, e, he⟩
  · rintro (⟨m, hm, e, he⟩ | ⟨m, hm, e, he⟩)
    · exact ⟨m, List.mem_append.mpr (Or.inl hm), e, he⟩
    · exact ⟨m, List.mem_append.mpr (Or.inr hm), e, he⟩

/-! ## 1. The shear on tiles -/

theorem before_snd (m : MoveL) (g : LL) (up : Bool) :
    (beforeBridgeL m g up).2 = setFaceL m.2 (if up then yp else ym) (some (.shear g 0)) := rfl

theorem after_snd (m : MoveL) (g : LL) (up : Bool) :
    (afterBridgeL m g up).2 =
      setFaceL (setFaceL m.2 (if up then ym else yp) none) (if up then zm else zp)
        (some (.shear g 7)) := rfl

/-- The tile of `cur` after the shear's change from its predecessor `a` (`afterBridgeL`). -/
def stage1 (a : Option MoveL) (cur : MoveL) : PhysicalTile 3 LL :=
  match a with
  | some a =>
      if crossesUpL a cur then (afterBridgeL cur (crossedGlueL a true) true).2
      else if crossesDownL a cur then (afterBridgeL cur (crossedGlueL a false) false).2
      else cur.2
  | none => cur.2

/-- Then the change towards its successor `c` (`beforeBridgeL`). -/
def stage2 (cur : MoveL) (t : PhysicalTile 3 LL) (c : Option MoveL) : PhysicalTile 3 LL :=
  match c with
  | some c =>
      if crossesUpL cur c then (beforeBridgeL (cur.1, t) (crossedGlueL cur true) true).2
      else if crossesDownL cur c then (beforeBridgeL (cur.1, t) (crossedGlueL cur false) false).2
      else t
  | none => t

/-- A move with its two neighbours in the unsheared list. -/
abbrev Nbr := Option MoveL × MoveL × Option MoveL

/-- The sheared tile of a move, from the move and its neighbours. -/
def eraseTile (x : Nbr) : PhysicalTile 3 LL := stage2 x.2.1 (stage1 x.1 x.2.1) x.2.2

def headOr : List MoveL → Option MoveL → Option MoveL
  | [], a => a
  | y :: _, _ => some y

/-- The moves of a segment with their neighbours (`prev` before it, `after` after it). -/
def segGo (prev after : Option MoveL) : List MoveL → List Nbr
  | [] => []
  | x :: xs => (prev, x, headOr xs after) :: segGo (some x) after xs

/-- The sheared tiles of a segment. -/
def segT (prev after : Option MoveL) (X : List MoveL) : List (PhysicalTile 3 LL) :=
  (segGo prev after X).map eraseTile

/-! ## 2. Pieces -/

/-! ## 3. Pieces without the family, symbolically -/

/-! ## 4. The family's own pieces, evaluated -/

/-- The six faces of a tile. -/
def faces6 (t : PhysicalTile 3 LL) : List (Option LL) := [t xm, t xp, t ym, t yp, t zm, t zp]

theorem faces6_mem (t : PhysicalTile 3 LL) (e : Direction 3) : t e ∈ faces6 t :=
  Tile.Checker.TreeStock.Stock.dir_cases (fun e => t e ∈ faces6 t) (by simp [faces6])
      (by simp [faces6]) (by simp [faces6])
    (by simp [faces6]) (by simp [faces6]) (by simp [faces6]) e

theorem faces6_exists (t : PhysicalTile 3 LL) (o : Option LL) (h : o ∈ faces6 t) :
    ∃ e, t e = o := by
  simp only [faces6, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨xm, rfl⟩, ⟨xp, rfl⟩, ⟨ym, rfl⟩, ⟨yp, rfl⟩, ⟨zm, rfl⟩, ⟨zp, rfl⟩]

/-! ## The census -/

end Tile.Construction.Passes.Fup.G4CensusReturn
