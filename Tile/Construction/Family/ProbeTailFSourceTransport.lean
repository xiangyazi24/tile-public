/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.ProbeTailOwnForeign
import Tile.Construction.Labels.LabelOwnershipR1F

/-! Source-prefix separation through the actual five-component F alphabet.
The predicate records a separating prefix, so arbitrary suffixes preserve it.
DELAY is queried before rendering, at the first projection of `taggedSpell`;
its source tag and the outer frame add modulo four, including cancellation.
The component premises below are explicit producer interfaces, not completed
F exclusions. No generator traversal or source-stock check is introduced. -/
set_option autoImplicit false
namespace Tile.Construction.Family.ProbeTailFSourceTransport
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedCore (Sep HeadIn not_headIn_of_sep)
open Tile.Construction.Family.F0TaggedCore (FGlue render)

/-- A literal prefix excludes all query heads even after appending a frame suffix. -/
def SepStem (H : List String) (s : String) : Prop :=
  ∃ pre rest, Sep pre H ∧ s = pre ++ rest

/-- Adding any suffix preserves the same separating prefix. -/
theorem SepStem.append {H : List String} {s : String} (h : SepStem H s) (t : String) :
    SepStem H (s ++ t) := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact ⟨pre, rest ++ t, hp, String.append_assoc ..⟩

/-- A separated prefix excludes the whole query class. -/
theorem SepStem.not_headIn {H : List String} {s : String} (h : SepStem H s) :
    ¬ HeadIn H s := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

/-- Render the normalized sum of source and outer tags; no nonzero-tag premise. -/
theorem render_rotLabel (j : Fin 4) (g : FGlue) :
    render ((FrameAction.standard String).rotLabel j g) =
      g.1 ++ Tile.Construction.Frames.Frozen.suffix (g.2 + j) := by
  change (if (g.2 + j).val = 0 then g.1
      else g.1 ++ "@F" ++ toString (g.2 + j).val) =
    g.1 ++ (if (g.2 + j).val = 0 then "" else "@F" ++ toString (g.2 + j).val)
  by_cases h : (g.2 + j).val = 0 <;>
    simp only [h, ↓reduceIte, String.append_empty, String.append_assoc]

end Tile.Construction.Family.ProbeTailFSourceTransport
#print axioms Tile.Construction.Family.ProbeTailFSourceTransport.render_rotLabel
