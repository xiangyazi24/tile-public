/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Actual direct-even station label grammar, reusing the checked odd Label
   constructor theorem and handling the two real even overrides explicitly.
   -/
module
public import Tile.Section4.Round3.Q6StructuralEvenStation
public import Tile.Section4.U4.OddStationLabelGrammar

@[expose] public section


set_option autoImplicit false
namespace Tile.Section4.U4.EvenStationPrivateExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3
open Q6StructuralReader Q6StructuralEvenStation
open OddStationPrivateExclusion

private theorem head_ne_private (h : SpellingHead) (extra : String)
    (j k : Fin 4) (q : QueryHead) (tail : String) :
    FrozenFrames.label j (h.text ++ extra) ≠
      FrozenFrames.label k (q.text ++ tail) := by
  obtain ⟨ha, hb, he⟩ := spellingHead_separates h q
  exact framed_prefix_ne _ _ _ _ j k _ ha hb he

/-- Even spelling changes only the two backwrite boundaries; both remain in
the real Q6SER bracket namespace, distinct from all four private CHAIN heads. -/
theorem evenSpell_ne_private (g : Label) (j k : Fin 4)
    (q : QueryHead) (tail : String) :
    FrozenFrames.label j (evenSpell g) ≠
      FrozenFrames.label k (q.text ++ tail) := by
  cases g with
  | backwriteIn => exact head_ne_private .ser "backwrite,e,in]" j k q tail
  | backwriteResume => exact head_ne_private .ser "backwrite,e,resume]" j k q tail
  | _ => exact labelSpell_ne_private _ j k q tail

/-- Detour edge indices stay arbitrary; the actual prefix is enough. -/
theorem backwriteEdge_ne_private (i : Nat) (j k : Fin 4)
    (q : QueryHead) (tail : String) :
    FrozenFrames.label j (backwriteEdge i) ≠
      FrozenFrames.label k (q.text ++ tail) := by
  have he : backwriteEdge i = SpellingHead.edge.text ++
      ("dge[Q6SER,backwrite,e," ++ toString i ++ "]") := by
    change "c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]" = _
    rw [show ("c43-r1-edge[Q6SER,backwrite,e," : String) =
      "c43-r1-e" ++ "dge[Q6SER,backwrite,e," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  rw [he]
  exact head_ne_private .edge _ j k q tail

/-- Exact actual detour constructor: arbitrary source index and all directions. -/
theorem detourTile_ne_private (i : Fin detour.length) (d : Direction 3)
    (j k : Fin 4) (q : QueryHead) (tail : String) :
    (detourTile i d).map (FrozenFrames.label j) ≠
      some (FrozenFrames.label k (q.text ++ tail)) := by
  intro h
  unfold detourTile at h
  split_ifs at h
  all_goals first
    | exact head_ne_private .ser "backwrite,e,in]" j k q tail (Option.some.inj h)
    | exact head_ne_private .ser "backwrite,e,resume]" j k q tail (Option.some.inj h)
    | exact backwriteEdge_ne_private _ j k q tail (Option.some.inj h)
    | cases h

end Tile.Section4.U4.EvenStationPrivateExclusion
#print axioms Tile.Section4.U4.EvenStationPrivateExclusion.evenSpell_ne_private
#print axioms Tile.Section4.U4.EvenStationPrivateExclusion.backwriteEdge_ne_private
#print axioms Tile.Section4.U4.EvenStationPrivateExclusion.detourTile_ne_private
