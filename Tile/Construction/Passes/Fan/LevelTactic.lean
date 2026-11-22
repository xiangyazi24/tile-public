/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module

@[expose] public section

/-!
# The box-cover tactics of the FAN level checks

`fan_box_cover` and `fan_grid_close` close one part of a FAN level or pair check
(`Tile.Construction.Passes.Fan.Level`) by box comparisons from the corner and straight-run covers
(`Tile.Construction.Passes.Fan.Level.Boxes`, `Tile.Checker.SegmentBoxes`).  Defined here, in a
module with no imports, so that elaborating the macros does not happen in
`Tile.Construction.Passes.Fan.Level`'s heavy context.  The bodies name their constants by full name
and are not hygienic, so they resolve where the tactic is used.
-/

set_option hygiene false in
/-- One cover for a component: the corner covers for the FAN head, segment and tail, else straight
runs.  The corner covers are matched at reducible transparency only (as `fan_out_cover`), so a
component that is not a FAN head, segment, tail or station never unfolds against a cover lemma. -/
macro "fan_box_cover" : tactic => `(tactic| first
  | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_S _ _ _
  | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Fst _ _
  | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_NL _ _
  | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.cover_Lst _ _
  | exact Tile.Checker.SegmentBoxes.cover_segsOf (by decide +kernel))

set_option hygiene false in
/-- Close one part of a level or pair check.  Each conjunct is matched by shape at reducible
transparency: a `disjB` conjunct by box covers; an `_ ∨ disjB` conjunct by box covers first, its
left side by `decide` only if the box route does not apply; a component's `Nodup` or `boxB` by its
named per-component lemma (`fanS_nodup`, `fanFst_boxB`, ...).  There is no closing `decide`: a
conjunct of any other shape is an error, never a whole-level evaluation.  A term that continues on
the next line is parenthesised: inside a tactic an application stops at a line that starts left of
the tactic's position. -/
macro "fan_grid_close" : tactic => `(tactic| (
  simp only [Tile.Construction.Passes.Cbp.GridNodup.LevelData.okBase,
    Tile.Construction.Passes.Cbp.GridNodup.LevelData.okOwn,
    Tile.Construction.Passes.Cbp.GridNodup.LevelData.okCross,
    Tile.Construction.Passes.Cbp.GridNodup.pairSameAt,
        Tile.Construction.Passes.Cbp.GridNodup.pairSameRest,
    Tile.Construction.Passes.Cbp.GridNodup.pairRight,
        Tile.Construction.Passes.Cbp.GridNodup.pairLeft,
    Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
        decide_eq_true_eq,
    Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom,
    Tile.Construction.Passes.Fan.Level.Boxes.fupLevel_dom,
        Tile.Construction.Passes.Fan.Level.fanDom,
    Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals first
    | with_reducible exact (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
        (by fan_box_cover)
        (by fan_box_cover) (by decide +kernel))
    | with_reducible exact (Or.inr (Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers
        (by fan_box_cover) (by fan_box_cover) (by decide +kernel)))
    | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_nodup _ _ _
    | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_nodup _ _
    | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_nodup _ _
    | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_nodup _ _
    | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanS_boxB _ _ _
    | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanFst_boxB _ _
    | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanNL_boxB _ _
    | with_reducible exact Tile.Construction.Passes.Fan.Level.Boxes.fanLst_boxB _ _
    | (left; decide +kernel)))
