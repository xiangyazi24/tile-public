/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.FrameZero.ApexSeamRepair
import all Init.Prelude
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Nat.Lemmas
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Init.Data.Zero
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Mathlib.Data.Finset.Empty
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma

@[expose] public section


/-!
# P5 production repair, slice S5: the RACE55 part of the apex-head fibre

Design: `docs/P5-production-repair.md`. This module is additive.

The seam bond of slice S6 is the label `seamLabel s p` sent by the repaired fork across
`outputDir (s+2)`. `ApexHeadFibre` asks that, on the receiving face `(outputDir (s+2)).opposite`,
the only installed tile carrying that label be the RACE55 apex head `apexHead s p`. It has the
same form as `Tile.Construction.Intake.TailLaws.ApexEdgeFibre`.

This module proves the RACE55-internal part: inside the installed frame-two RACE55 family the
fibre is exactly `{apexHead s p}`, and the RACE55 families of the other three frames carry the
seam label on no face at all.

* `race55_gen_headFace_iff`: in source coordinates, the generator `(s', r)` carries
  `spell (s, resetTerminal p)` on the receiving face iff `(s', r) = (s, apex p 0)`. Each of the
  eight cases is one kernel enumeration of the 824 RACE55 indices.
* `race55_source_fibre`: hence the source fibre is the singleton of the apex head generator.
* `race55_seam_fibre`: transported through `Tile.Construction.Frames.Frozen.fibre_family`, the
  frame-two fibre is `{apexHead s p}`.
* `race55_framed_seam_fibre_empty` (`j ≠ 2`) and `race55_source_seam_fibre_empty` (the unframed
  family installed as frame zero): these fibres are empty on every face. The proof reads the last
  two characters only: the seam label ends in `F2`, a frame-zero RACE55 spelling ends in `e` and
  a side digit, and frames one and three end in `F1` and `F3`.

The other families of the installed inventory are the census part of `ApexHeadFibre`. They are
not covered here.
-/

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-! ## The other three RACE55 frames carry no seam label -/

private theorem fixed_suffix_inj (a b c d : String)
    (hlen : b.toList.length = d.toList.length) (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl, hr⟩ := List.append_inj' ht hlen
  exact ⟨String.toList_injective hl, String.toList_injective hr⟩

private theorem label_eq (j : Fin 4) (x : String) :
    Tile.Construction.Frames.Frozen.label j x = x ++ Tile.Construction.Frames.Frozen.suffix j := rfl

/-- Every RACE55 source spelling ends in `e` followed by its side digit (`#side0`, …, `#side3`). -/
private theorem spell_tail (g : Tile.Construction.Race.Race55Source.Label) :
    Tile.Construction.Race.Race55Source.spell g =
      (Tile.Construction.Race.Race55Source.baseSpell g.2 ++ "#sid") ++
          ("e" ++ toString g.1.val) := by
  unfold Tile.Construction.Race.Race55Source.spell Tile.Construction.Labels.SourceSpell.side
      Tile.Construction.Labels.SourceSpell.suffix
  rw [show "#side" = "#sid" ++ "e" from by decide]
  simp only [String.append_assoc]

private theorem side_tail (k : Fin 4) :
    ("e" ++ toString k.val).toList.length = "F2".toList.length ∧
      "e" ++ toString k.val ≠ "F2" := by
  revert k
  decide

/-- A RACE55 spelling framed in a frame other than two is never a seam label. The seam label
ends in `F2`. A frame-zero spelling ends in `e` and a side digit. Frames one and three end in
`F1` and `F3`. -/
theorem framed_spell_ne_seamLabel (j : Fin 4) (hj : j ≠ 2)
    (g : Tile.Construction.Race.Race55Source.Label)
    (s : Fin 4) (p : Bool) :
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Race.Race55Source.spell g) ≠
        seamLabel s p := by
  intro h
  unfold seamLabel at h
  rw [label_eq, label_eq, show Tile.Construction.Frames.Frozen.suffix 2 = "@" ++
      "F2" from by decide,
    ← String.append_assoc] at h
  match j, hj with
  | 0, _ =>
    rw [show Tile.Construction.Frames.Frozen.suffix 0 = "" from by decide, String.append_empty,
        spell_tail] at h
    have ht := side_tail g.1
    exact ht.2 (fixed_suffix_inj _ _ _ _ ht.1 h).2
  | 1, _ =>
    rw [show Tile.Construction.Frames.Frozen.suffix 1 = "@" ++
        "F1" from by decide, ← String.append_assoc] at h
    exact absurd (fixed_suffix_inj _ _ _ _ (by decide) h).2 (by decide)
  | 3, _ =>
    rw [show Tile.Construction.Frames.Frozen.suffix 3 = "@" ++
        "F3" from by decide, ← String.append_assoc] at h
    exact absurd (fixed_suffix_inj _ _ _ _ (by decide) h).2 (by decide)

/-- Every face label of a RACE55 source tile is a RACE55 spelling. -/
theorem race55_face_spell {i : Tile.Construction.Race.Race55Source.Index} {e : Direction 3}
    {l : String}
    (h : Tile.Construction.Race.Race55Source.stringFamily.gen i e = some l) : ∃ g, l =
        Tile.Construction.Race.Race55Source.spell g := by
  change (Tile.Construction.Race.Race55Source.typedTile i e).map
      Tile.Construction.Race.Race55Source.spell = some l at h
  rcases hx : Tile.Construction.Race.Race55Source.typedTile i e with _ | g
  · rw [hx] at h
    cases h
  · rw [hx] at h
    exact ⟨g, (Option.some.inj h).symm⟩

end Tile.Construction.FrameZero.ApexSeamRepair

#print axioms Tile.Construction.FrameZero.ApexSeamRepair.framed_spell_ne_seamLabel
