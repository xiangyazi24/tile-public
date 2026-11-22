/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.CommonDecoder
public import Tile.Construction.Race.Race55SourcePorts
import all Tile.Construction.Race.Generated
import all Init.Prelude
import all Init.Data.Option.Basic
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
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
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
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Data.Set.Defs
import all Init.Data.List.Perm
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma

@[expose] public section


/-!
# Common decoder on source-primary RACE claims

The input is the semantic claim role of `Race55Source.stringFamily`, with one
outer frame action. The lexical parser reads its preserved inner side tag
(`semSide_framedClaim`) and its frame suffix; the decoder's `sideOf` is the physical gate
`frame + side` (`sideOf_framedClaim`).
No identification with a legacy numeric claim tile is assumed or proved.
Catalog installation of this source family remains a separate obligation.
-/
set_option autoImplicit false
namespace Tile.Construction.Native.CommonRaceSourceDecoder
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Native.CommonDecoder

/-- The source-owned claim role after its one installed-frame transformation. -/
def framedClaim (frame side : Fin 4) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile frame (Tile.Construction.Race.Race55Source.claimTile side)

/-- An outer frame does not change the vertical launch query. This checks only
four geometric rotations, not any tile stock or numeric label table. -/
theorem inverse_rot_zp (frame : Fin 4) :
    (Tile.Construction.Race.Race55Source.rot frame).symm Tile.Construction.Race.Race55Source.zp =
        Tile.Construction.Race.Race55Source.zp := by
  fin_cases frame <;> rfl

/-- The native source claim's launch face carries the inner side's climb label. -/
theorem claim_launch (side : Fin 4) :
    Tile.Construction.Race.Race55Source.claimTile side Tile.Construction.Race.Race55Source.zp =
      some (Tile.Construction.Race.Race55Source.spell (side, .climb)) := by
  rw [Tile.Construction.Race.Race55Source.claim_face, inverse_rot_zp]
  rfl

/-- Outer framing adds its suffix once and preserves the source launch face. -/
theorem framedClaim_launch (frame side : Fin 4) :
    framedClaim frame side Tile.Construction.Race.Race55Source.zp =
      some (Tile.Construction.Frames.Frozen.label frame (Tile.Construction.Race.Race55Source.spell
          (side, .climb))) := by
  change (Tile.Construction.Race.Race55Source.claimTile side
    ((Tile.Construction.Race.Race55Source.rot frame).symm
        Tile.Construction.Race.Race55Source.zp)).map (Tile.Construction.Frames.Frozen.label frame) =
        _
  rw [inverse_rot_zp, claim_launch]
  rfl

/-- Constructor spelling agrees with the parser's independently defined lexical
launch grammar. This is a String constructor equation, not a stock bridge. -/
theorem launch_spelling (side : Fin 4) :
    Tile.Construction.Race.Race55Source.spell (side, .climb) =
        RaceClaimSource.spell side .launch := by
  simp [Tile.Construction.Race.Race55Source.spell, Tile.Construction.Race.Race55Source.baseSpell,
      RaceClaimSource.spell,
    RaceClaimSource.stem, RaceClaimSource.sideTag, Tile.Construction.Labels.SourceSpell.side,
    Tile.Construction.Labels.SourceSpell.suffix, Tile.Construction.Labels.SourceSpell.rlab,
        Tile.Construction.Labels.SourceSpell.lab]

/-- The grammar parser recovers the physical gate `frame + side` of either claim port at every
installed frame (bounded normalization of 4 frames × 4 side tags × 2 ports). -/
theorem parse_claim_gate (frame side : Fin 4) (port : RaceClaimSource.Port) :
    RaceClaimSyntax.gateOfLabel
      (Tile.Construction.Frames.Frozen.label frame (RaceClaimSource.spell side port)) =
          some (frame + side) := by
  fin_cases frame <;> fin_cases side <;> cases port <;>
    decide

/-- **The common decoder reads the physical gate `frame + side` of every framed source claim.** -/
theorem sideOf_framedClaim (frame side : Fin 4) :
    sideOf (framedClaim frame side) = some (frame + side) := by
  change (framedClaim frame side Tile.Construction.Race.Race55Source.zp).bind
      RaceClaimSyntax.gateOfLabel = _
  rw [framedClaim_launch]
  change RaceClaimSyntax.gateOfLabel
    (Tile.Construction.Frames.Frozen.label frame (Tile.Construction.Race.Race55Source.spell
        (side, .climb))) = _
  rw [launch_spelling]
  exact parse_claim_gate frame side .launch

#print axioms parse_claim_gate
#print axioms sideOf_framedClaim
end Tile.Construction.Native.CommonRaceSourceDecoder
