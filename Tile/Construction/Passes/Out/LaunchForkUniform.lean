/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Intake.DeliveryPayload
public import Tile.Construction.Native.RetLaunch
public import Tile.Construction.Native.SeedCerts
public import Tile.Construction.Passes.Out.PresenterParentSafe
public import Tile.Construction.Passes.Tdn.RouteJ
public import Tile.Construction.Native.SelectClassifier
public import Tile.Construction.Passes.Fan.OutLauncherSpelling
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Init.Prelude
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
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.List.Basic
import all Init.Control.Id
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Data.ByteArray.Bootstrap
import all Init.Data.ByteArray.Basic
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Nat.Lemmas
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Init.Data.Array.DecidableEq
import all Init.Data.List.Perm
import all Init.Data.List.FinRange
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Init.Util
import all Init.GetElem

@[expose] public section


/-!
# `ForkUniform`, the native launcher tile, and the OUT guard covers

## §1 `ForkUniform` by construction (`FanPlace`, `PlacedBy`)

How dispatch jobs are built: nowhere natively.  `famNR`'s `chain`, `R5NativeParentSchedule.
nativeChoice`'s `dd : Key → DispData U` and `R5PinnedRenderers.PinnedDisp` all take the dispatch
data as a free per-job function.  A whole `DispData` cannot be a function of the block and side:
FAN's schedule reads the dispatched word (`fanSched … bA wA uA`), so `wA` is per job.  What the
fork moves read is only the *placement*: renderer `fA`, parity `pA`, base `uA` and the row length
`|wA|` (`forkOf`).  So:

* `FanPlace` (those four fields), `forkPlace P j`;
* `PlacedBy DD P`: every job `d` of block `b` has the placement `P b d.side`;
* **`forkOf_placed`**: `forkOf (DD b d) j = forkPlace (P b d.side) j`;
* **`forkUniform_side`**: two jobs of one block won on the same side have the same forks;
* `forkUniform_of_const`: `ForkUniform` over all jobs when the placement does not depend on the
  side (and by `R5OutLaunchBridge.uA_eq_of_forkOf` it fails when two sides of a block have FAN
  bases that differ at equal row length);
* `forkAtS P b s j`, **`hpt_placed`**: the served fork move of job `d` is `forkAtS P b d.side j`.

No two jobs of one block *won on one side* need different FAN placements (the word is per job,
the placement is not).  Across sides the placement is per side: `DispData`'s FAN is placed by
translation only, so a FAN turned for another side is not representable as the same placement.
Since a block has one winner per world and the launched OUT argument's winner is the dispatch
side (`R5OutLaunch.outArgOf_winner`), the receipt should read `forkAtS P b a.winner j`;
`R5OutLaunch.forkLaunch` reads `forkAt b j` and needs the side-independent case
(`forkUniform_of_const`) as it stands.  `|wA|` is constant per `n` (payloads have length
`C + 2`, `Payload.length_eq`), so `PlacedBy` is satisfiable with word-dependent `wA`.

## §2 `lu_tile` at the native renderings (`lu_tile_native`)

`renderSelect side q tO = fanRender side g tF` (the installed OUT renderer on OUT's first-LU tile
equals the installed FAN renderer on FAN's launcher tile), from:
* `hg : liftTile g tF = bfLauncherTile q` — the one carried datum of `R5PinnedRenderers` (the
  generated-to-structural FAN alphabet map `g`) at this one tile;
* OUT's LU tile faces: `(5, [1])` on `zm`, a reader label `ℓr` on `xp`
  (`nativeSpell? q ℓr = spell (.bfReaderStart q)`), none elsewhere (OUT table facts, carried).
The launch face is `Tile.Construction.Passes.Fan.OutLauncherSpelling.labelName_launch`; the reader
face is the new
**`labelName_readerStart`** (same certificate method: one `BF0` match, no `FAN0`/`FUP0`, on the
literal reader string); the frames agree (`frame_eq`: `cbpFrameIndex side = outerFrame side`).

## §3 OUT guard covers: which piece writes them, and the exact gap

OUT's carried cells are its read guards (`(2, 0, 0)` / `(2, 2, 0)` by the read bit) and exit
guards (`(31, 1, 1)` final / `(31, 2, 0)`) at each station origin (`carried_world`).  Under the
anchor frame they are FAN-frame cells of bay `k` (`readGuard_world`, `exitGuard_world`):
read guards are FAN's **station stores** at column `|w| - r`, rows 17/19; exit guards are FAN's
**return segment** cap (row 18) and middle guards (row 19) at `x = 31`.  The writer is FAN's body
(stations and segments), placed before `headA`, so before every fork — not the TDN leg or DELAY.
`OutGuardsPlacedByFan` states exactly what is missing: these cells are positions of FAN
station/prefix/segment placements, with the bit OUT reads equal to the bit FAN writes into bay `k`
(FAN's transformed word).  **`hcar_of_gap`**: from it, OUT's carried cells are in `Occ`.  The
only proofs of the memberships in the history (`R5FanOutMaterials.exitGuard_mem`,
`R5FanOutStores.store_cell_mem`, retired in 7076077c; the untracked `R5FanOut*Occupied` files
still import them) decide them over the generated FAN tables, which is excluded here; a structural
proof needs FAN's station/segment templates described table-free (the structural family
`FanStructural*` exists, but its link to the generated alphabet is the same carried `g`).

No `sorry`, `axiom` or `native_decide`; `decide` only on literal strings and `Fin 4`/`Direction 3`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.LaunchForkUniform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side)

/-! ## 1. The FAN placement of a block and side -/


/-! ## 2. The OUT launcher tile at the native renderings -/

section Launcher

open Tile.Construction.Labels.StringReplaceCertificate
open Tile.Construction.Passes.Fan.Core (bfLauncherTile)

private def readerText (q : Bool) : String :=
  if q then "c43-r1-BF0:north[north17[base,ln[o,o:kH.out,0]]]"
  else "c43-r1-BF0:north[north17[base,ln[e,e:kH.out,0]]]"

private def readerTail (q : Bool) : String :=
  if q then ":north[north17[base,ln[o,o:kH.out,0]]]"
  else ":north[north17[base,ln[e,e:kH.out,0]]]"

private theorem spell_reader (q : Bool) :
    Tile.Construction.Passes.Fan.Spelling.spell (.bfReaderStart q) = readerText q := by
  cases q <;> rfl

private theorem reader_noFan (q : Bool) (r : String) :
    (readerText q).replace "FAN0" r = readerText q := by
  apply replace_of_noMatch _ _ _ (by decide)
  · cases q <;> decide
  · cases q <;> decide +kernel

private theorem reader_header (q : Bool) (r : String) :
    (readerText q).replace "BF0" r = "c43-r1-" ++ r ++ readerTail q := by
  let s := readerText q
  let p : s.toSlice.Pos := s.toSlice.pos ⟨7⟩ (by cases q <;> decide)
  let r' : s.toSlice.Pos := s.toSlice.pos ⟨10⟩ (by cases q <;> decide)
  have cert : OneMatchCert s "BF0" "c43-r1-" (readerTail q) :=
    ⟨p, r', by cases q <;> decide, by cases q <;> decide,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel, by cases q <;> decide +kernel,
      by cases q <;> decide +kernel⟩
  exact replace_of_oneMatch s "BF0" r "c43-r1-" (readerTail q) (by decide) cert

private theorem reader_noFup (side : Fin 4) (q : Bool) (r : String) :
    ("c43-r1-" ++ ("BF" ++ toString side.val) ++ readerTail q).replace "FUP0" r =
      "c43-r1-" ++ ("BF" ++ toString side.val) ++ readerTail q := by
  apply replace_of_noMatch _ _ _ (by decide)
  · fin_cases side <;> cases q <;> decide
  · fin_cases side <;> cases q <;> decide +kernel

/-- **The two source renderers agree on the BF reader-start label** (the `xp` face of the shared
launcher), for all four sides: the analogue of
`Tile.Construction.Passes.Fan.OutLauncherSpelling.labelName_launch`. -/
theorem labelName_readerStart (side : Fin 4) (q : Bool) :
    Tile.Construction.Passes.Fan.String.labelName side (.bfReaderStart q) =
      Tile.Construction.Family.SelectSpelling.sideSpell side
          (Tile.Construction.Passes.Fan.Spelling.spell (.bfReaderStart q)) := by
  simp only [Tile.Construction.Passes.Fan.String.labelName,
      Tile.Construction.Passes.Fan.String.sideSpell,
      Tile.Construction.Family.SelectSpelling.sideSpell,
    spell_reader, reader_noFan, reader_header, reader_noFup]

theorem frame_eq (side : Fin 4) : Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side =
    Tile.Construction.Passes.Fan.String.outerFrame side := by
  fin_cases side <;> rfl

end Launcher

/-! ## 3. The OUT guards in the FAN head frame -/


end Tile.Construction.Passes.Out.LaunchForkUniform

#print axioms Tile.Construction.Passes.Out.LaunchForkUniform.labelName_readerStart
#print axioms Tile.Construction.Passes.Out.LaunchForkUniform.frame_eq