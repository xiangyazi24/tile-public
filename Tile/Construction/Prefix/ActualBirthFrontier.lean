/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Source-derived partial result at source pin
6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf, an earlier draft: result79df1168f.
Verified by the designated CHECK: EXIT0, errors0, sorry0, standard axioms,
6.33s. Coverage: birth vacancy outside every earlier registered blocked set.
This does not prove SourceRegistration, EntryRecipeCover or relative_extension.
-/
import Tile.Construction.Tower.BlockedOccupied
import Tile.Construction.Tower.BirthStep
import Tile.Construction.Invariant.ParentPresent

set_option autoImplicit false

namespace Tile.Construction.Prefix.ActualBirthFrontier
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- At a genuine birth, the new position is outside the blocked cells of
every earlier registered source in the given tower. The source chosen by
the old records is retained literally. -/
theorem birth_not_mem_blocked {raw : RawSkeleton history} {n : Nat}
    (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c) :
    (history.placement c).position ∉ (prevOf T c hc p hp).source.Blk := by
  intro hblocked
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have occupied := Tile.Construction.Tower.BlockedOccupied.blk_occupied T p c (hc ▸ hp) hp past
    (history.placement c).position hblocked
  exact occupied (Tile.Construction.Invariant.ParentPresent.past_canAttach c past).2.1

#check @birth_not_mem_blocked
#print axioms birth_not_mem_blocked

end Tile.Construction.Prefix.ActualBirthFrontier

