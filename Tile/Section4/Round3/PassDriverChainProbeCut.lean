/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverChain
public import Tile.Section4.Round3.PassDriverProbe
public import Tile.Section4.Round3.PassDriverShift
public import Tile.Section4.Round3.PassDriverDeclared
public import Tile.Checker.FiniteSingletonRouteEffect

@[expose] public section


/-!
# From the chain's endpoint to the correctly placed PROBE6 entry cut

`chain_forced` exposes the PROBE6 launch translated by `(32(n-m),17,-14)`.
A raw probe driver's station origins lie on the x axis, so the former premise
identifying its first station origin with this point was impossible.
`probe_origin_ne_chain_offset` records that contradiction as a regression.

`probe0Driver n m w` offsets the even probe driver's templates by
`(32(n-m+length w),17,-14)`. Its first station, indexed by `length w`, therefore
lies at the chain's exit frame. Offsetting preserves the automaton and pitch;
`Driver.Obligations.offset` transports its route obligations.

The frontier now follows from the chain's exit theorem without a coordinate
premise. The other cut fields still come from a caller-supplied `Ledger`:
`chainEffect_holds_advance` transports it through the chain, and its advanced
state must cover the materialized cut of the offset driver. This does not
construct a `ChainCut` instance or discharge the ledger coverage for an actual
assembly. The endpoint is the complete offset `PassCut`, not merely a launch.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverChainProbeCut

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverProbe

/-! ## The chain's positional effect -/

/-- **The chain's positional effect**: it may, and must, have written exactly
`walkMoves n m` when it completes.  The PROBE6 launch cell it exposes as its
exit is *not* in this effect — the next pass (PROBE6) owns that placement,
matching the `DeclaredPass` seam rule (`Tile.ATAM.DeclaredPass`, "The seam
rule"). -/
def chainEffect (n m : ℕ) : Effect 3 where
  mayWrite := ((walkMoves n m).map Prod.fst).toFinset
  mustWrite := ((walkMoves n m).map Prod.fst).toFinset
  must_subset := le_refl _

/-- **The ledger after the chain runs.**  A ledger that holds at the chain's
entry, advanced by `chainEffect`, holds at the endpoint of any forced prefix
whose recorded schedule is exactly `walkMoves n m`.  Pure transport: nothing
here is chain-specific beyond the schedule equality `hpl` `chain_forced`
already supplies. -/
theorem chainEffect_holds_advance {S : System 3 Label} {n m : ℕ} {Lc : ℕ}
    (F : ForcedPrefix S Lc) {st : S.State} (h0 : F.state 0 = st)
    (hpl : List.ofFn (fun i : Fin Lc =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (walkMoves n m).map (Move.toPlacement S))
    (L : Ledger 3) (hL : L.Holds st.1) :
    (L.advance (chainEffect n m)).Holds (F.state (Fin.last Lc)).1 := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases Finset.mem_union.mp hp with hp | hp
    · have hocc : ¬ Configuration.Vacant (F.state 0).1 p := by rw [h0]; exact hL.1 p hp
      exact F.endpoint_occupied_of_initial p hocc
    · have hp' : p ∈ ((walkMoves n m).map Prod.fst).toFinset := hp
      rw [List.mem_toFinset, List.mem_map] at hp'
      obtain ⟨a, ha, hae⟩ := hp'
      have hmem : (Move.toPlacement S a) ∈ (walkMoves n m).map (Move.toPlacement S) :=
        List.mem_map_of_mem ha
      have h := F.endpoint_occupied_of_mem _ hpl (Move.toPlacement S a) hmem
      have hpos : (Move.toPlacement S a).position = p := by
        simpa [Move.toPlacement] using hae
      rwa [hpos] at h
  · obtain ⟨hpL, hpE⟩ := Finset.mem_sdiff.mp hp
    have hv0 : Configuration.Vacant (F.state 0).1 p := by rw [h0]; exact hL.2 p hpL
    have hmiss : ∀ move ∈ (walkMoves n m).map (Move.toPlacement S), p ≠ move.position := by
      intro move hmove heq
      apply hpE
      have hmem' : p ∈ ((walkMoves n m).map Prod.fst).toFinset := by
        rw [List.mem_toFinset, List.mem_map]
        rw [List.mem_map] at hmove
        obtain ⟨a, ha, hae⟩ := hmove
        refine ⟨a, ha, ?_⟩
        have hpos : (Move.toPlacement S a).position = a.1 := by simp [Move.toPlacement]
        rw [← hae, hpos] at heq
        exact heq.symm
      exact hmem'
    exact F.endpoint_vacant_of_not_mem _ hpl p hv0 hmiss

/-! ## Correct placement of the first probe row -/

/-- The raw driver cannot have the chain's entry frame as a station origin:
its y coordinate is zero, whereas the required generation is at y = 17.
This refutes the former `horigin` premise for every choice of row lengths. -/
theorem probe_origin_ne_chain_offset (n m : ℕ) (w : List Bool) :
    (probeDriver .even).origin w.length ≠ pos (32 * ((n : ℤ) - m)) 17 (-14) := by
  intro h
  have hy := congrFun h (1 : Fin 3)
  norm_num [Driver.origin_apply, probeDriver, pos] at hy

/-- Offset of the whole probe row. The positive `32 * w.length` compensates
for the first station's negative-pitch origin; y and z are the chain frame. -/
def probe0Offset (n m : ℕ) (w : List Bool) : Position 3 :=
  pos (32 * ((n : ℤ) - m + w.length)) 17 (-14)

/-- Even probe driver placed so its first station is at the chain exit frame.
Only the physical templates, exits and blockers move; the automaton is retained. -/
def probe0Driver (n m : ℕ) (w : List Bool) : Driver 3 Label :=
  (probeDriver .even).offset (probe0Offset n m w)

/-- Physical origin of the first station after the template offset is applied.
`Driver.offset` itself leaves the driver's station-origin function unchanged. -/
theorem probe0_origin (n m : ℕ) (w : List Bool) :
    Position.translate ((probe0Driver n m w).origin w.length) (probe0Offset n m w) =
      pos (32 * ((n : ℤ) - m)) 17 (-14) := by
  funext i
  rw [Position.translate_apply, Driver.origin_apply]
  fin_cases i <;> simp [probe0Driver, Driver.offset, probeDriver, probe0Offset, pos] <;> ring

/-- The chain exit is exactly the first move of the placed probe driver,
for either first read bit. The equality is derived, with no frame premise. -/
theorem chain_exit_eq_probe0_first (n m : ℕ) (w : List Bool) (b : Bool) :
    exitMove n m = translateMove ((probe0Driver n m w).origin w.length)
      ((probe0Driver n m w).first pInitial b) := by
  rw [exitMove_eq_probe_first n m b]
  change translateMove (pos (32 * ((n : ℤ) - m)) 17 (-14))
      ((probeDriver .even).first pInitial b) =
    translateMove ((probe0Driver n m w).origin w.length)
      (translateMove (probe0Offset n m w) ((probeDriver .even).first pInitial b))
  have h : (probe0Driver n m w).origin w.length + probe0Offset n m w =
      pos (32 * ((n : ℤ) - m)) 17 (-14) := probe0_origin n m w
  simp only [translateMove, Position.translate_translate, h]

/-! ## The bridge theorem -/

/-- The chain ends at the full entry cut of the correctly placed probe row.
The launch equality is derived from `chain_exit_eq_probe0_first`. The caller
still supplies a ledger holding at entry and covering the offset driver's
materialized cut after advancement by the chain's effect. -/
theorem chain_endpoint_probeCut
    (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (n m : ℕ) (w : List Bool) (st : S.State) (hcut : ChainCut S st n m)
    (L : Ledger 3) (hL : L.Holds st.1)
    (hcover : (L.advance (chainEffect n m)).Covers
      ((probe0Driver n m w).cut S pInitial true w).need) :
    ∃ (Lc : ℕ) (F : ForcedPrefix S Lc),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin Lc =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (walkMoves n m).map (Move.toPlacement S) ∧
      (probe0Driver n m w).PassCut S (F.state (Fin.last Lc)) pInitial true w := by
  obtain ⟨Lc, F, h0, hpl, fr, hfr⟩ := chain_forced S hstock hphysics hτ n m st hcut
  refine ⟨Lc, F, h0, hpl, ((probe0Driver n m w).cut_holds_iff S pInitial true w _).mp ?_⟩
  refine ⟨CutNeed.holds_of_ledger (chainEffect_holds_advance F h0 hpl L hL) hcover,
    LocalFrontier.global_holds_iff.mpr ⟨fr, ?_⟩, trivial⟩
  rw [hfr, ← exitMove_eq, chain_exit_eq_probe0_first n m w true]

end Tile.Section4.Round3.PassDriverChainProbeCut

#print axioms Tile.Section4.Round3.PassDriverChainProbeCut.probe_origin_ne_chain_offset
#print axioms Tile.Section4.Round3.PassDriverChainProbeCut.probe0_origin
#print axioms Tile.Section4.Round3.PassDriverChainProbeCut.chain_exit_eq_probe0_first
#print axioms Tile.Section4.Round3.PassDriverChainProbeCut.chainEffect_holds_advance
#print axioms Tile.Section4.Round3.PassDriverChainProbeCut.chain_endpoint_probeCut
