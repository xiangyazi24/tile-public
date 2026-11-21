/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.BitReader.Certificate
import Tile.Gadgets.Primitives.BitReaderChain.Alphabet

/-!
# The exact obstruction: why two isolated-patch certificates do not compose

**Certified reimplementation, not a transcription** (`UNDERSTANDING.md:1111`).

the source analysis proves, for the ten-tile reader system, that every finite run from the
declared start stays inside one patch's `footprint.owned` and exposes boundary
glue only at declared ports. This module shows by kernel-checked theorem that
the *conclusion* — not merely the proof — fails the moment a downstream
consumer joins the inventory, even though nothing about the geometry, the
temperature, the glue physics or the reader's own tiles has changed.

Three separate issues are involved, and it matters not to call any one of them
the whole problem. They are isolated here as three separate theorems.

**(i) Inventory extension.** `System.CanAttach` quantifies over `S.tileSet`, so
enlarging the inventory can only add successors and never remove them; whether
it adds any at a given state depends on that state, and in general it need not.
Here it does add one, at the reachable state `chainNext0`, which is all the
obstruction needs. `successor_owned_false_in_chainSystem` and
`no_escape_conclusion_false_in_chainSystem` are the two forms of the resulting
failure: the clause is false, and so is the all-run conclusion derived from it.

**(ii) Geometric ownership.** The escaping cell is `downOutCell`, which is
outside the reader's owned region by `downOutCell_notMem_owned` and inside its
escape ring. So the failure is not a boundary technicality about a shared cell;
the successor genuinely leaves the patch. A composition has to *own* that cell,
which is a statement about the composed footprint, not about the reader.

**(iii) Transfer of the abstract event.** Even granted (i) and (ii), the
reader's abstraction is blind to the consumer: `readerPhase_blind_to_collector`
exhibits two distinct chain states, one before and one after the handoff, with
the same reader phase. No downstream terminal-output property can be read off
the upstream abstraction, so a composed certificate needs a composed abstract
state, not a relabelling of the old one.

Together these are why the composition below rechecks a finite combined table
over merged global states rather than pairing two accepted local certificates.
`ExactPatchRefinementCertificate.decode` returns a complete `S.State`, so there
is no local-patch object to glue in the first place.
-/

namespace Tile
namespace Gadgets
namespace BitReaderChain

open Tile.ATAM
open Tile.Checker
open Tile.Gadgets.BitReader


/-! ## 1. The reader's mode-0 states, read in the enlarged system -/

/-- The reader's declared mode-0 start, transported. -/
def chainState0 : chainSystem.State := stateEmbed state0

/-- The reader's mode-0 finished state, transported. -/
def chainNext0 : chainSystem.State := stateEmbed next0

@[simp] theorem chainState0_val :
    (chainState0 : RawAssembly 3 (GluePort Glue)) = raw0 := rfl

@[simp] theorem chainNext0_val :
    (chainNext0 : RawAssembly 3 (GluePort Glue)) =
      raw0.place downCell downTile := rfl

/-- The reader's own step is still enabled: the enlargement adds successors and
removes none. -/
theorem chain_canAttach_downTile :
    chainSystem.CanAttach chainState0 downCell downTile := by decide

/-- The placement that performs the reader's mode-0 read. -/
def chainPlacement0 : chainSystem.Placement := ⟨downCell, downTile⟩

theorem chain_attach_eq_next0
    (h : chainSystem.CanAttach chainState0 downCell downTile) :
    chainSystem.attachState chainState0 downCell downTile h = chainNext0 :=
  Subtype.ext (by rw [chainSystem.attachState_val, chainState0_val]; rfl)

/-- A genuine one-placement run reaching the reader's finished state inside the
enlarged system. This is what makes the escape below reachable rather than
hypothetical. -/
theorem chain_run_to_next0 :
    chainSystem.PlacementRun chainState0 [chainPlacement0] chainNext0 := by
  refine System.PlacementRun.cons (placement := chainPlacement0)
    chain_canAttach_downTile ?_
  simp only [chainPlacement0]
  rw [chain_attach_eq_next0]
  exact System.PlacementRun.nil _

/-! ## 2. Issue (i): inventory extension breaks `successor_owned` -/

/-- **The escaping attachment.** With the collector in the inventory from the
start, the reader's own output enables a genuine attachment one cell beyond its
owned region. -/
theorem chain_canAttach_collector :
    chainSystem.CanAttach chainNext0 downOutCell downCollectorTile := by decide

/-- The escaping cell is inside the region the finite enumerator scans, so this
is a candidate the checker would have had to classify, not a cell outside its
field of view. -/
theorem downOutCell_mem_readerScanned :
    downOutCell ∈ (BitReader.spec mode0).scanned := by
  change downOutCell ∈ BitReader.footprint.scanned
  apply BitReader.footprint.escapeRing_subset_scanned
  rw [← downPort_neighbor]
  exact BitReader.footprint.neighbor_mem_escapeRing downPort_mem_outwardFaces

private theorem mem_candidates_of_scanned (G : GadgetSpec 3 Glue)
    (S : System 3 Glue) (st : S.State) (p : Geometry.Position 3)
    (t : TileType 3 (GluePort Glue)) (hscan : p ∈ G.scanned)
    (hattach : S.CanAttach st p t) : (p, t) ∈ candidates G S st := by
  unfold candidates
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hscan, hattach.1⟩, hattach⟩

attribute [local irreducible] candidates

theorem collector_mem_candidates :
    (downOutCell, downCollectorTile) ∈
      candidates (BitReader.spec mode0) chainSystem chainNext0 := by
  exact mem_candidates_of_scanned (BitReader.spec mode0) chainSystem chainNext0
    downOutCell downCollectorTile downOutCell_mem_readerScanned chain_canAttach_collector

/-- **The `successor_owned` clause is false in the enlarged system.** This is
the clause `ExactPatchRefinementCertificate` carries and the one
`noEscape_of_bool` supplies; on the same spec, same footprint and same reader
state it no longer holds. -/
theorem successor_owned_false_in_chainSystem :
    ¬ (∀ pt ∈ candidates (BitReader.spec mode0) chainSystem chainNext0,
        pt.1 ∈ (BitReader.spec mode0).footprint.owned) := by
  intro h
  exact downOutCell_notMem_owned
    (h (downOutCell, downCollectorTile) collector_mem_candidates)

/-- **The all-run conclusion is false too**, in exactly the shape
`no_escape_of_accept` delivers it: from the declared start, along a genuine
placement run, a genuine attachment is enabled outside the owned region. The
failure is therefore in the theorem, not only in its proof. -/
theorem no_escape_conclusion_false_in_chainSystem :
    ¬ (∀ (finish : chainSystem.State) (ps : List chainSystem.Placement),
        chainSystem.PlacementRun chainState0 ps finish →
        ∀ (p : Geometry.Position 3) (t : TileType 3 (GluePort Glue)),
          chainSystem.CanAttach finish p t →
            p ∈ BitReader.footprint.owned) := by
  intro h
  exact downOutCell_notMem_owned
    (h chainNext0 [chainPlacement0] chain_run_to_next0 downOutCell
      downCollectorTile chain_canAttach_collector)

/-! ## 3. Issue (ii): the escape leaves the patch geometrically -/

/-- The escaping cell is outside the reader's owned region and inside its
escape ring: a real departure, not a shared boundary cell. -/
theorem downOutCell_escapes_reader :
    downOutCell ∉ BitReader.footprint.owned ∧
      downOutCell ∈ BitReader.footprint.escapeRing :=
  ⟨downOutCell_notMem_owned, by decide⟩

/-! ## 4. Issue (iii): the abstract event does not transfer -/

/-- The reader's abstraction, re-read on chain states. It is the same function
of the same two cells; nothing about it mentions a consumer. -/
def readerPhaseOf (st : chainSystem.State) : Phase :=
  let d := (st : RawAssembly 3 (GluePort Glue)) downCell = some downTile
  let u := (st : RawAssembly 3 (GluePort Glue)) upCell = some upTile
  if d then (if u then Phase.both else Phase.zero)
  else (if u then Phase.one else Phase.waiting)

/-- The state reached by taking the handoff. -/
def chainCollected0 : chainSystem.State :=
  ⟨(raw0.place downCell downTile).place downOutCell downCollectorTile,
    by simpa only [chainSystem.attachState_val, chainNext0_val] using
      (chainSystem.attachState chainNext0 downOutCell downCollectorTile
        chain_canAttach_collector).2⟩

@[simp] theorem chainCollected0_val :
    (chainCollected0 : RawAssembly 3 (GluePort Glue)) =
      (raw0.place downCell downTile).place downOutCell downCollectorTile := rfl

theorem readerPhase_chainNext0 : readerPhaseOf chainNext0 = Phase.zero := by
  unfold readerPhaseOf; rw [chainNext0_val]; decide

theorem readerPhase_chainCollected0 :
    readerPhaseOf chainCollected0 = Phase.zero := by
  unfold readerPhaseOf; rw [chainCollected0_val]; decide

/-- The two states really are different: the collector cell is occupied in one
and vacant in the other. -/
theorem chainNext0_ne_chainCollected0 : chainNext0 ≠ chainCollected0 := by
  intro h
  have hval : (raw0.place downCell downTile) downOutCell =
      ((raw0.place downCell downTile).place downOutCell downCollectorTile)
        downOutCell :=
    congrArg (fun st : chainSystem.State => st.1 downOutCell) h
  exact absurd hval (by decide)

/-- **The upstream abstraction is blind to the handoff.** Two distinct chain
states, one on each side of the consumer's attachment, carry the same reader
phase. So the upstream abstract state cannot express the downstream terminal
output, and a composed certificate needs a composed abstraction rather than a
relabelling of this one. -/
theorem readerPhase_blind_to_collector :
    chainNext0 ≠ chainCollected0 ∧
      readerPhaseOf chainNext0 = readerPhaseOf chainCollected0 :=
  ⟨chainNext0_ne_chainCollected0,
    readerPhase_chainNext0.trans readerPhase_chainCollected0.symm⟩

end BitReaderChain
end Gadgets
end Tile
