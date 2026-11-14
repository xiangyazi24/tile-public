/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.CausalProjection
public import Tile.ATAM.OmegaCausalProjection
public import Tile.Section4.Round3.R5StarConstruction
public import Tile.Section4.Round3.R5StarOutgoingSource

@[expose] public section


/-! Actual physical aliases and finite/omega seed histories of the repaired
construction. M3 §1 clauses 1--2 and §4.3's finite dependency histories. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarHistory
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
universe u
noncomputable section

/-- The fixed repaired data of M1/M2 §0.1, `docs/r5-m1m2-proof.md:11–39`. -/
abbrev data (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) := R5StarConstruction.codeData code hcode hseed 0 []

/-- The paper simulator S*, with its exact new stock and unchanged native seed. -/
abbrev simulator (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) := R5StarConstruction.simulator code hcode hseed 0 []

/-- The paper prime representation R' on the fixed native scale. -/
abbrev representation (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) := R5StarConstruction.representation code hcode hseed 0 []

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

/-- The physical alias substrate of CP30 `GLOBAL-ORIENTATION-PROOF.md`,
“Actual joined carrier and dependency ledger”. These are complete-function
presentations, before the causal role refinement (in particular, LEG face roles). -/
abbrev PhysicalAlias := Σ f : DelayDepositRepairStock.starInventory.Fam,
  (DelayDepositRepairStock.starInventory.family f).Index

/-- The exact installed six-face function presented by one inventory alias. -/
def aliasTile (a : PhysicalAlias) : TileType 3 (GluePort String) :=
  (DelayDepositRepairStock.starInventory.family a.1).gen a.2

/-- Every physical alias is a member of the repaired installed stock. -/
theorem aliasTile_mem (a : PhysicalAlias) :
    aliasTile a ∈ DelayDepositRepairStock.starInventory.stock :=
  Inventory.mem_stock_iff_gen.mpr ⟨a.1,a.2,rfl⟩

/-- Every installed complete function retains an actual source generator alias.
No quotient or choice of a predecessor direction is made here. -/
theorem mem_stock_iff_alias (t : TileType 3 (GluePort String)) :
    t ∈ DelayDepositRepairStock.starInventory.stock ↔ ∃ a : PhysicalAlias, aliasTile a = t := by
  constructor
  · intro h
    obtain ⟨f,i,hi⟩ := Inventory.mem_stock_iff_gen.mp h
    exact ⟨⟨f,i⟩,hi⟩
  · rintro ⟨a,rfl⟩
    exact aliasTile_mem a

/-- A source alias attached to an actual chronological placement occurrence.
The occurrence identity is the existing history index, rather than a new
semantic occurrence universe; equal physical values may retain different aliases. -/
structure OccurrenceAlias (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1)
    {placements : List (simulator code hcode hseed).Placement}
    (occurrence : (simulator code hcode hseed).PlacementOccurrence placements) where
  sourceAlias : PhysicalAlias
  tile_eq : aliasTile sourceAlias = occurrence.placement.tile

/-- Every event of an actual repaired source run has such an installed alias.
This supplies only the physical part of M3 §1 clause 2, not word registration. -/
theorem occurrenceAlias_nonempty (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1)
    {start finish : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    (run : (simulator code hcode hseed).PlacementRun start placements finish)
    (occurrence : (simulator code hcode hseed).PlacementOccurrence placements) :
    Nonempty (OccurrenceAlias code hcode hseed occurrence) := by
  have ht := run.tile_mem (simulator code hcode hseed) (List.get_mem placements occurrence)
  rw [R5StarConstruction.simulator_stock] at ht
  obtain ⟨a,ha⟩ := (mem_stock_iff_alias occurrence.placement.tile).mp ht
  exact ⟨⟨a,ha⟩⟩

/-- M3 §1 clause 1 uses the physical support API of the actual placement run.
At temperature one each chosen parent is initial or strictly earlier and its
single physical bond already reaches the installed system threshold. -/
def sourceSupport (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1)
    {start finish : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    (run : (simulator code hcode hseed).PlacementRun start placements finish) :
    (simulator code hcode hseed).PlacementSupportCertificate run :=
  run.supportCertificate_of_temperatureOne (simulator code hcode hseed)
    (R5StarConstruction.simulator_temperature code hcode hseed 0 [])

/-- One actual seed history of the repaired simulator, finite or omega.
The omega presentation fixes its placement trace once; finite prefixes do not
choose new placements for its chronological occurrences. M3 §1 clause 1. -/
inductive SourceHistory (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (finish : (simulator code hcode hseed).State) where
  | finite (placements : List (simulator code hcode hseed).Placement)
      (run : (simulator code hcode hseed).PlacementRun
        (simulator code hcode hseed).seedState placements finish)
  | omega (source : (simulator code hcode hseed).OmegaSequence
        (simulator code hcode hseed).seedState)
      (trace : System.OmegaCausalProjection.OmegaPlacementTrace
        (simulator code hcode hseed) source)
      (finish_eq : source.limitState (simulator code hcode hseed) = finish)

namespace SourceHistory
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}

/-- Noninitial identities are precisely the actual history's existing indices. -/
def NonseedOccurrence (history : SourceHistory code hcode hseed finish) : Type :=
  match history with
  | .finite placements _ => (simulator code hcode hseed).PlacementOccurrence placements
  | .omega _ _ _ => Nat

/-- The physical placement attached to one noninitial chronological identity. -/
def placement (history : SourceHistory code hcode hseed finish)
    (o : history.NonseedOccurrence) : (simulator code hcode hseed).Placement :=
  match history with
  | .finite _ _ => o.placement
  | .omega _ trace _ => trace.placement o

/-- Birth rank belongs to the chosen history, not to a tile value or owner. -/
def rank (history : SourceHistory code hcode hseed finish)
    (o : history.NonseedOccurrence) : Nat :=
  match history with
  | .finite _ _ => o.val
  | .omega _ _ _ => o

/-- Strictly earlier means strictly earlier in this one chosen production. -/
def Before (history : SourceHistory code hcode hseed finish)
    (parent child : history.NonseedOccurrence) : Prop :=
  history.rank parent < history.rank child

/-- The physical parent certificate uses the existing finite/omega APIs.
It carries positive bonds and actual earlier occurrences, not semantic data. -/
def SupportCertificate (history : SourceHistory code hcode hseed finish) : Type :=
  match history with
  | .finite _ run => (simulator code hcode hseed).PlacementSupportCertificate run
  | .omega _ trace _ =>
      System.OmegaCausalProjection.OmegaPlacementSupportCertificate trace

/-- Every such history has the installed temperature-one physical certificate. -/
def support (history : SourceHistory code hcode hseed finish) :
    history.SupportCertificate := by
  cases history with
  | finite placements run =>
    exact sourceSupport code hcode hseed run
  | omega source trace finish_eq =>
    exact System.OmegaCausalProjection.OmegaPlacementSupportCertificate.ofTemperatureOne
      trace (R5StarConstruction.simulator_temperature code hcode hseed 0 [])

/-- A history witness implies genuine seed producibility, including omega. -/
theorem producible (history : SourceHistory code hcode hseed finish) :
    (simulator code hcode hseed).Producible finish := by
  cases history with
  | finite placements run => exact Or.inl (run.toFiniteProduces (simulator code hcode hseed))
  | omega source trace finish_eq => exact Or.inr ⟨source,finish_eq⟩

/-- Conversely, every paper-facing producible state has an actual history
presentation. No finite-support restriction is added. -/
theorem nonempty_of_producible
    (h : (simulator code hcode hseed).Producible finish) :
    Nonempty (SourceHistory code hcode hseed finish) := by
  rcases h with hfinite | ⟨source,hsource⟩
  · obtain ⟨placements,run⟩ := System.PlacementRun.exists_of_finiteProduces
      (simulator code hcode hseed) hfinite
    exact ⟨.finite placements run⟩
  · exact ⟨.omega source
      (System.OmegaCausalProjection.OmegaPlacementTrace.ofOmega source) hsource⟩

/-- Every actual nonseed placement uses the exact repaired stock. -/
theorem placement_mem (history : SourceHistory code hcode hseed finish)
    (o : history.NonseedOccurrence) :
    (history.placement o).tile ∈ DelayDepositRepairStock.starInventory.stock := by
  rw [← R5StarConstruction.simulator_stock code hcode hseed 0 []]
  cases history with
  | finite placements run => exact run.tile_mem _ (List.get_mem placements o)
  | omega source trace finish_eq => exact (trace.enabled o).1

/-- A rank lookup preserves the actual finite/omega placement presentation.
Finite out-of-range ranks have no occurrence. This is the chronology adapter
for source-module birth references, not an interpretation of arbitrary names. -/
def lookup (history : SourceHistory code hcode hseed finish) (n : Nat) :
    Option (Position 3 × TileType 3 (GluePort String)) :=
  match history with
  | .finite placements _ => placements[n]?.map fun pl => (pl.position,pl.tile)
  | .omega _ trace _ => some ((trace.placement n).position,(trace.placement n).tile)

/-- A chosen nonseed occurrence is found at exactly its source birth rank. -/
theorem lookup_rank (history : SourceHistory code hcode hseed finish)
    (o : history.NonseedOccurrence) :
    history.lookup (history.rank o) =
      some ((history.placement o).position,(history.placement o).tile) := by
  cases history with
  | finite placements run =>
    change Fin placements.length at o
    change placements[o.val]?.map (fun pl => (pl.position,pl.tile)) =
      some ((placements.get o).position,(placements.get o).tile)
    rw [List.getElem?_eq_getElem o.isLt,List.get_eq_getElem]
    rfl
  | omega source trace finish_eq => rfl

/-- The whole physical node of every nonseed occurrence is present in the
exact final assembly. Omega occurrences use their actual finite prefix and
immutability into the union, with no stabilization premise. -/
theorem nodeAtFinal (history : SourceHistory code hcode hseed finish)
    (o : history.NonseedOccurrence) :
    finish.1 (history.placement o).position = some (history.placement o).tile := by
  cases history with
  | finite placements run =>
    exact run.final_value_of_mem _ (List.get_mem placements o)
  | omega source trace finish_eq =>
    change Nat at o
    have hmem : trace.placement o ∈ trace.prefixPlacements (o+1) := by
      unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements
      exact List.mem_ofFn.mpr ⟨⟨o,Nat.lt_succ_self o⟩,rfl⟩
    have hstage := (trace.prefixRun (o+1)).final_value_of_mem
      (simulator code hcode hseed) hmem
    have hlimit : (source.limitState (simulator code hcode hseed)).1
        (trace.placement o).position = some (trace.placement o).tile := by
      simpa only [System.OmegaSequence.limitState_val] using
        source.stage_le_limitRaw (simulator code hcode hseed) (o+1) _ _ hstage
    change finish.1 (trace.placement o).position = some (trace.placement o).tile
    rw [← finish_eq]
    exact hlimit

/-- The actual finite chronological prefix strictly before this birth.
For an omega history this is its fixed placement trace, not a separately
chosen production of a smaller assembly. M3 §1, clauses 1 and 4. -/
def placementsBefore (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) : List (simulator code hcode hseed).Placement :=
  match history with
  | .finite placements _ => placements.take child.val
  | .omega _ trace _ => trace.prefixPlacements child

/-- A finite past is a replay of precisely the earlier occurrences of the
chosen history. Its state is unique even when enabledness has many proofs. -/
structure FinitePast (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) where
  state : (simulator code hcode hseed).State
  run : (simulator code hcode hseed).PlacementRun
    (simulator code hcode hseed).seedState (history.placementsBefore child) state

/-- Every birth, also in an omega production, has its actual finite past. -/
theorem finitePast_nonempty (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) : Nonempty (history.FinitePast child) := by
  cases history with
  | finite placements run =>
    change Fin placements.length at child
    obtain ⟨state,leading,trailing⟩ := run.splitAt (simulator code hcode hseed)
      child.val (Nat.le_of_lt child.isLt)
    exact ⟨⟨state,leading⟩⟩
  | omega source trace finish_eq =>
    change Nat at child
    exact ⟨⟨source.state child,trace.prefixRun child⟩⟩

/-- Choosing another proof of the same finite past cannot change its state. -/
theorem FinitePast.state_eq {history : SourceHistory code hcode hseed finish}
    {child : history.NonseedOccurrence} (first second : history.FinitePast child) :
    first.state = second.state :=
  first.run.final_unique (simulator code hcode hseed) second.run

/-- The source module's scalar reference is interpreted by this one
history's actual seed and birth lookup. No source ownership is asserted. -/
def Binds (history : SourceHistory code hcode hseed finish)
    (ref : R5StarOutgoingSource.EntryRef) (position : Position 3)
    (tile : TileType 3 (GluePort String)) : Prop :=
  R5StarOutgoingSource.HistoryBinding (simulator code hcode hseed).seed
    history.lookup ref position tile

/-- Initial atoms precede every noninitial birth; other references must
name a strictly smaller rank of this same history. Extension certificates
transport ranks by their occurrence embedding, rather than freezing them. -/
def Earlier (history : SourceHistory code hcode hseed finish)
    (ref : R5StarOutgoingSource.EntryRef) (child : history.NonseedOccurrence) : Prop :=
  match ref with
  | .seed _ => True
  | .birth rank => rank < history.rank child

/-- A reference to a genuinely earlier full physical atom. The reference
does not carry a presumed semantic owner or a represented-parent premise. -/
structure EarlierAtom (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) where
  ref : R5StarOutgoingSource.EntryRef
  position : Position 3
  tile : TileType 3 (GluePort String)
  bound : history.Binds ref position tile
  earlier : history.Earlier ref child

/-- The chosen physical parent is an actual earlier atom and a positive
bond at the child's declared incoming face. A semantic cross-owner Commit
is deliberately not a field of this raw physical relation. M3 §1 clause 1. -/
structure PositiveParent (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) where
  atom : history.EarlierAtom child
  direction : Direction 3
  adjacent : Position.translate direction.step (history.placement child).position = atom.position
  positive : 0 < bondStrength (simulator code hcode hseed).glue.interactionLaw
    (history.placement child).tile atom.tile direction

/-- Rescheduling retains actual occurrence nodes. It need not preserve
comparisons between unrelated absolute birth ranks. The separate lineage
extension relation preserves each required parent/material dependency.
Initial references stay at their literal sites. M3 §§4.3 and 5. -/
structure Embedding {other : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish)
    (nextHistory : SourceHistory code hcode hseed other) where
  rankMap : Nat → Nat
  lookup_preserved : ∀ n position tile, history.lookup n = some (position,tile) →
    nextHistory.lookup (rankMap n) = some (position,tile)

/-- Reference transport preserves exact full physical bindings. This
theorem imposes no invariant total ordering on an infinite lift tower. -/
theorem Embedding.binds_reindex {other : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish}
    {nextHistory : SourceHistory code hcode hseed other}
    (embedding : history.Embedding nextHistory)
    {ref : R5StarOutgoingSource.EntryRef} {position : Position 3}
    {tile : TileType 3 (GluePort String)} (bound : history.Binds ref position tile) :
    nextHistory.Binds (ref.reindex embedding.rankMap) position tile := by
  cases ref with
  | seed p => exact bound
  | birth n => exact embedding.lookup_preserved n position tile bound

end SourceHistory


#print axioms data
#print axioms simulator
#print axioms representation
#print axioms PhysicalAlias
#print axioms aliasTile
#print axioms aliasTile_mem
#print axioms mem_stock_iff_alias
#print axioms OccurrenceAlias
#print axioms occurrenceAlias_nonempty
#print axioms sourceSupport
#check @occurrenceAlias_nonempty
#check @sourceSupport
#print axioms SourceHistory
#print axioms SourceHistory.NonseedOccurrence
#print axioms SourceHistory.placement
#print axioms SourceHistory.rank
#print axioms SourceHistory.Before
#print axioms SourceHistory.SupportCertificate
#print axioms SourceHistory.support
#print axioms SourceHistory.producible
#print axioms SourceHistory.nonempty_of_producible
#print axioms SourceHistory.placement_mem
#check @SourceHistory.nonempty_of_producible
#check @SourceHistory.support
#print axioms SourceHistory.lookup
#print axioms SourceHistory.lookup_rank
#print axioms SourceHistory.nodeAtFinal
#check @SourceHistory.nodeAtFinal
#print axioms SourceHistory.placementsBefore
#print axioms SourceHistory.FinitePast
#print axioms SourceHistory.finitePast_nonempty
#print axioms SourceHistory.FinitePast.state_eq
#print axioms SourceHistory.Binds
#print axioms SourceHistory.Earlier
#print axioms SourceHistory.EarlierAtom
#print axioms SourceHistory.PositiveParent
#print axioms SourceHistory.Embedding
#print axioms SourceHistory.Embedding.binds_reindex
#check @SourceHistory.PositiveParent
#check @SourceHistory.Embedding.binds_reindex
#check @SourceHistory.finitePast_nonempty
#check @SourceHistory.FinitePast.state_eq

end
end Tile.Section4.Round3.R5StarHistory
