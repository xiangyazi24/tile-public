/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Data.List.OfFn
public import Tile.ATAM.CausalSandwich
public import Tile.ATAM.FiniteBlockChain
public import Tile.ATAM.OmegaReplay

@[expose] public section


/-!
# Coherent causal projection of an omega placement history

A finite causal projection may choose one threshold-sufficient physical parent
for every retained occurrence.  Repeating that choice independently at each
finite prefix is not coherent: an old occurrence can switch between two valid
parents, so the resulting finite cores need not be nested.  This module fixes
the source occurrence, its physical placement, and its selected physical
parent once on the global `Nat` clock of an omega run.  Every finite prefix is
then a literal restriction of that global data.

The retained histories are ordinary `PlacementRun`s in the original aTAM
system.  Consecutive retained prefixes either agree or differ by one genuine
attachment.  The existing `FiniteBlockChain` therefore removes empty source
rounds and produces either a finite retained result or a strict omega result.
Finally, `OmegaReplay` replays the omitted upper interval to the original
source limit.  No fairness, confluence, or alternate transition relation is
introduced.
-/

namespace Tile
namespace ATAM
namespace System
namespace OmegaCausalProjection

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable {S : System d Label} {start : S.State}
variable {source : S.OmegaSequence start}

/-! ## A globally fixed chronological placement trace

The source time `n : Nat` is the stable identity of the `n`th occurrence.
The selected placement data below is chosen once from the source `OneStep`;
finite prefixes never choose it again.
-/

/-- A fixed placement presentation of every transition in one strict omega
run.  `state_succ` records that the selected placement is exactly the source
transition, rather than merely another enabled event at the same stage. -/
structure OmegaPlacementTrace (S : System d Label) {start : S.State}
    (source : S.OmegaSequence start) where
  /-- The globally selected placement performed at source time `n`. -/
  placement : ℕ → S.Placement
  /-- The selected placement is enabled in the corresponding source stage. -/
  enabled : ∀ n, S.CanAttach (source.state n)
    (placement n).position (placement n).tile
  /-- Attaching the selected placement gives exactly the next source stage. -/
  state_succ : ∀ n, source.state (n + 1) =
    S.attachState (source.state n) (placement n).position (placement n).tile
      (enabled n)

theorem placementEvent_nonempty (source : S.OmegaSequence start)
    (n : ℕ) :
    ∃ placement : S.Placement,
      ∃ enabled : S.CanAttach (source.state n)
          placement.position placement.tile,
        source.state (n + 1) =
          S.attachState (source.state n) placement.position placement.tile
            enabled := by
  rcases (S.oneStep_iff_exists_canAttach
      (source.state n) (source.state (n + 1))).mp (source.step n) with
    ⟨position, tile, enabled, hstate⟩
  exact ⟨⟨position, tile⟩, enabled, hstate⟩

/-- Select one global placement function from the transitions of an omega
run.  Choice occurs only here, before any finite prefix is inspected. -/
def OmegaPlacementTrace.ofOmega (source : S.OmegaSequence start) :
    OmegaPlacementTrace S source where
  placement n := Classical.choose (placementEvent_nonempty source n)
  enabled n := Classical.choose
    (Classical.choose_spec (placementEvent_nonempty source n))
  state_succ n := Classical.choose_spec
    (Classical.choose_spec (placementEvent_nonempty source n))

namespace OmegaPlacementTrace

variable {source : S.OmegaSequence start}

/-- The first `n` globally fixed source placements, in source order.  Writing
the list as `ofFn` makes occurrence index and omega time the same number. -/
def prefixPlacements (trace : OmegaPlacementTrace S source) (n : ℕ) :
    List S.Placement :=
  List.ofFn fun i : Fin n => trace.placement i.1

/-- A source prefix contains exactly one selected placement per source time
strictly below its endpoint. -/
@[simp]
theorem length_prefixPlacements (trace : OmegaPlacementTrace S source)
    (n : ℕ) :
    (trace.prefixPlacements n).length = n := by
  simp [prefixPlacements]

/-- The source prefix ending at time zero contains no placements. -/
@[simp]
theorem prefixPlacements_zero (trace : OmegaPlacementTrace S source) :
    trace.prefixPlacements 0 = [] := by
  simp [prefixPlacements]

/-- Extending a source prefix appends exactly the globally selected event at
the old endpoint. -/
@[simp]
theorem prefixPlacements_succ (trace : OmegaPlacementTrace S source)
    (n : ℕ) :
    trace.prefixPlacements (n + 1) =
      trace.prefixPlacements n ++ [trace.placement n] := by
  simp only [prefixPlacements, List.ofFn_succ']
  simp only [Fin.val_castSucc, Fin.val_last, List.concat_eq_append]

/-- Looking up an occurrence in a source prefix recovers the globally fixed
placement carrying the same `Nat` time. -/
@[simp]
theorem prefixPlacements_get (trace : OmegaPlacementTrace S source) (n : ℕ)
    (occurrence : S.PlacementOccurrence (trace.prefixPlacements n)) :
      (trace.prefixPlacements n).get occurrence =
      trace.placement occurrence.1 := by
  rw [List.get_eq_getElem]
  simp only [prefixPlacements]
  rw [List.getElem_ofFn]

/-- The first `n` selected source events form a genuine placement run to the
actual `n`th omega stage.  This is a presentation of the existing source
dynamics, not a second transition relation. -/
theorem prefixRun (trace : OmegaPlacementTrace S source) (n : ℕ) :
    S.PlacementRun start (trace.prefixPlacements n) (source.state n) := by
  induction n with
  | zero =>
      have hnil : S.PlacementRun start [] start := PlacementRun.nil start
      simpa only [trace.prefixPlacements_zero, source.start] using hnil
  | succ n ih =>
      have hrun := ih.snoc S (trace.enabled n) (trace.state_succ n)
      simpa only [trace.prefixPlacements_succ] using hrun

end OmegaPlacementTrace

/-! ## One globally fixed physical and semantic dependency certificate

An initial parent names a tile already present at the source start.  A prior
parent names one earlier global occurrence.  The strict inequality is carried
by the data, so a finite prefix containing a child automatically contains the
index of its physical parent.
-/

/-- A physical support parent for one global omega occurrence. -/
inductive OmegaSupportParent {start : S.State}
    {source : S.OmegaSequence start}
    (trace : OmegaPlacementTrace S source)
    (child : ℕ) where
  /-- A support tile already present in the source start state. -/
  | initial
      (parent : Geometry.Position d × TileType d (GluePort Label))
      (present : start.1 parent.1 = some parent.2)
  /-- A support tile placed at an earlier global source time. -/
  | prior (parent : ℕ) (before : parent < child)

namespace OmegaSupportParent

/-- The labeled tile node denoted by a global support-parent witness. -/
def node {start : S.State} {source : S.OmegaSequence start}
    {trace : OmegaPlacementTrace S source} {child : ℕ}
    (parent : OmegaSupportParent trace child) :
    Geometry.Position d × TileType d (GluePort Label) :=
  match parent with
  | .initial node _ => node
  | .prior occurrence _ =>
      ((trace.placement occurrence).position,
        (trace.placement occurrence).tile)

/-- Return the global occurrence index of a noninitial support parent. -/
def occurrence? {start : S.State} {source : S.OmegaSequence start}
    {trace : OmegaPlacementTrace S source} {child : ℕ}
    (parent : OmegaSupportParent trace child) : Option ℕ :=
  match parent with
  | .initial _ _ => none
  | .prior occurrence _ => some occurrence

end OmegaSupportParent

/-- A globally selected parent whose oriented bond alone reaches the system
threshold for the child occurrence. -/
structure OmegaCertifiedSupportEdge {start : S.State}
    {source : S.OmegaSequence start}
    (trace : OmegaPlacementTrace S source)
    (child : ℕ) where
  /-- The globally fixed initial or prior support parent. -/
  parent : OmegaSupportParent trace child
  /-- The oriented parent bond reaches the system's attachment threshold. -/
  threshold : ThresholdRouteStep S.temperature S.glue.interactionLaw
    parent.node
    ((trace.placement child).position, (trace.placement child).tile)

/-- One fixed threshold-sufficient physical edge for every omega occurrence. -/
structure OmegaPlacementSupportCertificate
    {start : S.State} {source : S.OmegaSequence start}
    (trace : OmegaPlacementTrace S source) where
  /-- The globally fixed threshold-sufficient edge supporting each child. -/
  support : ∀ child, OmegaCertifiedSupportEdge trace child

/-- A global dependency certificate separates the selected physical support
edge from construction-defined semantic causality.  Both kinds of occurrence
dependency point strictly backward in the source clock. -/
structure OmegaPlacementDependencyCertificate
    {start : S.State} {source : S.OmegaSequence start}
    (trace : OmegaPlacementTrace S source) where
  /-- The globally fixed physical support certificate. -/
  physical : OmegaPlacementSupportCertificate trace
  /-- Construction-defined semantic parenthood on global occurrence times. -/
  SemanticPredecessor : ℕ → ℕ → Prop
  /-- Every semantic parent occurs strictly before its child. -/
  semantic_before : ∀ {parent child},
    SemanticPredecessor parent child → parent < child

namespace OmegaPlacementDependencyCertificate

/-- The selected global physical-parent relation on source occurrences. -/
def SupportPredecessor {start : S.State} {source : S.OmegaSequence start}
    {trace : OmegaPlacementTrace S source}
    (certificate : OmegaPlacementDependencyCertificate trace)
    (parent child : ℕ) : Prop :=
  (certificate.physical.support child).parent.occurrence? = some parent

/-- The union of globally fixed physical support and semantic dependencies. -/
def Predecessor {start : S.State} {source : S.OmegaSequence start}
    {trace : OmegaPlacementTrace S source}
    (certificate : OmegaPlacementDependencyCertificate trace)
    (parent child : ℕ) : Prop :=
  certificate.SupportPredecessor parent child ∨
    certificate.SemanticPredecessor parent child

/-- A global keep predicate is downward closed when retaining a child also
retains its fixed physical parent and every declared semantic parent. -/
def DownwardClosed {start : S.State} {source : S.OmegaSequence start}
    {trace : OmegaPlacementTrace S source}
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop) : Prop :=
  ∀ {parent child}, certificate.Predecessor parent child →
    keep child → keep parent

end OmegaPlacementDependencyCertificate

/-! ## Temperature-one extraction of the global physical certificate

For occurrence `n`, the finite temperature-one support extractor is applied
once to the canonical source prefix ending at `n+1`.  Its chosen parent is
then converted to a global `Nat` index.  Later finite restrictions reuse this
stored edge; they never invoke the extractor again.
-/

private def lastOccurrence (trace : OmegaPlacementTrace S source) (n : ℕ) :
    S.PlacementOccurrence (trace.prefixPlacements (n + 1)) :=
  ⟨n, by simp⟩

private theorem lastOccurrence_node (trace : OmegaPlacementTrace S source)
    (n : ℕ) :
    (lastOccurrence trace n).node =
      ((trace.placement n).position, (trace.placement n).tile) := by
  unfold PlacementOccurrence.node PlacementOccurrence.placement
  rw [trace.prefixPlacements_get]
  simp [lastOccurrence]

theorem globalSupportEdge_nonempty
    (trace : OmegaPlacementTrace S source)
    (htemperature : S.TemperatureOne) (child : ℕ) :
    Nonempty (OmegaCertifiedSupportEdge trace child) := by
  let run := trace.prefixRun (child + 1)
  let finiteCertificate :=
    run.supportCertificate_of_temperatureOne S htemperature
  let occurrence := lastOccurrence trace child
  rcases finiteCertificate.support occurrence with ⟨parent, hthreshold⟩
  cases parent with
  | initial parent present =>
      refine ⟨⟨OmegaSupportParent.initial parent present, ?_⟩⟩
      change ThresholdRouteStep S.temperature S.glue.interactionLaw
        parent occurrence.node at hthreshold
      rw [lastOccurrence_node] at hthreshold
      exact hthreshold
  | prior parent hbefore =>
      have hparent : parent.1 < child := by
        simpa only [PlacementOccurrence.Before, occurrence, lastOccurrence]
          using hbefore
      refine ⟨⟨OmegaSupportParent.prior parent.1 hparent, ?_⟩⟩
      have hparentNode : parent.node =
          ((trace.placement parent.1).position,
            (trace.placement parent.1).tile) := by
        unfold PlacementOccurrence.node PlacementOccurrence.placement
        rw [trace.prefixPlacements_get]
      change ThresholdRouteStep S.temperature S.glue.interactionLaw
        parent.node occurrence.node at hthreshold
      rw [hparentNode, lastOccurrence_node] at hthreshold
      exact hthreshold

/-- Every temperature-one omega trace has one globally selected physical
support edge per occurrence.  The selection is fixed before finite prefixes
are restricted. -/
def OmegaPlacementSupportCertificate.ofTemperatureOne
    (trace : OmegaPlacementTrace S source)
    (htemperature : S.TemperatureOne) :
    OmegaPlacementSupportCertificate trace where
  support child := Classical.choice
    (globalSupportEdge_nonempty trace htemperature child)

/-- Attach construction-defined chronological semantic dependencies to the
globally selected temperature-one physical support certificate. -/
def OmegaPlacementDependencyCertificate.ofTemperatureOne
    (trace : OmegaPlacementTrace S source)
    (htemperature : S.TemperatureOne)
    (SemanticPredecessor : ℕ → ℕ → Prop)
    (semantic_before : ∀ {parent child},
      SemanticPredecessor parent child → parent < child) :
    OmegaPlacementDependencyCertificate trace where
  physical :=
    OmegaPlacementSupportCertificate.ofTemperatureOne trace htemperature
  SemanticPredecessor := SemanticPredecessor
  semantic_before := semantic_before

/-! ## Literal restriction to finite source prefixes

The occurrence carrier in a prefix is `Fin n`, but every field below is
obtained by transporting the already fixed global data along `Fin.val`.
There is no choice operation in this section.
-/

namespace OmegaPlacementTrace

/-- The labeled node of a finite-prefix occurrence is the node of the global
source occurrence with the same natural-number index. -/
@[simp]
theorem prefixOccurrence_node (trace : OmegaPlacementTrace S source) (n : ℕ)
    (occurrence : S.PlacementOccurrence (trace.prefixPlacements n)) :
    occurrence.node =
      ((trace.placement occurrence.1).position,
        (trace.placement occurrence.1).tile) := by
  unfold PlacementOccurrence.node PlacementOccurrence.placement
  rw [trace.prefixPlacements_get]

end OmegaPlacementTrace

/-- The selected occurrences in prefix `n` are exactly those whose global
`Nat` indices satisfy the one fixed keep predicate. -/
def keptPrefix (trace : OmegaPlacementTrace S source)
    (keep : ℕ → Prop) (n : ℕ) :
    Finset (S.PlacementOccurrence (trace.prefixPlacements n)) := by
  classical
  exact Finset.univ.filter fun occurrence => keep occurrence.1

/-- Prefix selection is a literal restriction of the global keep predicate. -/
@[simp]
theorem mem_keptPrefix (trace : OmegaPlacementTrace S source)
    (keep : ℕ → Prop) (n : ℕ)
    (occurrence : S.PlacementOccurrence (trace.prefixPlacements n)) :
    occurrence ∈ keptPrefix trace keep n ↔ keep occurrence.1 := by
  classical
  simp [keptPrefix]

def restrictSupportParentAux
    (trace : OmegaPlacementTrace S source)
    (n : ℕ)
    (child : S.PlacementOccurrence (trace.prefixPlacements n))
    (parent : OmegaSupportParent trace child.1) :
    S.PlacementSupportParent start (trace.prefixPlacements n) child := by
  cases parent with
  | initial node present =>
      exact PlacementSupportParent.initial node present
  | prior parent before =>
      have hchild : child.1 < n := by
        simpa only [trace.length_prefixPlacements] using child.2
      let parentOccurrence :
          S.PlacementOccurrence (trace.prefixPlacements n) :=
        ⟨parent, by
          simpa only [trace.length_prefixPlacements] using
            (lt_trans before hchild)⟩
      refine PlacementSupportParent.prior parentOccurrence ?_
      change parent < child.1
      exact before

def restrictSupportEdgeAux
    (trace : OmegaPlacementTrace S source)
    (n : ℕ)
    (child : S.PlacementOccurrence (trace.prefixPlacements n))
    (edge : OmegaCertifiedSupportEdge trace child.1) :
    S.CertifiedSupportEdge start (trace.prefixPlacements n) child := by
  rcases edge with ⟨parent, threshold⟩
  cases parent with
  | initial node present =>
      refine ⟨restrictSupportParentAux trace n child
        (OmegaSupportParent.initial node present), ?_⟩
      change ThresholdRouteStep S.temperature S.glue.interactionLaw
        node child.node
      rw [trace.prefixOccurrence_node]
      exact threshold
  | prior parent before =>
      refine ⟨restrictSupportParentAux trace n child
        (OmegaSupportParent.prior parent before), ?_⟩
      have hparentNode :
          (restrictSupportParentAux trace n child
            (OmegaSupportParent.prior parent before)).node =
            ((trace.placement parent).position,
              (trace.placement parent).tile) := by
        exact trace.prefixOccurrence_node _ _
      rw [hparentNode, trace.prefixOccurrence_node]
      exact threshold

private theorem restrictSupportEdgeAux_occurrence_val
    (trace : OmegaPlacementTrace S source)
    (n : ℕ)
    (child : S.PlacementOccurrence (trace.prefixPlacements n))
    (edge : OmegaCertifiedSupportEdge trace child.1) :
    (restrictSupportEdgeAux trace n child edge).parent.occurrence?.map Fin.val =
      edge.parent.occurrence? := by
  rcases edge with ⟨parent, threshold⟩
  cases parent <;>
    simp [restrictSupportEdgeAux, restrictSupportParentAux,
      PlacementSupportParent.occurrence?, OmegaSupportParent.occurrence?]

def restrictSupportEdge
    {trace : OmegaPlacementTrace S source}
    (certificate : OmegaPlacementDependencyCertificate trace)
    (n : ℕ)
    (child : S.PlacementOccurrence (trace.prefixPlacements n)) :
    S.CertifiedSupportEdge start (trace.prefixPlacements n) child :=
  restrictSupportEdgeAux trace n child
    (certificate.physical.support child.1)

/-- Restrict one global dependency certificate to prefix `n`.  Physical
parents and semantic edges are transported by index; neither is reselected. -/
def OmegaPlacementDependencyCertificate.restrictToPrefix
    {trace : OmegaPlacementTrace S source}
    (certificate : OmegaPlacementDependencyCertificate trace)
    (n : ℕ) :
    S.PlacementDependencyCertificate (trace.prefixRun n) where
  support := ⟨fun child => restrictSupportEdge certificate n child⟩
  SemanticPredecessor parent child :=
    certificate.SemanticPredecessor parent.1 child.1
  semantic_before := by
    intro parent child hsemantic
    exact certificate.semantic_before hsemantic

/-- Reading the occurrence index of a restricted physical parent recovers
exactly the globally selected parent index.  `none` denotes initial support. -/
@[simp]
theorem restrictToPrefix_support_occurrence_val
    {trace : OmegaPlacementTrace S source}
    (certificate : OmegaPlacementDependencyCertificate trace)
    (n : ℕ)
    (child : S.PlacementOccurrence (trace.prefixPlacements n)) :
    ((certificate.restrictToPrefix n).support.support child).parent.occurrence?.map
        Fin.val =
      (certificate.physical.support child.1).parent.occurrence? := by
  exact restrictSupportEdgeAux_occurrence_val trace n child
    (certificate.physical.support child.1)

/-- Semantic dependency restriction is exactly pullback along `Fin.val`. -/
@[simp]
theorem restrictToPrefix_semantic_iff
    {trace : OmegaPlacementTrace S source}
    (certificate : OmegaPlacementDependencyCertificate trace)
    (n : ℕ)
    (parent child : S.PlacementOccurrence (trace.prefixPlacements n)) :
    (certificate.restrictToPrefix n).SemanticPredecessor parent child ↔
      certificate.SemanticPredecessor parent.1 child.1 := by
  rfl

/-- Global downward closure restricts to dependency downward closure in every
finite prefix.  The proof consumes the exact transported parent identities,
not merely the existence of some valid finite support. -/
theorem OmegaPlacementDependencyCertificate.restrictToPrefix_downwardClosed
    {trace : OmegaPlacementTrace S source}
    {certificate : OmegaPlacementDependencyCertificate trace}
    {keep : ℕ → Prop}
    (hclosed : certificate.DownwardClosed keep) (n : ℕ) :
    (certificate.restrictToPrefix n).DownwardClosed
      (keptPrefix trace keep n) := by
  intro parent child hpredecessor hchild
  have hkeepChild : keep child.1 :=
    (mem_keptPrefix trace keep n child).mp hchild
  have hglobal : certificate.Predecessor parent.1 child.1 := by
    rcases hpredecessor with hphysical | hsemantic
    · left
      unfold PlacementDependencyCertificate.SupportPredecessor at hphysical
      unfold OmegaPlacementDependencyCertificate.SupportPredecessor
      have hmapped := congrArg (Option.map Fin.val) hphysical
      simpa only [Option.map_some,
        restrictToPrefix_support_occurrence_val] using hmapped
    · exact Or.inr hsemantic
  exact (mem_keptPrefix trace keep n parent).mpr
    (hclosed hglobal hkeepChild)

/-! ## One retained history shared by all finite prefixes

The list below is defined directly from the global keep predicate and source
clock.  Its successor equation is consequently append-or-equal by definition;
the finite causal sandwich is used only to prove that this fixed list is a
legal aTAM history.
-/

/-- The globally fixed retained placements before source time `n`. -/
def retainedPlacements (trace : OmegaPlacementTrace S source)
    (keep : ℕ → Prop) (n : ℕ) : List S.Placement := by
  classical
  exact ((List.range n).filter keep).map trace.placement

/-- No globally retained placement occurs before source time zero. -/
@[simp]
theorem retainedPlacements_zero (trace : OmegaPlacementTrace S source)
    (keep : ℕ → Prop) :
    retainedPlacements trace keep 0 = [] := by
  simp [retainedPlacements]

/-- A kept source event is appended to the preceding retained history. -/
theorem retainedPlacements_succ_of_keep
    (trace : OmegaPlacementTrace S source)
    (keep : ℕ → Prop) (n : ℕ) (hkeep : keep n) :
    retainedPlacements trace keep (n + 1) =
      retainedPlacements trace keep n ++ [trace.placement n] := by
  classical
  simp [retainedPlacements, List.range_succ, hkeep]

/-- A discarded source event leaves the retained history unchanged. -/
theorem retainedPlacements_succ_of_not_keep
    (trace : OmegaPlacementTrace S source)
    (keep : ℕ → Prop) (n : ℕ) (hkeep : ¬keep n) :
    retainedPlacements trace keep (n + 1) =
      retainedPlacements trace keep n := by
  classical
  simp [retainedPlacements, List.range_succ, hkeep]

private theorem map_ofFn_fin_val (n : ℕ) :
    List.map Fin.val (List.ofFn fun i : Fin n => i) = List.range n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ']
      simp only [List.map_append, List.map_singleton,
        Fin.val_last, List.concat_eq_append, List.range_succ]
      have hcast :
          List.map (@Fin.val (n + 1))
              (List.ofFn fun i : Fin n => i.castSucc) =
            List.map (@Fin.val n) (List.ofFn fun i : Fin n => i) := by
        rw [List.ofFn_comp']
        simp only [List.map_map]
        apply List.map_congr_left
        intro i hi
        exact Fin.val_castSucc i
      rw [hcast]
      exact congrArg (fun values => values ++ [n]) ih

/-- The finite projector's retained list is exactly the direct global
retained history, not an independently selected subtrace. -/
theorem retainedPlacements_eq_finite
    (trace : OmegaPlacementTrace S source)
    (keep : ℕ → Prop) (n : ℕ) :
    S.retainedPlacements (trace.prefixPlacements n)
        (keptPrefix trace keep n) =
      retainedPlacements trace keep n := by
  classical
  unfold System.retainedPlacements
  unfold retainedPlacements
  change
    List.map (fun occurrence =>
      (trace.prefixPlacements n).get occurrence)
      (List.filter (fun occurrence =>
        decide (occurrence ∈ keptPrefix trace keep n))
        (List.ofFn fun occurrence :
          S.PlacementOccurrence (trace.prefixPlacements n) => occurrence)) =
    List.map trace.placement
      (List.filter (fun index => decide (keep index)) (List.range n))
  have hnodes :
      List.map (fun occurrence :
        S.PlacementOccurrence (trace.prefixPlacements n) => occurrence.1)
        (List.ofFn fun occurrence => occurrence) = List.range n := by
    simpa only [trace.length_prefixPlacements] using
      map_ofFn_fin_val (trace.prefixPlacements n).length
  have hfilter :
      List.filter (fun occurrence =>
        decide (occurrence ∈ keptPrefix trace keep n))
          (List.ofFn fun occurrence :
            S.PlacementOccurrence (trace.prefixPlacements n) => occurrence) =
      List.filter (fun occurrence => decide (keep occurrence.1))
          (List.ofFn fun occurrence :
            S.PlacementOccurrence (trace.prefixPlacements n) => occurrence) := by
    apply List.filter_congr
    intro occurrence hoccurrence
    exact decide_eq_decide.mpr
      (mem_keptPrefix trace keep n occurrence)
  calc
    List.map (fun occurrence =>
        (trace.prefixPlacements n).get occurrence)
        (List.filter (fun occurrence =>
          decide (occurrence ∈ keptPrefix trace keep n))
          (List.ofFn fun occurrence :
            S.PlacementOccurrence (trace.prefixPlacements n) => occurrence)) =
      List.map (fun occurrence => trace.placement occurrence.1)
        (List.filter (fun occurrence => decide (keep occurrence.1))
          (List.ofFn fun occurrence :
            S.PlacementOccurrence (trace.prefixPlacements n) => occurrence)) := by
          rw [hfilter]
          apply List.map_congr_left
          intro occurrence hoccurrence
          rw [trace.prefixPlacements_get]
    _ = List.map trace.placement
        (List.filter (fun index => decide (keep index))
          (List.map (fun occurrence :
            S.PlacementOccurrence (trace.prefixPlacements n) => occurrence.1)
            (List.ofFn fun occurrence => occurrence))) := by
          rw [List.filter_map]
          simp only [List.map_map]
          apply List.map_congr_left
          intro occurrence hoccurrence
          rfl
    _ = List.map trace.placement
        (List.filter (fun index => decide (keep index)) (List.range n)) := by
          rw [hnodes]

/-! ## Coherent finite causal sandwiches

The finite theorem may choose a state witnessing the retained run, but its
placement list is the globally fixed `retainedPlacements`.  Finish uniqueness
therefore makes this state choice extensional; no occurrence, support parent,
or semantic parent is selected at prefix time.
-/

/-- The finite causal sandwich obtained by restricting the one global
certificate and one global keep predicate to source prefix `n`. -/
def prefixSandwich
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    (n : ℕ) :
    S.FiniteCausalSandwich (trace.prefixRun n) (keptPrefix trace keep n) :=
  Classical.choice
    ((trace.prefixRun n).exists_finiteCausalSandwich S
      (certificate.restrictToPrefix n) (keptPrefix trace keep n)
      (certificate.restrictToPrefix_downwardClosed hclosed n))

/-- The legal state reached by the globally retained placements before source
time `n`. -/
def prefixCore
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    (n : ℕ) : S.State :=
  (prefixSandwich trace certificate keep hclosed n).core

/-- The prefix core is reached by exactly the direct global retained list,
in source order. -/
theorem prefixCore_retainedRun
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    (n : ℕ) :
    S.PlacementRun start (retainedPlacements trace keep n)
      (prefixCore trace certificate keep hclosed n) := by
  simpa only [prefixCore, retainedPlacements_eq_finite] using
    (prefixSandwich trace certificate keep hclosed n).retainedRun

/-- Every retained prefix core is a subconfiguration of the matching source
omega stage. -/
theorem prefixCore_le_sourceStage
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    (n : ℕ) :
    Configuration.IsSubconfiguration
      (prefixCore trace certificate keep hclosed n).1 (source.state n).1 :=
  (prefixSandwich trace certificate keep hclosed n).belowRealization

/-- Replaying the discarded events of one finite source prefix recovers the
exact corresponding source stage. -/
theorem prefixCore_replay_to_sourceStage
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    (n : ℕ) :
    S.FiniteProduces (prefixCore trace certificate keep hclosed n)
      (source.state n) :=
  (prefixSandwich trace certificate keep hclosed n).replayToRealization

/-! ## Consecutive cores are equal or one genuine aTAM step -/

/-- If two runs from the same start have placement lists `xs` and
`xs ++ [placement]`, their final states differ by the genuine attachment of
that last placement. -/
theorem oneStep_of_placementRun_snoc (S : System d Label)
    {first middle finish : S.State} {xs : List S.Placement}
    {placement : S.Placement}
    (left : S.PlacementRun first xs middle)
    (right : S.PlacementRun first (xs ++ [placement]) finish) :
    S.OneStep middle finish := by
  rcases right.splitAppend S xs [placement] with
    ⟨split, leading, suffix⟩
  have hsplit : split = middle := leading.final_unique S left
  subst split
  cases suffix with
  | @cons _ _ _ _ enabled tail =>
      cases tail
      exact S.canAttach_oneStep middle placement.position placement.tile enabled

/-- The zeroth retained prefix core is the source start state. -/
@[simp]
theorem prefixCore_zero
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep) :
    prefixCore trace certificate keep hclosed 0 = start := by
  have run := prefixCore_retainedRun trace certificate keep hclosed 0
  rw [retainedPlacements_zero] at run
  exact (PlacementRun.nil_iff S start _).mp run

/-- A retained source event advances the prefix core by one genuine aTAM
attachment. -/
theorem prefixCore_succ_of_keep
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    (n : ℕ) (hkeep : keep n) :
    S.OneStep (prefixCore trace certificate keep hclosed n)
      (prefixCore trace certificate keep hclosed (n + 1)) := by
  apply oneStep_of_placementRun_snoc S
    (prefixCore_retainedRun trace certificate keep hclosed n)
  simpa only [retainedPlacements_succ_of_keep trace keep n hkeep] using
    prefixCore_retainedRun trace certificate keep hclosed (n + 1)

/-- A discarded source event leaves the prefix core unchanged. -/
theorem prefixCore_succ_of_not_keep
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    (n : ℕ) (hkeep : ¬keep n) :
    prefixCore trace certificate keep hclosed (n + 1) =
      prefixCore trace certificate keep hclosed n := by
  have later := prefixCore_retainedRun trace certificate keep hclosed (n + 1)
  rw [retainedPlacements_succ_of_not_keep trace keep n hkeep] at later
  exact later.final_unique S
    (prefixCore_retainedRun trace certificate keep hclosed n)

/-- Consecutive prefix cores are either related by one genuine attachment or
are equal.  Which branch holds is determined by the global keep predicate. -/
theorem prefixCore_succ
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    (n : ℕ) :
    S.OneStep (prefixCore trace certificate keep hclosed n)
        (prefixCore trace certificate keep hclosed (n + 1)) ∨
      prefixCore trace certificate keep hclosed (n + 1) =
        prefixCore trace certificate keep hclosed n := by
  classical
  by_cases hkeep : keep n
  · exact Or.inl
      (prefixCore_succ_of_keep trace certificate keep hclosed n hkeep)
  · exact Or.inr
      (prefixCore_succ_of_not_keep trace certificate keep hclosed n hkeep)

/-- Consecutive retained prefix cores form a finite-production block.  The
block is a singleton genuine step when the source event is kept and reflexive
otherwise. -/
theorem prefixCore_block
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    (n : ℕ) :
    S.FiniteProduces (prefixCore trace certificate keep hclosed n)
      (prefixCore trace certificate keep hclosed (n + 1)) := by
  by_cases hkeep : keep n
  · exact Relation.ReflTransGen.single
      (prefixCore_succ_of_keep trace certificate keep hclosed n hkeep)
  · have heq :=
      prefixCore_succ_of_not_keep trace certificate keep hclosed n hkeep
    rw [heq]
    exact Relation.ReflTransGen.refl

/-! ## Compression as one existing finite block chain

Each source clock tick is one block.  Empty retained blocks are left
reflexive here and removed only by `FiniteBlockChain`'s existing compression.
-/

/-- The coherent retained prefix cores, grouped into one finite block chain
on the original aTAM production relation. -/
def retainedBlockChain
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep) :
    S.FiniteBlockChain start where
  boundary n := prefixCore trace certificate keep hclosed n
  boundary_zero := prefixCore_zero trace certificate keep hclosed
  block n := prefixCore_block trace certificate keep hclosed n

/-- The `n`th retained block boundary lies below the matching source omega
stage. -/
theorem retainedBoundary_le_sourceStage
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    (n : ℕ) :
    Configuration.IsSubconfiguration
      ((retainedBlockChain trace certificate keep hclosed).boundary n).1
      (source.state n).1 :=
  prefixCore_le_sourceStage trace certificate keep hclosed n

/-- The union of all retained block boundaries is below the union of the
source omega stages. -/
theorem retainedLimitRaw_le_sourceLimitRaw
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep) :
    Configuration.IsSubconfiguration
      (retainedBlockChain trace certificate keep hclosed).limitRaw
      (source.limitRaw S) := by
  apply (retainedBlockChain trace certificate keep hclosed).toOmegaChain.limit_least
  intro n
  exact (retainedBoundary_le_sourceStage trace certificate keep hclosed n).trans
    (source.stage_le_limitRaw S n)

/-! ## Retained finite-or-strict-omega limit and replay -/

/-- A legal finite-or-strict-omega result whose raw assembly is the retained
block-chain union. -/
def retainedLimitState
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep) : S.State :=
  Classical.choose
    (retainedBlockChain trace certificate keep hclosed).exists_produces_limit

private theorem retainedLimitState_spec
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep) :
    S.Produces start (retainedLimitState trace certificate keep hclosed) ∧
      (retainedLimitState trace certificate keep hclosed).1 =
        (retainedBlockChain trace certificate keep hclosed).limitRaw :=
  Classical.choose_spec
    (retainedBlockChain trace certificate keep hclosed).exists_produces_limit

/-- The source start produces the retained limit through the system's
existing finite-or-omega production relation. -/
theorem produces_retainedLimitState
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep) :
    S.Produces start (retainedLimitState trace certificate keep hclosed) :=
  (retainedLimitState_spec trace certificate keep hclosed).1

/-- The retained legal state's raw assembly is exactly the retained
block-chain union. -/
theorem retainedLimitState_raw
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep) :
    (retainedLimitState trace certificate keep hclosed).1 =
      (retainedBlockChain trace certificate keep hclosed).limitRaw :=
  (retainedLimitState_spec trace certificate keep hclosed).2

/-- The retained legal state is a subconfiguration of the original source
omega limit. -/
theorem retainedLimitState_le_sourceLimit
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep) :
    Configuration.IsSubconfiguration
      (retainedLimitState trace certificate keep hclosed).1
      (source.limitState S).1 := by
  rw [retainedLimitState_raw]
  exact retainedLimitRaw_le_sourceLimitRaw trace certificate keep hclosed

/-- The retained result is either a finite prefix core or the exact limit of
one strict `Nat`-indexed omega run. -/
theorem retainedLimit_finite_or_strictOmega
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep) :
    (∃ n, retainedLimitState trace certificate keep hclosed =
        prefixCore trace certificate keep hclosed n ∧
      S.FiniteProduces start
        (retainedLimitState trace certificate keep hclosed)) ∨
    (∃ retained : S.OmegaSequence start,
      retained.limitState S =
        retainedLimitState trace certificate keep hclosed) := by
  rcases FiniteBlockChain.finite_or_strictOmega_limit
      (retainedBlockChain trace certificate keep hclosed) with hfinite | homega
  · rcases hfinite with ⟨n, hproduce, hraw⟩
    have heq : retainedLimitState trace certificate keep hclosed =
        prefixCore trace certificate keep hclosed n := by
      apply Subtype.ext
      exact (retainedLimitState_raw trace certificate keep hclosed).trans
        hraw.symm
    exact Or.inl ⟨n, heq, by
      simpa only [retainedBlockChain, heq] using hproduce⟩
  · rcases homega with ⟨retained, hraw⟩
    refine Or.inr ⟨retained, ?_⟩
    apply Subtype.ext
    exact hraw.trans
      (retainedLimitState_raw trace certificate keep hclosed).symm

/-- All source-limit tiles omitted by the retained core can be replayed from
that core, yielding the exact original omega limit state. -/
theorem retainedLimitState_replays_to_sourceLimit
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep) :
    S.Produces (retainedLimitState trace certificate keep hclosed)
      (source.limitState S) := by
  have hsource : S.Produces start (source.limitState S) :=
    (show S.OmegaProduces start (source.limitState S) from ⟨source, rfl⟩).toProduces S
  have hstart : Configuration.IsSubconfiguration start.1
      (retainedLimitState trace certificate keep hclosed).1 :=
    Produces.isSubconfiguration S
      (produces_retainedLimitState trace certificate keep hclosed)
  exact hsource.replayFromIntermediate S hstart
    (retainedLimitState_le_sourceLimit trace certificate keep hclosed)

/-- If the source omega limit is named by another realization state, the
retained core produces that realization as well. -/
theorem retainedLimitState_replays_to_realization
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    {realization : S.State}
    (hrealization : source.limitState S = realization) :
    S.Produces (retainedLimitState trace certificate keep hclosed)
      realization := by
  simpa only [hrealization] using
    retainedLimitState_replays_to_sourceLimit trace certificate keep hclosed

/-! ## Paper-facing omega causal sandwich -/

/-- A retained omega causal core packaged between the source start and one
named realization.  The classification field records that the core itself is
obtained either finitely or as the limit of a strict omega placement run. -/
structure OmegaCausalSandwich
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    (realization : S.State) where
  /-- The retained finite-or-strict-omega limit state. -/
  core : S.State
  /-- The source start produces the retained core. -/
  sourceToCore : S.Produces start core
  /-- The retained core is a subconfiguration of the named realization. -/
  coreBelowRealization :
    Configuration.IsSubconfiguration core.1 realization.1
  /-- Replaying omitted source events produces the named realization. -/
  coreToRealization : S.Produces core realization
  /-- The retained core is finite or is the exact limit of a strict omega
  placement run. -/
  finiteOrStrict :
    (∃ n, core = prefixCore trace certificate keep hclosed n ∧
      S.FiniteProduces start core) ∨
    (∃ retained : S.OmegaSequence start,
      retained.limitState S = core)

/-- Package the coherent retained limit as an omega causal sandwich for any
state identified with the source omega limit. -/
def omegaCausalSandwich
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    {realization : S.State}
    (hrealization : source.limitState S = realization) :
    OmegaCausalSandwich trace certificate keep hclosed realization where
  core := retainedLimitState trace certificate keep hclosed
  sourceToCore :=
    produces_retainedLimitState trace certificate keep hclosed
  coreBelowRealization := by
    rw [← hrealization]
    exact retainedLimitState_le_sourceLimit trace certificate keep hclosed
  coreToRealization :=
    retainedLimitState_replays_to_realization trace certificate keep hclosed
      hrealization
  finiteOrStrict :=
    retainedLimit_finite_or_strictOmega trace certificate keep hclosed

end

end OmegaCausalProjection
end System
end ATAM
end Tile
