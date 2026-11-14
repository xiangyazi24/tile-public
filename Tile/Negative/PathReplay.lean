/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.Replay
public import Tile.Geometry.WalkConstancy

@[expose] public section


/-!
# Finite route through the first critical tile

The Figure-7 continuation is extracted from the actual positive-bond graph.
For a first box-critical placement, the internal north--south connection is
loop-erased, its two external port bonds are restored, and the resulting
simple route is proved to contain the fresh tile.  Thus every other route
vertex was already present before the event; no continuation is inferred from
a drawing or from a post-event assembly suffix.
-/

namespace Tile
namespace Negative

open ATAM

/-- Two physical assemblies agree on both horizontal arm macro-rows.  The
replay route lives in rows `-1..1`; exposing this invariant prevents the later
target-shape classification from relying on a picture of untouched arms. -/
def ArmRowsUnchanged {Label : Type*} (scale : ℕ+)
    (before after : RawAssembly 2 (GluePort Label)) : Prop :=
  ∀ p, (Blocks.blockIndex scale p 1 = 3 ∨
      Blocks.blockIndex scale p 1 = -3) →
    after p = before p

/-- Normalizing by a horizontal, scale-aligned displacement preserves the
macroblock row exactly. -/
theorem blockRow_normalize_horizontal (scale : ℕ+) (delta : ℤ)
    (p : Geometry.Position 2) :
    Blocks.blockIndex scale
        (Movies.normalizePosition
          (Blocks.scaleVector scale (Witness.T18.point delta 0)) p) 1 =
      Blocks.blockIndex scale p 1 := by
  have hnegative :
      -Blocks.scaleVector scale (Witness.T18.point delta 0) =
        Blocks.scaleVector scale (Witness.T18.point (-delta) 0) := by
    ext i
    fin_cases i
    · change -(Blocks.scaleInt scale * delta) =
        Blocks.scaleInt scale * (-delta)
      ring
    · rfl
  unfold Movies.normalizePosition
  rw [hnegative, Blocks.blockIndex_translate_scale]
  change (Witness.T18.point (-delta) 0) 1 +
      Blocks.blockIndex scale p 1 = Blocks.blockIndex scale p 1
  rw [Witness.T18.point_one]
  omega

/-- The positive binding graph restricted to the two critical macroblocks. -/
def criticalBoxBindingGraph {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) :
    SimpleGraph (Geometry.Position 2) where
  Adj := Geometry.RestrictedEdge (Bonded law assembly)
    (InCriticalBox scale column)
  symm := ⟨by
    intro first second hedge
    exact ⟨hedge.2.1, hedge.1, hedge.2.2.symm⟩⟩
  loopless := ⟨by
    intro p hedge
    exact hedge.2.2.adjacent.ne rfl⟩

@[simp]
theorem criticalBoxBindingGraph_adj {PortState : Type*}
    (scale : ℕ+) (column : ℤ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) (first second : Geometry.Position 2) :
    (criticalBoxBindingGraph scale column law assembly).Adj first second ↔
      Geometry.RestrictedEdge (Bonded law assembly)
        (InCriticalBox scale column) first second :=
  Iff.rfl

private theorem criticalBoxWalk_support
    {PortState : Type*} {scale : ℕ+} {column : ℤ}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 2 PortState} {first last : Geometry.Position 2}
    (walk : (criticalBoxBindingGraph scale column law assembly).Walk first last)
    (hfirst : InCriticalBox scale column first) :
    ∀ p ∈ walk.support, InCriticalBox scale column p := by
  induction walk with
  | nil => simpa using hfirst
  | @cons first second last hedge rest ih =>
      intro p hp
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hedge.1
      · exact ih hedge.2.1 p hp

private theorem oldRestrictedPath_of_walk_away
    {PortState : Type*} {law : Model.InteractionLaw PortState}
    {before after : RawAssembly 2 PortState} {child : Geometry.Position 2}
    {tile : TileType 2 PortState} {region : Set (Geometry.Position 2)}
    {first last : Geometry.Position 2}
    (walk : (bindingGraph law after).Walk first last)
    (hafter : after = before.place child tile)
    (hregion : ∀ p ∈ walk.support, p ∈ region)
    (haway : child ∉ walk.support) :
    Relation.ReflTransGen
      (Geometry.RestrictedEdge (Bonded law before) region) first last := by
  subst after
  induction walk with
  | nil => exact Relation.ReflTransGen.refl
  | @cons first second last hbond rest ih =>
      have hfirstRegion : first ∈ region := hregion first (by simp)
      have hsecondRegion : second ∈ region := hregion second (by simp)
      have hfirstAway : first ≠ child := by
        intro heq
        apply haway
        simpa [heq]
      have hsecondAway : second ≠ child := by
        intro heq
        apply haway
        simp only [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem first
          (by simpa [heq] using rest.start_mem_support)
      have hrestRegion : ∀ p ∈ rest.support, p ∈ region := by
        intro p hp
        exact hregion p (by simp [hp])
      have hrestAway : child ∉ rest.support := by
        intro hp
        exact haway (by simp [hp])
      have hold : Bonded law before first second :=
        hbond.of_place_of_away hfirstAway hsecondAway
      exact (Relation.ReflTransGen.single
        ⟨hfirstRegion, hsecondRegion, hold⟩).trans
          (ih hrestRegion hrestAway)

private theorem neighbor_inCriticalCollar_of_port
    {scale : ℕ+} {column : ℤ} {sign : Geometry.AxisSign}
    {cell neighbor : Geometry.Position 2}
    (hcell : InCriticalBox scale column cell)
    (hblock : Blocks.blockIndex scale neighbor =
      Geometry.Position.translate (Witness.T18.point 0 sign.coefficient)
        (Blocks.blockIndex scale cell)) :
    InCriticalCollar scale column neighbor := by
  refine ⟨sign.coefficient, ?_, ?_, ?_⟩
  · cases sign <;> simp [Geometry.AxisSign.coefficient]
  · cases sign <;> simp [Geometry.AxisSign.coefficient]
  · rcases hcell with hwest | heast
    · left
      calc
        Blocks.blockIndex scale neighbor =
            Geometry.Position.translate
              (Witness.T18.point 0 sign.coefficient)
              (Blocks.blockIndex scale cell) := hblock
        _ = Witness.T18.point (column - 1) sign.coefficient := by
          rw [hwest, Witness.T18.translate_point]
          congr 1 <;> omega
    · right
      calc
        Blocks.blockIndex scale neighbor =
            Geometry.Position.translate
              (Witness.T18.point 0 sign.coefficient)
              (Blocks.blockIndex scale cell) := hblock
        _ = Witness.T18.point column sign.coefficient := by
          rw [heast, Witness.T18.translate_point]
          congr 1 <;> omega

private theorem portNeighbor_ne_box
    {scale : ℕ+} {column : ℤ} {sign : Geometry.AxisSign}
    {cell neighbor p : Geometry.Position 2}
    (hcell : InCriticalBox scale column cell)
    (hblock : Blocks.blockIndex scale neighbor =
      Geometry.Position.translate (Witness.T18.point 0 sign.coefficient)
        (Blocks.blockIndex scale cell))
    (hp : InCriticalBox scale column p) : neighbor ≠ p := by
  intro heq
  have hneighborY : Blocks.blockIndex scale neighbor 1 = sign.coefficient := by
    rw [hblock]
    rcases hcell with hwest | heast
    · rw [hwest, Witness.T18.translate_point]
      simp
    · rw [heast, Witness.T18.translate_point]
      simp
  have hpY : Blocks.blockIndex scale p 1 = 0 := by
    rcases hp with hwest | heast
    · simpa [hwest]
    · simpa [heast]
  rw [heq] at hneighborY
  cases sign <;>
    simp [Geometry.AxisSign.coefficient] at hneighborY hpY <;>
    omega

private theorem oppositePortNeighbors_ne
    {scale : ℕ+} {column : ℤ}
    {northCell northNeighbor southCell southNeighbor : Geometry.Position 2}
    (hnorthCell : InCriticalBox scale column northCell)
    (hnorthBlock : Blocks.blockIndex scale northNeighbor =
      Geometry.Position.translate (Witness.T18.point 0 1)
        (Blocks.blockIndex scale northCell))
    (hsouthCell : InCriticalBox scale column southCell)
    (hsouthBlock : Blocks.blockIndex scale southNeighbor =
      Geometry.Position.translate (Witness.T18.point 0 (-1))
        (Blocks.blockIndex scale southCell)) :
    northNeighbor ≠ southNeighbor := by
  intro heq
  have hnorthY : Blocks.blockIndex scale northNeighbor 1 = 1 := by
    rw [hnorthBlock]
    rcases hnorthCell with hwest | heast
    · rw [hwest, Witness.T18.translate_point]
      simp
    · rw [heast, Witness.T18.translate_point]
      simp
  have hsouthY : Blocks.blockIndex scale southNeighbor 1 = -1 := by
    rw [hsouthBlock]
    rcases hsouthCell with hwest | heast
    · rw [hwest, Witness.T18.translate_point]
      simp
    · rw [heast, Witness.T18.translate_point]
      simp
  rw [heq] at hnorthY
  omega

/-- A simple full-dimensional route from an external north port to an
external south port.  Its only vertex not known to predate the event is the
fresh critical tile, and that tile occurs exactly once. -/
structure CriticalPortRoute
    {Label : Type*} [DecidableEq Label]
    {S : System 2 Label} {scale : ℕ+} {column : ℤ}
    {before : S.State} {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData S scale column before placement enabled) where
  northCell : Geometry.Position 2
  northOutside : Geometry.Position 2
  southCell : Geometry.Position 2
  southOutside : Geometry.Position 2
  northCell_in_box : InCriticalBox scale column northCell
  southCell_in_box : InCriticalBox scale column southCell
  northBond : Bonded S.glue.interactionLaw data.after.1
    northCell northOutside
  southBond : Bonded S.glue.interactionLaw data.after.1
    southCell southOutside
  northOutside_block : Blocks.blockIndex scale northOutside =
    Geometry.Position.translate (Witness.T18.point 0 1)
      (Blocks.blockIndex scale northCell)
  southOutside_block : Blocks.blockIndex scale southOutside =
    Geometry.Position.translate (Witness.T18.point 0 (-1))
      (Blocks.blockIndex scale southCell)
  route : (bindingGraph S.glue.interactionLaw data.after.1).Walk
    northOutside southOutside
  route_isPath : route.IsPath
  support_kind : ∀ p ∈ route.support,
    p = northOutside ∨ InCriticalBox scale column p ∨ p = southOutside
  support_in_collar : ∀ p ∈ route.support,
    InCriticalCollar scale column p
  child_mem : placement.position ∈ route.support

namespace CriticalPortRoute

variable {Label : Type*} [DecidableEq Label]
  {S : System 2 Label} {scale : ℕ+} {column : ℤ}
  {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {data : CriticalStepData S scale column before placement enabled}

/-- The simple route segment directed from the critical tile toward the
north external port. -/
def northward (route : CriticalPortRoute data) :
    (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position route.northOutside :=
  (route.route.takeUntil placement.position route.child_mem).reverse

/-- The simple route segment directed from the critical tile toward the
south external port. -/
def southward (route : CriticalPortRoute data) :
    (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position route.southOutside :=
  route.route.dropUntil placement.position route.child_mem

theorem northward_isPath (route : CriticalPortRoute data) :
    route.northward.IsPath :=
  (route.route_isPath.takeUntil route.child_mem).reverse

theorem southward_isPath (route : CriticalPortRoute data) :
    route.southward.IsPath :=
  route.route_isPath.dropUntil route.child_mem

private theorem start_not_mem_support_tail_of_isPath
    {V : Type*} {G : SimpleGraph V} {first last : V}
    {walk : G.Walk first last} (hpath : walk.IsPath) :
    first ∉ walk.support.tail := by
  have hnodup := hpath.support_nodup
  rw [← walk.cons_tail_support] at hnodup
  exact (List.nodup_cons.mp hnodup).1

theorem child_not_mem_northward_tail (route : CriticalPortRoute data) :
    placement.position ∉ route.northward.support.tail :=
  start_not_mem_support_tail_of_isPath route.northward_isPath

theorem child_not_mem_southward_tail (route : CriticalPortRoute data) :
    placement.position ∉ route.southward.support.tail :=
  start_not_mem_support_tail_of_isPath route.southward_isPath

private theorem northOutside_not_mem_southward_tail
    (route : CriticalPortRoute data) :
    route.northOutside ∉ route.southward.support.tail := by
  intro hnorth
  let first := route.route.takeUntil placement.position route.child_mem
  let second := route.route.dropUntil placement.position route.child_mem
  have hsecondNonNil : ¬second.Nil := by
    intro hnil
    have : route.northOutside ∈ second.support.tail := by
      simpa [southward, second] using hnorth
    have hsupport : second.support = [placement.position] :=
      SimpleGraph.Walk.nil_iff_support_eq.mp hnil
    rw [hsupport] at this
    simpa using this
  have happendPath : (first.append second).IsPath := by
    rw [SimpleGraph.Walk.take_spec route.route route.child_mem]
    exact route.route_isPath
  have hdisjoint := happendPath.disjoint_support_of_append hsecondNonNil
  apply hdisjoint first.start_mem_support
  rw [second.support_tail_of_not_nil hsecondNonNil]
  simpa [southward, second] using hnorth

private theorem southOutside_not_mem_northward_tail
    (route : CriticalPortRoute data) :
    route.southOutside ∉ route.northward.support.tail := by
  intro hsouth
  by_cases hchild : placement.position = route.southOutside
  · apply route.child_not_mem_northward_tail
    simpa [hchild] using hsouth
  · have hnot : route.southOutside ∉
        (route.route.takeUntil placement.position route.child_mem).support :=
      SimpleGraph.Walk.endpoint_notMem_support_takeUntil route.route_isPath
        route.child_mem (Ne.symm hchild)
    apply hnot
    have hsupport : route.southOutside ∈ route.northward.support :=
      List.mem_of_mem_tail hsouth
    simpa [northward] using hsupport

/-- Every copied northward vertex is either the designated north external
port or lies inside the two-column box. -/
theorem northward_tail_kind (route : CriticalPortRoute data)
    {p : Geometry.Position 2} (hp : p ∈ route.northward.support.tail) :
    p = route.northOutside ∨ InCriticalBox scale column p := by
  have hpTake : p ∈
      (route.route.takeUntil placement.position route.child_mem).support := by
    have hpSupport : p ∈ route.northward.support := List.mem_of_mem_tail hp
    simpa [northward] using hpSupport
  have hpRoute : p ∈ route.route.support :=
    route.route.support_takeUntil_subset_support route.child_mem hpTake
  rcases route.support_kind p hpRoute with hnorth | hbox | hsouth
  · exact Or.inl hnorth
  · exact Or.inr hbox
  · exact (route.southOutside_not_mem_northward_tail (hsouth ▸ hp)).elim

/-- Every copied southward vertex lies inside the two-column box or is the
designated south external port. -/
theorem southward_tail_kind (route : CriticalPortRoute data)
    {p : Geometry.Position 2} (hp : p ∈ route.southward.support.tail) :
    InCriticalBox scale column p ∨ p = route.southOutside := by
  have hpDrop : p ∈
      (route.route.dropUntil placement.position route.child_mem).support := by
    exact List.mem_of_mem_tail hp
  have hpRoute : p ∈ route.route.support :=
    route.route.support_dropUntil_subset_support route.child_mem hpDrop
  rcases route.support_kind p hpRoute with hnorth | hbox | hsouth
  · exact (route.northOutside_not_mem_southward_tail (hnorth ▸ hp)).elim
  · exact Or.inl hbox
  · exact Or.inr hsouth

theorem northward_tail_inCriticalReplayRegion
    (route : CriticalPortRoute data) {p : Geometry.Position 2}
    (hp : p ∈ route.northward.support.tail) :
    InCriticalReplayRegion scale column p := by
  have hpSupport : p ∈ route.northward.support := List.mem_of_mem_tail hp
  have hpTake : p ∈
      (route.route.takeUntil placement.position route.child_mem).support := by
    simpa [northward] using hpSupport
  exact Or.inl (route.support_in_collar p
    (route.route.support_takeUntil_subset_support route.child_mem hpTake))

theorem southward_tail_inCriticalReplayRegion
    (route : CriticalPortRoute data) {p : Geometry.Position 2}
    (hp : p ∈ route.southward.support.tail) :
    InCriticalReplayRegion scale column p := by
  have hpDrop : p ∈ route.southward.support := List.mem_of_mem_tail hp
  exact Or.inl (route.support_in_collar p
    (route.route.support_dropUntil_subset_support route.child_mem hpDrop))

private theorem exists_positiveLabeledPath_of_bindingWalk
    {PortState : Type*} {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 2 PortState}
    {first last : Geometry.Position 2}
    (walk : (bindingGraph law assembly).Walk first last)
    {firstTile : TileType 2 PortState}
    (hfirst : assembly first = some firstTile) :
    ∃ tail : List (Geometry.Position 2 × TileType 2 PortState),
      tail.map Prod.fst = walk.support.tail ∧
        PositiveLabeledPath law (first, firstTile) tail ∧
          ∀ node ∈ tail, assembly node.1 = some node.2 := by
  induction walk generalizing firstTile with
  | nil =>
      exact ⟨[], rfl, .nil _, by simp⟩
  | @cons first second last hbond rest ih =>
      have hbonded : Bonded law assembly first second := hbond
      rcases hbonded with ⟨face, hcell, hneighbor, hpositive⟩
      rcases exists_neighbor_tile_of_positiveBond hpositive with
        ⟨secondTile, hsecondFace⟩
      have hsecond : assembly second = some secondTile := by
        rw [← hneighbor]
        exact hsecondFace
      rcases ih hsecond with ⟨tail, hpositions, hchain, hvalues⟩
      refine ⟨(second, secondTile) :: tail, ?_, ?_, ?_⟩
      · simp only [List.map_cons, hpositions]
        exact rest.cons_tail_support
      · exact .cons
          (PositiveRouteStep.of_bonded hfirst hsecond hbond) hchain
      · intro node hnode
        rcases List.mem_cons.mp hnode with rfl | hnode
        · exact hsecond
        · exact hvalues node hnode

/-- A labeled copy of one simple route segment.  Every listed tile is an old
prefix tile; the critical tile is the occupied parent and is not repeated in
the list. -/
structure LabeledContinuation
    (route : CriticalPortRoute data)
    {endpoint : Geometry.Position 2}
    (walk : (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position endpoint) where
  tail : List (Geometry.Position 2 × TileType 2 (GluePort Label))
  positions : tail.map Prod.fst = walk.support.tail
  chain : PositiveLabeledPath S.glue.interactionLaw
    (placement.position, placement.tile) tail
  values_after : ∀ node ∈ tail, data.after.1 node.1 = some node.2
  positions_nodup : (tail.map Prod.fst).Nodup
  old_values : ∀ node ∈ tail, before.1 node.1 = some node.2
  inventory : ∀ node ∈ tail, node.2 ∈ S.tileSet

/-- Label a simple child-to-port segment with the tile values already present
after the critical step, and roll every non-child entry back to the prefix. -/
theorem exists_labeledContinuation
    (route : CriticalPortRoute data)
    {endpoint : Geometry.Position 2}
    (walk : (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position endpoint)
    (hpath : walk.IsPath)
    (hchildAway : placement.position ∉ walk.support.tail) :
    Nonempty (LabeledContinuation route walk) := by
  have hchild : data.after.1 placement.position = some placement.tile := by
    simp [CriticalStepData.after]
  rcases exists_positiveLabeledPath_of_bindingWalk walk hchild with
    ⟨tail, hpositions, hchain, hvalues⟩
  have hnodup : (tail.map Prod.fst).Nodup := by
    rw [hpositions]
    exact hpath.support_nodup.tail
  have hold : ∀ node ∈ tail, before.1 node.1 = some node.2 := by
    intro node hnode
    have hposition : node.1 ∈ walk.support.tail := by
      rw [← hpositions]
      exact List.mem_map.mpr ⟨node, hnode, rfl⟩
    have hne : node.1 ≠ placement.position := by
      intro heq
      rw [heq] at hposition
      exact hchildAway hposition
    have hvalue := hvalues node hnode
    have hafter : data.after.1 =
        before.1.place placement.position placement.tile := by
      simp [CriticalStepData.after]
    rw [hafter, Configuration.place_of_ne before.1 placement.tile hne] at hvalue
    exact hvalue
  have hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet := by
    intro node hnode
    exact before.2.1 node.1 node.2 (hold node hnode)
  exact ⟨{
    tail := tail
    positions := hpositions
    chain := hchain
    values_after := hvalues
    positions_nodup := hnodup
    old_values := hold
    inventory := hinventory
  }⟩

theorem exists_northContinuation (route : CriticalPortRoute data) :
    Nonempty (LabeledContinuation route route.northward) :=
  route.exists_labeledContinuation route.northward route.northward_isPath
    route.child_not_mem_northward_tail

theorem exists_southContinuation (route : CriticalPortRoute data) :
    Nonempty (LabeledContinuation route route.southward) :=
  route.exists_labeledContinuation route.southward route.southward_isPath
    route.child_not_mem_southward_tail

theorem LabeledContinuation.parent_or_endpoint
    {route : CriticalPortRoute data} {endpoint : Geometry.Position 2}
    {walk : (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position endpoint}
    (continuation : LabeledContinuation route walk) :
    placement.position = endpoint ∨
      ∃ tile, (endpoint, tile) ∈ continuation.tail := by
  by_cases heq : placement.position = endpoint
  · exact Or.inl heq
  · have hend : endpoint ∈ walk.support.tail :=
      walk.end_mem_tail_support_of_ne heq
    have hendMap : endpoint ∈ continuation.tail.map Prod.fst := by
      rw [continuation.positions]
      exact hend
    rcases List.mem_map.mp hendMap with ⟨node, hnode, hposition⟩
    rcases node with ⟨position, tile⟩
    simp only at hposition
    subst position
    exact Or.inr ⟨tile, hnode⟩

section Figure4Route

variable {repeats : ℕ} {cut delta : ℤ} {shape : Witness.T18.Shape}
  {data : CriticalStepData S scale ((repeats : ℤ) + 1)
    before placement enabled}

private theorem northOutside_blockY
    (route : CriticalPortRoute data) :
    Blocks.blockIndex scale route.northOutside 1 = 1 := by
  rw [route.northOutside_block]
  rcases route.northCell_in_box with hwest | heast
  · rw [hwest, Witness.T18.translate_point]
    simp
  · rw [heast, Witness.T18.translate_point]
    simp

private theorem southOutside_blockY
    (route : CriticalPortRoute data) :
    Blocks.blockIndex scale route.southOutside 1 = -1 := by
  rw [route.southOutside_block]
  rcases route.southCell_in_box with hwest | heast
  · rw [hwest, Witness.T18.translate_point]
    simp
  · rw [heast, Witness.T18.translate_point]
    simp

private theorem southOutside_blockX_lower
    (route : CriticalPortRoute data) :
    (repeats : ℤ) ≤ Blocks.blockIndex scale route.southOutside 0 := by
  rw [route.southOutside_block]
  rcases route.southCell_in_box with hwest | heast
  · rw [hwest, Witness.T18.translate_point]
    simp
  · rw [heast, Witness.T18.translate_point]
    simp

/-- The designated south endpoint lies on the true shore of the original
window. -/
theorem southOutside_firstDescriptor_eq_true
    (route : CriticalPortRoute data)
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw before.1 shape) :
    context.firstDescriptor.toWindow route.southOutside = true := by
  have hyBlock := route.southOutside_blockY
  have hyBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale
    route.southOutside 1 (-1) hyBlock
  have hyNegative : route.southOutside 1 < 0 := by
    simpa using hyBounds.2
  have hxBlock := route.southOutside_blockX_lower
  have hxBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale
    route.southOutside 0
      (Blocks.blockIndex scale route.southOutside 0) rfl
  have hcutBlock : cut ≤
      Blocks.blockIndex scale route.southOutside 0 := by
    have := context.cut_east
    have := context.gap
    omega
  have hxPhysical : Blocks.scaleInt scale * cut ≤ route.southOutside 0 :=
    (Int.mul_le_mul_of_nonneg_left hcutBlock
      (Blocks.scaleInt_pos scale).le).trans hxBounds.1
  rw [context.firstDescriptor_offRow (by omega)]
  simp [southeastBase, hyNegative, hxPhysical]

/-- The designated north endpoint lies on the false shore of the translated
window. -/
theorem northOutside_secondDescriptor_eq_false
    (route : CriticalPortRoute data)
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw before.1 shape) :
    context.secondDescriptor.toWindow route.northOutside = false := by
  have hyBlock := route.northOutside_blockY
  have hyBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale
    route.northOutside 1 1 hyBlock
  have hyNonnegative : 0 ≤ route.northOutside 1 := by
    have hscale := Blocks.scaleInt_pos scale
    omega
  rw [context.secondDescriptor_offRow (by omega)]
  simp [southeastBase, not_lt.mpr hyNonnegative]

/-- Every old prefix tile on the southward segment lies on the discarded true
shore of the first window. -/
theorem southward_tail_firstDescriptor_eq_true
    (route : CriticalPortRoute data)
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    {p : Geometry.Position 2} (hp : p ∈ route.southward.support.tail) :
    context.firstDescriptor.toWindow p = true := by
  have hafter : data.after.1 =
      before.1.place placement.position placement.tile := by
    simp [CriticalStepData.after]
  have heq := Geometry.value_eq_end_on_walk_tail
    context.firstDescriptor.toWindow route.southward
    (by
      intro x y hx hy hbond
      have hxAway : x ≠ placement.position := by
        intro heq
        apply route.child_not_mem_southward_tail
        simpa [heq] using hx
      have hyAway : y ≠ placement.position := by
        intro heq
        apply route.child_not_mem_southward_tail
        simpa [heq] using hy
      have hold : Bonded S.glue.interactionLaw before.1 x y := by
        have hbond' : Bonded S.glue.interactionLaw data.after.1 x y := hbond
        rw [hafter] at hbond'
        exact hbond'.of_place_of_away hxAway hyAway
      rcases route.southward_tail_kind hx with hxBox | rfl
      · exact context.firstDescriptor_bond_constant_from_critical hxBox hold
      · rcases route.southward_tail_kind hy with hyBox | rfl
        · exact (context.firstDescriptor_bond_constant_from_critical
            hyBox hold.symm).symm
        · rfl)
    p hp
  exact heq.trans (route.southOutside_firstDescriptor_eq_true context)

/-- Every old prefix tile on the northward segment lies on the discarded
false shore of the translated window. -/
theorem northward_tail_secondDescriptor_eq_false
    (route : CriticalPortRoute data)
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    {p : Geometry.Position 2} (hp : p ∈ route.northward.support.tail) :
    context.secondDescriptor.toWindow p = false := by
  have hafter : data.after.1 =
      before.1.place placement.position placement.tile := by
    simp [CriticalStepData.after]
  have heq := Geometry.value_eq_end_on_walk_tail
    context.secondDescriptor.toWindow route.northward
    (by
      intro x y hx hy hbond
      have hxAway : x ≠ placement.position := by
        intro heq
        apply route.child_not_mem_northward_tail
        simpa [heq] using hx
      have hyAway : y ≠ placement.position := by
        intro heq
        apply route.child_not_mem_northward_tail
        simpa [heq] using hy
      have hold : Bonded S.glue.interactionLaw before.1 x y := by
        have hbond' : Bonded S.glue.interactionLaw data.after.1 x y := hbond
        rw [hafter] at hbond'
        exact hbond'.of_place_of_away hxAway hyAway
      rcases route.northward_tail_kind hx with rfl | hxBox
      · rcases route.northward_tail_kind hy with rfl | hyBox
        · rfl
        · exact (context.secondDescriptor_bond_constant_from_critical
            hyBox hold.symm).symm
      · exact context.secondDescriptor_bond_constant_from_critical hxBox hold)
    p hp
  exact heq.trans (route.northOutside_secondDescriptor_eq_false context)

/-- The south route endpoint is exactly one of the two physical columns in
the long upper arm's forbidden lower exit family. -/
theorem southOutside_mem_lowerExitFamily
    (route : CriticalPortRoute data) :
    Witness.T18.lowerExitFamily repeats
      (Blocks.blockIndex scale route.southOutside) := by
  rcases route.southCell_in_box with hwest | heast
  · left
    calc
      Blocks.blockIndex scale route.southOutside =
          Geometry.Position.translate (Witness.T18.point 0 (-1))
            (Blocks.blockIndex scale route.southCell) :=
        route.southOutside_block
      _ = Witness.T18.point (repeats : ℤ) (-1) := by
        rw [hwest, Witness.T18.translate_point]
        congr 1 <;> omega
  · right
    unfold Witness.T18.missingLower
    calc
      Blocks.blockIndex scale route.southOutside =
          Geometry.Position.translate (Witness.T18.point 0 (-1))
            (Blocks.blockIndex scale route.southCell) :=
        route.southOutside_block
      _ = Witness.T18.point ((repeats : ℤ) + 1) (-1) := by
        rw [heast, Witness.T18.translate_point]
        congr 1 <;> omega

/-- After normalization, the north route endpoint is exactly one of the two
physical columns in the shortened lower arm's forbidden upper exit family. -/
theorem normalizedNorthOutside_mem_upperExitFamily
    (route : CriticalPortRoute data) {short : ℕ}
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    Witness.T18.upperExitFamily short
      (Blocks.blockIndex scale (Movies.normalizePosition
        (Blocks.scaleVector scale (Witness.T18.point delta 0))
        route.northOutside)) := by
  unfold Movies.normalizePosition
  rw [Blocks.blockIndex_translate_neg_scale]
  rcases route.northCell_in_box with hwest | heast
  · left
    calc
      Geometry.Position.translate (-(Witness.T18.point delta 0))
          (Blocks.blockIndex scale route.northOutside) =
          Geometry.Position.translate (-(Witness.T18.point delta 0))
            (Geometry.Position.translate (Witness.T18.point 0 1)
              (Blocks.blockIndex scale route.northCell)) := by
        rw [route.northOutside_block]
      _ = Witness.T18.point (short : ℤ) 1 := by
        have hneg : -(Witness.T18.point delta 0) =
            Witness.T18.point (-delta) 0 := by
          ext i
          fin_cases i <;> simp
        rw [hneg, hwest, Witness.T18.translate_point,
          Witness.T18.translate_point]
        congr 1 <;> omega
  · right
    unfold Witness.T18.missingUpper
    calc
      Geometry.Position.translate (-(Witness.T18.point delta 0))
          (Blocks.blockIndex scale route.northOutside) =
          Geometry.Position.translate (-(Witness.T18.point delta 0))
            (Geometry.Position.translate (Witness.T18.point 0 1)
              (Blocks.blockIndex scale route.northCell)) := by
        rw [route.northOutside_block]
      _ = Witness.T18.point ((short : ℤ) + 1) 1 := by
        have hneg : -(Witness.T18.point delta 0) =
            Witness.T18.point (-delta) 0 := by
          ext i
          fin_cases i <;> simp
        rw [hneg, heast, Witness.T18.translate_point,
          Witness.T18.translate_point]
        congr 1 <;> omega

/-- Endpoint reached by copying old prefix tiles after the critical tile. -/
def replayExitPosition
    (route : CriticalPortRoute data)
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (anchor : CriticalReplayAnchor data context.firstDescriptor.toWindow
      (Blocks.scaleVector scale (Witness.T18.point delta 0))) :
    Geometry.Position 2 :=
  match anchor with
  | .left _ _ => route.southOutside
  | .right _ _ => Movies.normalizePosition
      (Blocks.scaleVector scale (Witness.T18.point delta 0))
      route.northOutside

/-- Replay the critical tile and then only the old prefix tiles on the
discarded shore.  The first forbidden coordinate reached is an actual
occupied simulator macroblock in one of the two genuine Figure-7 exit
families.  Empty continuation lists are the direct-landing endpoint cases. -/
theorem replay_to_forbiddenPort
    (route : CriticalPortRoute data)
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (anchor : CriticalReplayAnchor data context.firstDescriptor.toWindow
      (Blocks.scaleVector scale (Witness.T18.point delta 0)))
    (htemperature : S.TemperatureOne)
    (hybrid : S.State)
    (hhybrid : hybrid.1 = Movies.hybridRaw
      context.firstDescriptor.toWindow
      (Blocks.scaleVector scale (Witness.T18.point delta 0))
      before.1 before.1)
    {short : ℕ} (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    ∃ finish : S.State,
      S.FiniteProduces hybrid finish ∧
        ArmRowsUnchanged scale hybrid.1 finish.1 ∧
          Blocks.OccupiedBlock scale finish.1
            (Blocks.blockIndex scale (replayExitPosition route context anchor)) ∧
            (Witness.T18.upperExitFamily short
                (Blocks.blockIndex scale
                  (replayExitPosition route context anchor)) ∨
              Witness.T18.lowerExitFamily repeats
                (Blocks.blockIndex scale
                  (replayExitPosition route context anchor))) := by
  let shift := Blocks.scaleVector scale (Witness.T18.point delta 0)
  cases anchor with
  | left hparentSide hchildVacant =>
      let anchor : CriticalReplayAnchor data context.firstDescriptor.toWindow
          shift := .left hparentSide hchildVacant
      rcases anchor.replay htemperature hybrid hhybrid with
        ⟨next, hcritical, hchildNext, hnextRaw⟩
      rcases route.exists_southContinuation with ⟨continuation⟩
      have htailPosition : ∀ node ∈ continuation.tail,
          node.1 ∈ route.southward.support.tail := by
        intro node hnode
        rw [← continuation.positions]
        exact List.mem_map.mpr ⟨node, hnode, rfl⟩
      have hvacant : ∀ node ∈ continuation.tail,
          Configuration.Vacant next.1 node.1 := by
        intro node hnode
        have hpTail := htailPosition node hnode
        have hpRegion := route.southward_tail_inCriticalReplayRegion hpTail
        have hpSide := route.southward_tail_firstDescriptor_eq_true
          context hpTail
        have hpForward := context.forwardReplayRegion_vacant hpRegion
        have hpHybrid : Configuration.Vacant hybrid.1 node.1 := by
          rw [hhybrid]
          change Movies.hybridRaw context.firstDescriptor.toWindow shift
            before.1 before.1 node.1 = none
          rw [Movies.hybridRaw_of_true _ _ _ _ hpSide]
          have htranslate := Configuration.translate_apply (-shift) before.1
            (Geometry.Position.translate shift node.1)
          simpa [shift] using htranslate.trans hpForward
        have hpNe : node.1 ≠ placement.position := by
          intro heq
          apply route.child_not_mem_southward_tail
          simpa [heq] using hpTail
        rw [hnextRaw]
        simpa [CriticalReplayAnchor.childPosition, anchor] using
          (show Configuration.Vacant
              (hybrid.1.place placement.position placement.tile) node.1 by
            change hybrid.1.place placement.position placement.tile node.1 = none
            rw [Configuration.place_of_ne hybrid.1 placement.tile hpNe]
            exact hpHybrid)
      rcases S.replayPositivePath htemperature next
          (placement.position, placement.tile) continuation.tail hchildNext
          continuation.chain continuation.positions_nodup
          continuation.inventory hvacant with
        ⟨finish, htailReplay, htailPlaced, htailUnchanged⟩
      have hnextFinish := htailReplay.isSubconfiguration S
      have hendValue : ∃ tile,
          finish.1 route.southOutside = some tile := by
        rcases continuation.parent_or_endpoint with hdirect | ⟨tile, htile⟩
        · exact ⟨placement.tile, hnextFinish _ _ (by
            rw [← hdirect]
            exact hchildNext)⟩
        · exact ⟨tile, htailPlaced _ htile⟩
      rcases hendValue with ⟨endpointTile, hendValue⟩
      have hoccupied : Blocks.OccupiedBlock scale finish.1
          (Blocks.blockIndex scale route.southOutside) :=
        (Blocks.occupiedBlock_iff_exists_physical finish.1
          (Blocks.blockIndex scale route.southOutside)).mpr
          ⟨route.southOutside,
            (Blocks.mem_cells_iff scale _ _).mpr rfl,
            by simp [Configuration.support, hendValue]⟩
      have hrows : ArmRowsUnchanged scale hybrid.1 finish.1 := by
        intro p hpRow
        have hpNotTail : p ∉ continuation.tail.map Prod.fst := by
          intro hpTail
          rcases List.mem_map.mp hpTail with ⟨node, hnode, hposition⟩
          have hrouteTail := htailPosition node hnode
          have hregion := route.southward_tail_inCriticalReplayRegion hrouteTail
          have hrowNe := hregion.blockRow_ne_three
          have hpBlock := congrArg (fun q => Blocks.blockIndex scale q 1)
            hposition
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.trans hpThree)
          · exact hrowNe.2 (hpBlock.trans hpNegThree)
        have hpNotChild : p ≠ anchor.childPosition := by
          intro hpChild
          have hregion := data.child_inCriticalReplayRegion
          have hrowNe := hregion.blockRow_ne_three
          have hpBlock := congrArg (fun q => Blocks.blockIndex scale q 1)
            hpChild
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.symm.trans hpThree)
          · exact hrowNe.2 (hpBlock.symm.trans hpNegThree)
        calc
          finish.1 p = next.1 p := htailUnchanged p hpNotTail
          _ = (hybrid.1.place anchor.childPosition placement.tile) p := by
            rw [hnextRaw]
          _ = hybrid.1 p :=
            Configuration.place_of_ne hybrid.1 placement.tile hpNotChild
      refine ⟨finish, hcritical.trans htailReplay, hrows, ?_, ?_⟩
      · simpa [replayExitPosition, anchor] using hoccupied
      · exact Or.inr (by
          simpa [replayExitPosition, anchor] using
            route.southOutside_mem_lowerExitFamily)
  | right hparentSide hchildVacant =>
      let anchor : CriticalReplayAnchor data context.firstDescriptor.toWindow
          shift := .right hparentSide hchildVacant
      rcases anchor.replay htemperature hybrid hhybrid with
        ⟨next, hcritical, hchildNext, hnextRaw⟩
      rcases route.exists_northContinuation with ⟨continuation⟩
      let normalizedTail := continuation.tail.map fun node =>
        (Movies.normalizePosition shift node.1, node.2)
      have hnormalizedChain : PositiveLabeledPath S.glue.interactionLaw
          (Movies.normalizePosition shift placement.position, placement.tile)
          normalizedTail := by
        simpa [normalizedTail, Movies.normalizePosition] using
          continuation.chain.translate (-shift)
      have hnormalizedNodup : (normalizedTail.map Prod.fst).Nodup := by
        have hpositions : normalizedTail.map Prod.fst =
            (continuation.tail.map Prod.fst).map
              (Geometry.Position.translate (-shift)) := by
          simp [normalizedTail, Movies.normalizePosition, Function.comp_def]
        rw [hpositions, List.nodup_map_iff
          (Geometry.Position.translate_injective (-shift))]
        exact continuation.positions_nodup
      have hnormalizedInventory : ∀ node ∈ normalizedTail,
          node.2 ∈ S.tileSet := by
        intro node hnode
        rcases List.mem_map.mp hnode with ⟨source, hsource, rfl⟩
        exact continuation.inventory source hsource
      have hnormalizedVacant : ∀ node ∈ normalizedTail,
          Configuration.Vacant next.1 node.1 := by
        intro node hnode
        rcases List.mem_map.mp hnode with ⟨source, hsource, rfl⟩
        have hpTail : source.1 ∈ route.northward.support.tail := by
          rw [← continuation.positions]
          exact List.mem_map.mpr ⟨source, hsource, rfl⟩
        have hpRegion := route.northward_tail_inCriticalReplayRegion hpTail
        have hpSecondSide := route.northward_tail_secondDescriptor_eq_false
          context hpTail
        have hpSide : context.firstDescriptor.toWindow
            (Movies.normalizePosition shift source.1) = false := by
          have htranslate :=
            Geometry.Window.FiniteOverride.toWindow_translate_apply shift
              (Movies.normalizePosition shift source.1)
              context.firstDescriptor
          have hdescriptor : context.secondDescriptor.toWindow source.1 =
              context.firstDescriptor.toWindow
                (Movies.normalizePosition shift source.1) := by
            simpa [Figure4PrefixGeometry.secondDescriptor, shift] using
              htranslate
          calc
            context.firstDescriptor.toWindow
                (Movies.normalizePosition shift source.1) =
                context.secondDescriptor.toWindow source.1 := hdescriptor.symm
            _ = false := hpSecondSide
        have hpBackward := context.backwardReplayRegion_vacant hpRegion
        have hpHybrid : Configuration.Vacant hybrid.1
            (Movies.normalizePosition shift source.1) := by
          rw [hhybrid]
          change Movies.hybridRaw context.firstDescriptor.toWindow shift
            before.1 before.1 (Movies.normalizePosition shift source.1) = none
          rw [Movies.hybridRaw_of_false _ _ _ _ hpSide]
          exact hpBackward
        have hpNe : source.1 ≠ placement.position := by
          intro heq
          apply route.child_not_mem_northward_tail
          simpa [heq] using hpTail
        have hpNormalizedNe :
            Movies.normalizePosition shift source.1 ≠
              Movies.normalizePosition shift placement.position := by
          intro heq
          apply hpNe
          exact Geometry.Position.translate_injective (-shift) (by
            simpa [Movies.normalizePosition] using heq)
        rw [hnextRaw]
        simpa [CriticalReplayAnchor.childPosition, anchor] using
          (show Configuration.Vacant
              (hybrid.1.place
                (Movies.normalizePosition shift placement.position)
                placement.tile)
              (Movies.normalizePosition shift source.1) by
            change hybrid.1.place
              (Movies.normalizePosition shift placement.position)
              placement.tile
              (Movies.normalizePosition shift source.1) = none
            rw [Configuration.place_of_ne hybrid.1 placement.tile hpNormalizedNe]
            exact hpHybrid)
      rcases S.replayPositivePath htemperature next
          (Movies.normalizePosition shift placement.position, placement.tile)
          normalizedTail hchildNext hnormalizedChain hnormalizedNodup
          hnormalizedInventory hnormalizedVacant with
        ⟨finish, htailReplay, htailPlaced, htailUnchanged⟩
      have hnextFinish := htailReplay.isSubconfiguration S
      have hendValue : ∃ tile,
          finish.1 (Movies.normalizePosition shift route.northOutside) =
            some tile := by
        rcases continuation.parent_or_endpoint with hdirect | ⟨tile, htile⟩
        · exact ⟨placement.tile, hnextFinish _ _ (by
            rw [← hdirect]
            exact hchildNext)⟩
        · exact ⟨tile, htailPlaced _
            (List.mem_map.mpr ⟨(route.northOutside, tile), htile, rfl⟩)⟩
      rcases hendValue with ⟨endpointTile, hendValue⟩
      have hoccupied : Blocks.OccupiedBlock scale finish.1
          (Blocks.blockIndex scale
            (Movies.normalizePosition shift route.northOutside)) :=
        (Blocks.occupiedBlock_iff_exists_physical finish.1
          (Blocks.blockIndex scale
            (Movies.normalizePosition shift route.northOutside))).mpr
          ⟨Movies.normalizePosition shift route.northOutside,
            (Blocks.mem_cells_iff scale _ _).mpr rfl,
            by simp [Configuration.support, hendValue]⟩
      have hrows : ArmRowsUnchanged scale hybrid.1 finish.1 := by
        intro p hpRow
        have hpNotTail : p ∉ normalizedTail.map Prod.fst := by
          intro hpTail
          rcases List.mem_map.mp hpTail with ⟨normalized, hnormalized,
            hposition⟩
          rcases List.mem_map.mp hnormalized with ⟨source, hsource,
            hnormalizedEq⟩
          have hsourceTail : source.1 ∈ route.northward.support.tail := by
            rw [← continuation.positions]
            exact List.mem_map.mpr ⟨source, hsource, rfl⟩
          have hregion := route.northward_tail_inCriticalReplayRegion hsourceTail
          have hrowNe := hregion.blockRow_ne_three
          have hrowNormalized := blockRow_normalize_horizontal scale delta source.1
          have hnormalizedPosition :
              Movies.normalizePosition shift source.1 = p := by
            calc
              Movies.normalizePosition shift source.1 = normalized.1 :=
                congrArg Prod.fst hnormalizedEq
              _ = p := hposition
          have hpBlock : Blocks.blockIndex scale p 1 =
              Blocks.blockIndex scale source.1 1 := by
            calc
              Blocks.blockIndex scale p 1 =
                  Blocks.blockIndex scale
                    (Movies.normalizePosition shift source.1) 1 := by
                rw [hnormalizedPosition]
              _ = Blocks.blockIndex scale source.1 1 := hrowNormalized
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.symm.trans hpThree)
          · exact hrowNe.2 (hpBlock.symm.trans hpNegThree)
        have hpNotChild : p ≠ anchor.childPosition := by
          intro hpChild
          have hregion := data.child_inCriticalReplayRegion
          have hrowNe := hregion.blockRow_ne_three
          have hrowNormalized :=
            blockRow_normalize_horizontal scale delta placement.position
          have hpBlock : Blocks.blockIndex scale p 1 =
              Blocks.blockIndex scale placement.position 1 := by
            rw [hpChild]
            simpa [CriticalReplayAnchor.childPosition, anchor, shift] using
              hrowNormalized
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.symm.trans hpThree)
          · exact hrowNe.2 (hpBlock.symm.trans hpNegThree)
        calc
          finish.1 p = next.1 p := htailUnchanged p hpNotTail
          _ = (hybrid.1.place anchor.childPosition placement.tile) p := by
            rw [hnextRaw]
          _ = hybrid.1 p :=
            Configuration.place_of_ne hybrid.1 placement.tile hpNotChild
      refine ⟨finish, hcritical.trans htailReplay, hrows, ?_, ?_⟩
      · simpa [replayExitPosition, anchor, shift] using hoccupied
      · exact Or.inl (by
          simpa [replayExitPosition, anchor, shift] using
            route.normalizedNorthOutside_mem_upperExitFamily hshort)

end Figure4Route

set_option backward.isDefEq.respectTransparency false in
/-- A first box-critical event supplies a loop-erased route through the unique
fresh cell.  The result is propositionally packaged because the critical
predicate itself is a proposition. -/
theorem exists_ofBoxCritical
    (hbox : BoxPortCritical scale column S.glue.interactionLaw data.after.1) :
    Nonempty (CriticalPortRoute data) := by
  classical
  rcases hbox with ⟨northCell, southCell,
    ⟨hnorthBox, northOutside, hnorthBond, hnorthBlock⟩,
    ⟨hsouthBox, southOutside, hsouthBond, hsouthBlock⟩,
    hinterior⟩
  let boxGraph := criticalBoxBindingGraph scale column
    S.glue.interactionLaw data.after.1
  have hreachable : boxGraph.Reachable northCell southCell :=
    (boxGraph.reachable_iff_reflTransGen northCell southCell).mpr hinterior
  rcases hreachable.exists_isPath with ⟨boxWalk, hboxPath⟩
  have hboxSupport : ∀ p ∈ boxWalk.support,
      InCriticalBox scale column p :=
    criticalBoxWalk_support boxWalk hnorthBox
  have hboxLe : boxGraph ≤ bindingGraph S.glue.interactionLaw data.after.1 := by
    intro first second hedge
    exact hedge.2.2
  let inside := boxWalk.mapLe hboxLe
  have hinsidePath : inside.IsPath :=
    (SimpleGraph.Walk.isPath_mapLe hboxLe).mpr hboxPath
  have hinsideSupport : ∀ p ∈ inside.support,
      InCriticalBox scale column p := by
    intro p hp
    apply hboxSupport p
    change p ∈ (boxWalk.mapLe hboxLe).support at hp
    rw [SimpleGraph.Walk.support_mapLe_eq_support] at hp
    exact hp
  have hsouthOutsideNot : southOutside ∉ inside.support := by
    intro hp
    exact portNeighbor_ne_box hsouthBox hsouthBlock
      (hinsideSupport southOutside hp) rfl
  let throughSouth := inside.concat hsouthBond
  have hthroughSouthPath : throughSouth.IsPath :=
    hinsidePath.concat hsouthOutsideNot hsouthBond
  have hnorthOutsideNot : northOutside ∉ throughSouth.support := by
    intro hp
    have hp' : northOutside ∈ inside.support ∨ northOutside = southOutside := by
      simpa [throughSouth] using hp
    rcases hp' with hpInside | heq
    · exact portNeighbor_ne_box hnorthBox hnorthBlock
        (hinsideSupport northOutside hpInside) rfl
    · exact oppositePortNeighbors_ne hnorthBox hnorthBlock hsouthBox
        hsouthBlock heq
  let full := throughSouth.cons hnorthBond.symm
  have hfullPath : full.IsPath :=
    hthroughSouthPath.cons hnorthOutsideNot
  have hnorthCollar : InCriticalCollar scale column northOutside :=
    neighbor_inCriticalCollar_of_port hnorthBox hnorthBlock
  have hsouthCollar : InCriticalCollar scale column southOutside :=
    neighbor_inCriticalCollar_of_port hsouthBox hsouthBlock
  have hfullSupport : ∀ p ∈ full.support,
      InCriticalCollar scale column p := by
    intro p hp
    have hp' : p = northOutside ∨ p ∈ inside.support ∨ p = southOutside := by
      simpa [full, throughSouth] using hp
    rcases hp' with rfl | hpInside | rfl
    · exact hnorthCollar
    · exact inCriticalBox_implies_inCriticalCollar
        (hinsideSupport p hpInside)
    · exact hsouthCollar
  have hchildMem : placement.position ∈ full.support := by
    by_contra hawayFull
    have hawayInside : placement.position ∉ inside.support := by
      intro hp
      apply hawayFull
      simp [full, throughSouth, hp]
    have hnorthCellAway : northCell ≠ placement.position := by
      intro heq
      apply hawayFull
      have hmem : northCell ∈ full.support := by
        simp [full, throughSouth, inside.start_mem_support]
      simpa [heq] using hmem
    have hnorthOutsideAway : northOutside ≠ placement.position := by
      intro heq
      apply hawayFull
      simp [full, heq]
    have hsouthCellAway : southCell ≠ placement.position := by
      intro heq
      apply hawayFull
      have hmem : southCell ∈ full.support := by
        simp [full, throughSouth, inside.end_mem_support]
      simpa [heq] using hmem
    have hsouthOutsideAway : southOutside ≠ placement.position := by
      intro heq
      apply hawayFull
      simp [full, throughSouth, heq]
    have hafter : data.after.1 =
        before.1.place placement.position placement.tile := by
      simp [CriticalStepData.after]
    have holdInside : Relation.ReflTransGen
        (Geometry.RestrictedEdge
          (Bonded S.glue.interactionLaw before.1)
          (InCriticalBox scale column)) northCell southCell := by
      exact oldRestrictedPath_of_walk_away inside hafter hinsideSupport
        hawayInside
    have hnorthOld : Bonded S.glue.interactionLaw before.1
        northCell northOutside := by
      have hbond : Bonded S.glue.interactionLaw
          (before.1.place placement.position placement.tile)
          northCell northOutside := by
        simpa only [hafter] using hnorthBond
      exact hbond.of_place_of_away hnorthCellAway hnorthOutsideAway
    have hsouthOld : Bonded S.glue.interactionLaw before.1
        southCell southOutside := by
      have hbond : Bonded S.glue.interactionLaw
          (before.1.place placement.position placement.tile)
          southCell southOutside := by
        simpa only [hafter] using hsouthBond
      exact hbond.of_place_of_away hsouthCellAway hsouthOutsideAway
    exact data.not_before (Or.inl ⟨northCell, southCell,
      ⟨hnorthBox, northOutside, hnorthOld, hnorthBlock⟩,
      ⟨hsouthBox, southOutside, hsouthOld, hsouthBlock⟩,
      holdInside⟩)
  exact ⟨{
    northCell := northCell
    northOutside := northOutside
    southCell := southCell
    southOutside := southOutside
    northCell_in_box := hnorthBox
    southCell_in_box := hsouthBox
    northBond := hnorthBond
    southBond := hsouthBond
    northOutside_block := hnorthBlock
    southOutside_block := hsouthBlock
    route := full
    route_isPath := hfullPath
    support_kind := by
      intro p hp
      have hp' : p = northOutside ∨
          p ∈ inside.support ∨ p = southOutside := by
        simpa [full, throughSouth] using hp
      rcases hp' with rfl | hpInside | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hinsideSupport p hpInside))
      · exact Or.inr (Or.inr rfl)
    support_in_collar := hfullSupport
    child_mem := hchildMem
  }⟩

end CriticalPortRoute

namespace CriticalReplayAnchor

variable {Label : Type*} [DecidableEq Label]
  {S : System 2 Label} {scale : ℕ+} {repeats : ℕ} {cut delta : ℤ}
  {shape : Witness.T18.Shape} {before : S.State}
  {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {data : CriticalStepData S scale ((repeats : ℤ) + 1)
    before placement enabled}

/-- If the least critical event is entry into the flagpole macroblock, replay
of the critical tile itself already occupies one of the two unequal-arm tail
exit blocks. -/
theorem replay_flagpole_to_forbiddenTail
    (hflagpole : FlagpoleBlockOccupied scale ((repeats : ℤ) + 1) data.after.1)
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (anchor : CriticalReplayAnchor data context.firstDescriptor.toWindow
      (Blocks.scaleVector scale (Witness.T18.point delta 0)))
    (htemperature : S.TemperatureOne)
    (hybrid : S.State)
    (hhybrid : hybrid.1 = Movies.hybridRaw
      context.firstDescriptor.toWindow
      (Blocks.scaleVector scale (Witness.T18.point delta 0))
      before.1 before.1)
    {short : ℕ} (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    ∃ finish : S.State,
      S.FiniteProduces hybrid finish ∧
        ArmRowsUnchanged scale hybrid.1 finish.1 ∧
          Blocks.OccupiedBlock scale finish.1
            (Blocks.blockIndex scale anchor.childPosition) ∧
            Witness.T18.tailExitFamily repeats short
              (Blocks.blockIndex scale anchor.childPosition) := by
  let shift := Blocks.scaleVector scale (Witness.T18.point delta 0)
  have hsourceBlock := data.eastWrapSoleBreak hflagpole
  cases anchor with
  | left hparentSide hchildVacant =>
      let anchor : CriticalReplayAnchor data context.firstDescriptor.toWindow
          shift := .left hparentSide hchildVacant
      rcases anchor.replay htemperature hybrid hhybrid with
        ⟨finish, hproduce, hchild, hraw⟩
      have hchildValue : finish.1 placement.position = some placement.tile := by
        simpa [CriticalReplayAnchor.childPosition, anchor] using hchild
      have hoccupied : Blocks.OccupiedBlock scale finish.1
          (Blocks.blockIndex scale placement.position) :=
        (Blocks.occupiedBlock_iff_exists_physical finish.1
          (Blocks.blockIndex scale placement.position)).mpr
          ⟨placement.position, (Blocks.mem_cells_iff scale _ _).mpr rfl,
            by
              change finish.1 placement.position ≠ none
              rw [hchildValue]
              simp⟩
      have hrows : ArmRowsUnchanged scale hybrid.1 finish.1 := by
        intro p hpRow
        have hpNotChild : p ≠ anchor.childPosition := by
          intro hpChild
          have hrowNe := data.child_inCriticalReplayRegion.blockRow_ne_three
          have hpBlock := congrArg (fun q => Blocks.blockIndex scale q 1)
            hpChild
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.symm.trans hpThree)
          · exact hrowNe.2 (hpBlock.symm.trans hpNegThree)
        rw [hraw]
        exact Configuration.place_of_ne hybrid.1 placement.tile hpNotChild
      refine ⟨finish, hproduce, hrows, ?_, ?_⟩
      · simpa [CriticalReplayAnchor.childPosition, anchor] using hoccupied
      · left
        change Blocks.blockIndex scale placement.position =
          Witness.T18.point ((repeats : ℤ) + 2) 0
        exact hsourceBlock.trans (by
          congr 1 <;> omega)
  | right hparentSide hchildVacant =>
      let anchor : CriticalReplayAnchor data context.firstDescriptor.toWindow
          shift := .right hparentSide hchildVacant
      rcases anchor.replay htemperature hybrid hhybrid with
        ⟨finish, hproduce, hchild, hraw⟩
      let endpoint := Movies.normalizePosition shift placement.position
      have hchildValue : finish.1 endpoint = some placement.tile := by
        simpa [endpoint, CriticalReplayAnchor.childPosition, anchor] using
          hchild
      have hoccupied : Blocks.OccupiedBlock scale finish.1
          (Blocks.blockIndex scale endpoint) :=
        (Blocks.occupiedBlock_iff_exists_physical finish.1
          (Blocks.blockIndex scale endpoint)).mpr
          ⟨endpoint, (Blocks.mem_cells_iff scale _ _).mpr rfl,
            by
              change finish.1 endpoint ≠ none
              rw [hchildValue]
              simp⟩
      have hrows : ArmRowsUnchanged scale hybrid.1 finish.1 := by
        intro p hpRow
        have hpNotChild : p ≠ anchor.childPosition := by
          intro hpChild
          have hrowNe := data.child_inCriticalReplayRegion.blockRow_ne_three
          have hrowNormalized :=
            blockRow_normalize_horizontal scale delta placement.position
          have hpBlock : Blocks.blockIndex scale p 1 =
              Blocks.blockIndex scale placement.position 1 := by
            rw [hpChild]
            simpa [CriticalReplayAnchor.childPosition, anchor, shift] using
              hrowNormalized
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.symm.trans hpThree)
          · exact hrowNe.2 (hpBlock.symm.trans hpNegThree)
        rw [hraw]
        exact Configuration.place_of_ne hybrid.1 placement.tile hpNotChild
      refine ⟨finish, hproduce, hrows, ?_, ?_⟩
      · simpa [CriticalReplayAnchor.childPosition, anchor, endpoint] using
          hoccupied
      · right
        have hneg : -(Witness.T18.point delta 0) =
            Witness.T18.point (-delta) 0 := by
          ext i
          fin_cases i <;> simp
        have hindex : Blocks.blockIndex scale endpoint =
            Witness.T18.point ((short : ℤ) + 2) 0 := by
          dsimp [endpoint]
          unfold Movies.normalizePosition
          rw [Blocks.blockIndex_translate_neg_scale, hsourceBlock, hneg,
            Witness.T18.translate_point]
          congr 1 <;> omega
        simpa [CriticalReplayAnchor.childPosition, anchor, endpoint,
          Witness.T18.tailExitFamily] using hindex

end CriticalReplayAnchor

/-- Complete target-coordinate classification of the first illegal physical
macroblock reached by Figure-7 replay. -/
def Figure7Forbidden (top bottom : ℕ)
    (p : Geometry.Position 2) : Prop :=
  Witness.T18.upperExitFamily bottom p ∨
    Witness.T18.lowerExitFamily top p ∨
      Witness.T18.tailExitFamily top bottom p

/-- End-to-end physical Figure-7 endpoint.  Equal flat movies splice the
pre-critical prefix; the first critical tile is replayed; then either a finite
old prefix segment reaches a port exit, or a first flagpole placement is
already in a tail exit. -/
theorem spliceAndReplay_toFigure7Forbidden
    {Label : Type*} [DecidableEq Label] {S : System 2 Label}
    {scale : ℕ+} {repeats short : ℕ} {cut delta : ℤ}
    {shape : Witness.T18.Shape} {before : S.State}
    {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData S scale ((repeats : ℤ) + 1)
      before placement enabled)
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hseed : SupportWestWithNeighborMargin S.seed.support
      (Blocks.scaleInt scale * cut))
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements before)
    (htemperature : S.TemperatureOne)
    (hshort : (short : ℤ) + delta = (repeats : ℤ))
    (hsignature : flatMovieSignature scale cut
        (Movies.bondMovieOf S.glue before.1
          context.firstDescriptor.toWindow placements) =
      flatMovieSignature scale (cut + delta)
        (Movies.bondMovieOf S.glue before.1
          context.secondDescriptor.toWindow placements)) :
    ∃ hybrid finish : S.State, ∃ endpoint : Geometry.Position 2,
      S.FiniteProduces S.seedState hybrid ∧
        hybrid.1 = Movies.hybridRaw context.firstDescriptor.toWindow
          (Blocks.scaleVector scale (Witness.T18.point delta 0))
          before.1 before.1 ∧
        S.FiniteProduces hybrid finish ∧
          ArmRowsUnchanged scale hybrid.1 finish.1 ∧
            Blocks.OccupiedBlock scale finish.1
              (Blocks.blockIndex scale endpoint) ∧
              Figure7Forbidden repeats short
                (Blocks.blockIndex scale endpoint) := by
  let shift := Blocks.scaleVector scale (Witness.T18.point delta 0)
  let certificate : UniformDoubleWindow S scale cut delta before :=
    UniformDoubleWindow.ofFigure4 S scale repeats cut delta before shape
      context hseed
  have hsignature' : flatMovieSignature scale cut
        (Movies.bondMovieOf S.glue before.1
          certificate.descriptor.toWindow placements) =
      flatMovieSignature scale (cut + delta)
        (Movies.bondMovieOf S.glue before.1
          (certificate.descriptor.translate shift).toWindow placements) := by
    simpa [certificate, UniformDoubleWindow.ofFigure4, shift,
      Figure4PrefixGeometry.secondDescriptor] using hsignature
  rcases certificate.splice_of_flatMovieSignature_eq run hsignature' with
    ⟨hybrid, hsplice, hhybrid⟩
  rcases CriticalReplayAnchor.exists_ofFigure4 data context with ⟨anchor⟩
  rcases data.critical_after with hbox | hflagpole
  · rcases CriticalPortRoute.exists_ofBoxCritical hbox with ⟨route⟩
    rcases route.replay_to_forbiddenPort context anchor htemperature hybrid
        hhybrid hshort with
      ⟨finish, hreplay, hrows, hoccupied, hport⟩
    rcases hport with hupper | hlower
    · exact ⟨hybrid, finish,
        CriticalPortRoute.replayExitPosition route context anchor,
        hsplice, hhybrid, hreplay, hrows, hoccupied, Or.inl hupper⟩
    · exact ⟨hybrid, finish,
        CriticalPortRoute.replayExitPosition route context anchor,
        hsplice, hhybrid, hreplay, hrows, hoccupied,
        Or.inr (Or.inl hlower)⟩
  · rcases anchor.replay_flagpole_to_forbiddenTail hflagpole context
        htemperature hybrid hhybrid hshort with
      ⟨finish, hreplay, hrows, hoccupied, htail⟩
    exact ⟨hybrid, finish, anchor.childPosition, hsplice, hhybrid, hreplay,
      hrows, hoccupied, Or.inr (Or.inr htail)⟩

end Negative
end Tile
