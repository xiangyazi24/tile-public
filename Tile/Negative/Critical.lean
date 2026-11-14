/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.ConstraintGraph
public import Tile.Blocks.Clean
public import Tile.Witness.T18.Shape
public import Tile.ATAM.FiniteRun

@[expose] public section


/-!
# Region-complete critical events

The printed condition (1) on page 20 is a visual path statement.  For the
formal proof we expose its actual graph data: a two-macroblock region, all
occupied cells positively attached through its north and south faces, and a
positive-bond path restricted to the region.  Including every port of both
columns is essential; checking only a drawn keystone route misses a legal
west-column bypass.
-/

namespace Tile
namespace Negative

open ATAM
open Witness.T18

/-- Physical cells in the prospective keystone macroblock or its immediate
western neighbor. -/
def InCriticalBox (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 2) : Prop :=
  Blocks.blockIndex scale p = point (column - 1) 0 ∨
    Blocks.blockIndex scale p = point column 0

/-- The two critical-box columns together with their north/south port rows.
This finite macroblock collar is the complete 2D location family for a first
box event and its external attachment partner. -/
def InCriticalCollar (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 2) : Prop :=
  ∃ y : ℤ, -1 ≤ y ∧ y ≤ 1 ∧
    (Blocks.blockIndex scale p = point (column - 1) y ∨
      Blocks.blockIndex scale p = point column y)

theorem inCriticalBox_implies_inCriticalCollar
    {scale : ℕ+} {column : ℤ} {p : Geometry.Position 2}
    (hp : InCriticalBox scale column p) :
    InCriticalCollar scale column p := by
  exact ⟨0, by omega, by omega, hp⟩

/-- Complete location classification for the fresh tile of either first
critical event: the box-and-port collar or the flagpole macroblock. -/
def InCriticalReplayRegion (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 2) : Prop :=
  InCriticalCollar scale column p ∨
    Blocks.blockIndex scale p = point (column + 1) 0

/-- Every cell in the complete replay region lies in macro-row `-1`, `0`, or
`1`.  In particular, replay can never touch either arm lane at row `±3`.
This row separation is independent of the critical column and of scale. -/
theorem InCriticalReplayRegion.blockRow_bounds
    {scale : ℕ+} {column : ℤ} {p : Geometry.Position 2}
    (hp : InCriticalReplayRegion scale column p) :
    -1 ≤ Blocks.blockIndex scale p 1 ∧
      Blocks.blockIndex scale p 1 ≤ 1 := by
  rcases hp with ⟨y, hylower, hyupper, hwest | heast⟩ | hflagpole
  · rw [hwest]
    simpa using ⟨hylower, hyupper⟩
  · rw [heast]
    simpa using ⟨hylower, hyupper⟩
  · rw [hflagpole]
    simp

theorem InCriticalReplayRegion.blockRow_ne_three
    {scale : ℕ+} {column : ℤ} {p : Geometry.Position 2}
    (hp : InCriticalReplayRegion scale column p) :
    Blocks.blockIndex scale p 1 ≠ 3 ∧
      Blocks.blockIndex scale p 1 ≠ -3 := by
  have hbounds := hp.blockRow_bounds
  omega

/-- An occupied critical-box cell with a positive bond through the indicated
north/south macroblock face.  The neighbor lies outside the box pair; the
path vertices themselves remain inside it. -/
def IsBoxPort {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) (sign : Geometry.AxisSign)
    (p : Geometry.Position 2) : Prop :=
  InCriticalBox scale column p ∧
    ∃ neighbor,
      Bonded law assembly p neighbor ∧
        Blocks.blockIndex scale neighbor =
          Geometry.Position.translate (point 0 sign.coefficient)
            (Blocks.blockIndex scale p)

abbrev IsNorthPort {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) : Geometry.Position 2 → Prop :=
  IsBoxPort scale column law assembly .positive

abbrev IsSouthPort {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) : Geometry.Position 2 → Prop :=
  IsBoxPort scale column law assembly .negative

/-- Strengthened region-complete version of the first critical event: a
positive-bond component inside the two-column box touches both external port
families.  `ReflTransGen.refl` deliberately counts a single cell attached
through both faces. -/
def BoxPortCritical {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) : Prop :=
  ∃ northCell southCell,
    IsNorthPort scale column law assembly northCell ∧
      IsSouthPort scale column law assembly southCell ∧
        Relation.ReflTransGen
          (Geometry.RestrictedEdge (Bonded law assembly)
            (InCriticalBox scale column))
          northCell southCell

/-- The second printed critical event: some physical simulator tile has
entered the flagpole macroblock immediately east of the prospective keystone
column. -/
def FlagpoleBlockOccupied {SimulatorTile : Type*} (scale : ℕ+)
    (column : ℤ)
    (assembly : Configuration (Geometry.Position 2) SimulatorTile) : Prop :=
  Blocks.OccupiedBlock scale assembly (point (column + 1) 0)

/-- The event used for least-index selection. -/
def CriticalEvent {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) : Prop :=
  BoxPortCritical scale column law assembly ∨
    FlagpoleBlockOccupied scale column assembly

theorem isBoxPort_mono {PortState : Type*} {scale : ℕ+} {column : ℤ}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly 2 PortState}
    (hsub : Configuration.IsSubconfiguration small large)
    {sign : Geometry.AxisSign} {p : Geometry.Position 2}
    (hport : IsBoxPort scale column law small sign p) :
    IsBoxPort scale column law large sign p := by
  rcases hport with ⟨hbox, neighbor, hbond, hblock⟩
  exact ⟨hbox, neighbor, hbond.mono hsub, hblock⟩

/-- Once the two port families become positively connected, irreversible tile
growth cannot destroy that event. -/
theorem BoxPortCritical.mono {PortState : Type*} {scale : ℕ+} {column : ℤ}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly 2 PortState}
    (hsub : Configuration.IsSubconfiguration small large)
    (hcritical : BoxPortCritical scale column law small) :
    BoxPortCritical scale column law large := by
  rcases hcritical with ⟨northCell, southCell, hnorth, hsouth, hpath⟩
  refine ⟨northCell, southCell, isBoxPort_mono hsub hnorth,
    isBoxPort_mono hsub hsouth, ?_⟩
  apply Relation.ReflTransGen.mono
    (r := Geometry.RestrictedEdge (Bonded law small)
      (InCriticalBox scale column))
    (p := Geometry.RestrictedEdge (Bonded law large)
      (InCriticalBox scale column))
  · intro first second hedge
    exact ⟨hedge.1, hedge.2.1, hedge.2.2.mono hsub⟩
  · exact hpath

theorem FlagpoleBlockOccupied.mono {SimulatorTile : Type*}
    {scale : ℕ+} {column : ℤ}
    {small large : Configuration (Geometry.Position 2) SimulatorTile}
    (hsub : Configuration.IsSubconfiguration small large)
    (hoccupied : FlagpoleBlockOccupied scale column small) :
    FlagpoleBlockOccupied scale column large :=
  Blocks.OccupiedBlock.mono hsub hoccupied

theorem CriticalEvent.mono {PortState : Type*} {scale : ℕ+} {column : ℤ}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly 2 PortState}
    (hsub : Configuration.IsSubconfiguration small large)
    (hcritical : CriticalEvent scale column law small) :
    CriticalEvent scale column law large := by
  rcases hcritical with hbox | hflagpole
  · exact Or.inl (BoxPortCritical.mono hsub hbox)
  · exact Or.inr (FlagpoleBlockOccupied.mono hsub hflagpole)

/-- A local separator is a component-constant coloring of the positive-bond
graph inside the critical box, with all north ports on one shore and all
south ports on the other. -/
structure BoxSeparator {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) where
  color : Geometry.Position 2 → Bool
  bond_constant : ConstraintGraph.EdgeConstant
    (Geometry.RestrictedEdge (Bonded law assembly)
      (InCriticalBox scale column)) color
  north : ∀ ⦃p⦄, IsNorthPort scale column law assembly p → color p = false
  south : ∀ ⦃p⦄, IsSouthPort scale column law assembly p → color p = true

/-- Before the first region-complete critical event, the required local
separator exists by pure component graph logic. -/
theorem exists_boxSeparator_of_not_boxPortCritical
    {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState)
    (hnot : ¬BoxPortCritical scale column law assembly) :
    Nonempty (BoxSeparator scale column law assembly) := by
  let edge := Geometry.RestrictedEdge (Bonded law assembly)
    (InCriticalBox scale column)
  let north : Set (Geometry.Position 2) :=
    {p | IsNorthPort scale column law assembly p}
  let south : Set (Geometry.Position 2) :=
    {p | IsSouthPort scale column law assembly p}
  have hsymm : ∀ ⦃x y⦄, edge x y → edge y x := by
    intro x y hxy
    exact ⟨hxy.2.1, hxy.1, hxy.2.2.symm⟩
  have hconsistent : ConstraintGraph.Consistent edge north south := by
    intro x hx y hy hpath
    exact hnot ⟨x, y, hx, hy, hpath⟩
  rcases (ConstraintGraph.exists_certificate_iff hsymm north south).mpr
      hconsistent with ⟨color, hconstant, hforcing⟩
  exact ⟨⟨color, hconstant, hforcing.1, hforcing.2⟩⟩

/-- A newly created external port bond incident to the fresh tile. -/
structure PortIncident {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (before : RawAssembly 2 PortState) (child : Geometry.Position 2)
    (tile : TileType 2 PortState) (sign : Geometry.AxisSign) where
  cell : Geometry.Position 2
  neighbor : Geometry.Position 2
  cell_in_box : InCriticalBox scale column cell
  bond_after : Bonded law (before.place child tile) cell neighbor
  neighbor_block : Blocks.blockIndex scale neighbor =
    Geometry.Position.translate (point 0 sign.coefficient)
      (Blocks.blockIndex scale cell)
  incident : cell = child ∨ neighbor = child

/-- A newly created internal critical-box bond incident to the fresh tile. -/
structure InternalIncident {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (before : RawAssembly 2 PortState) (child : Geometry.Position 2)
    (tile : TileType 2 PortState) where
  first : Geometry.Position 2
  second : Geometry.Position 2
  first_in_box : InCriticalBox scale column first
  second_in_box : InCriticalBox scale column second
  bond_after : Bonded law (before.place child tile) first second
  incident : first = child ∨ second = child

/-- Exhaustive source of a first region-complete box event. -/
inductive BoxCriticalCause {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (before : RawAssembly 2 PortState) (child : Geometry.Position 2)
    (tile : TileType 2 PortState) : Type _ where
  | northPort : PortIncident scale column law before child tile .positive →
      BoxCriticalCause scale column law before child tile
  | southPort : PortIncident scale column law before child tile .negative →
      BoxCriticalCause scale column law before child tile
  | internal : InternalIncident scale column law before child tile →
      BoxCriticalCause scale column law before child tile

theorem PortIncident.child_inCriticalCollar
    {PortState : Type*} {scale : ℕ+} {column : ℤ}
    {law : Model.InteractionLaw PortState}
    {before : RawAssembly 2 PortState} {child : Geometry.Position 2}
    {tile : TileType 2 PortState} {sign : Geometry.AxisSign}
    (incident : PortIncident scale column law before child tile sign) :
    InCriticalCollar scale column child := by
  rcases incident.incident with hcell | hneighbor
  · rw [← hcell]
    exact inCriticalBox_implies_inCriticalCollar incident.cell_in_box
  · rw [← hneighbor]
    refine ⟨sign.coefficient, ?_, ?_, ?_⟩
    · cases sign <;> simp [Geometry.AxisSign.coefficient]
    · cases sign <;> simp [Geometry.AxisSign.coefficient]
    · rcases incident.cell_in_box with hwest | heast
      · left
        calc
          Blocks.blockIndex scale incident.neighbor =
              Geometry.Position.translate (point 0 sign.coefficient)
                (Blocks.blockIndex scale incident.cell) :=
            incident.neighbor_block
          _ = point (column - 1) sign.coefficient := by
            rw [hwest, translate_point]
            congr 1 <;> omega
      · right
        calc
          Blocks.blockIndex scale incident.neighbor =
              Geometry.Position.translate (point 0 sign.coefficient)
                (Blocks.blockIndex scale incident.cell) :=
            incident.neighbor_block
          _ = point column sign.coefficient := by
            rw [heast, translate_point]
            congr 1 <;> omega

theorem BoxCriticalCause.child_inCriticalCollar
    {PortState : Type*} {scale : ℕ+} {column : ℤ}
    {law : Model.InteractionLaw PortState}
    {before : RawAssembly 2 PortState} {child : Geometry.Position 2}
    {tile : TileType 2 PortState}
    (cause : BoxCriticalCause scale column law before child tile) :
    InCriticalCollar scale column child := by
  cases cause with
  | northPort incident | southPort incident =>
      exact incident.child_inCriticalCollar
  | internal incident =>
      rcases incident.incident with hfirst | hsecond
      · rw [← hfirst]
        exact inCriticalBox_implies_inCriticalCollar incident.first_in_box
      · rw [← hsecond]
        exact inCriticalBox_implies_inCriticalCollar incident.second_in_box

/-- A one-cell placement can create the first box connection only by creating
a north-port bond, a south-port bond, or an internal path bond.  Every new bond
is explicitly incident to the fresh cell. -/
theorem exists_boxCriticalCause_of_place
    {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (before : RawAssembly 2 PortState) (child : Geometry.Position 2)
    (tile : TileType 2 PortState)
    (hbefore : ¬BoxPortCritical scale column law before)
    (hafter : BoxPortCritical scale column law (before.place child tile)) :
    Nonempty (BoxCriticalCause scale column law before child tile) := by
  rcases hafter with ⟨northCell, southCell, hnorth, hsouth, hpath⟩
  rcases hnorth with
    ⟨hnorthBox, northNeighbor, hnorthBond, hnorthBlock⟩
  rcases hsouth with
    ⟨hsouthBox, southNeighbor, hsouthBond, hsouthBlock⟩
  rcases hnorthBond.place_old_or_incident with hnorthOld | hnorthIncident
  · rcases hsouthBond.place_old_or_incident with hsouthOld | hsouthIncident
    · let oldEdge := Geometry.RestrictedEdge (Bonded law before)
        (InCriticalBox scale column)
      let newEdge := Geometry.RestrictedEdge
        (Bonded law (before.place child tile)) (InCriticalBox scale column)
      let exceptional : Geometry.Position 2 → Geometry.Position 2 → Prop :=
        fun first second =>
          InCriticalBox scale column first ∧
            InCriticalBox scale column second ∧
              Bonded law (before.place child tile) first second ∧
                (first = child ∨ second = child)
      have hedge : ∀ ⦃first second⦄, newEdge first second →
          oldEdge first second ∨ exceptional first second := by
        intro first second hnew
        rcases hnew.2.2.place_old_or_incident with hold | hincident
        · exact Or.inl ⟨hnew.1, hnew.2.1, hold⟩
        · exact Or.inr ⟨hnew.1, hnew.2.1, hnew.2.2, hincident⟩
      rcases Geometry.reflTransGen_old_or_exceptional hedge hpath with
          holdPath | ⟨first, second, hexceptional⟩
      · exact (hbefore ⟨northCell, southCell,
          ⟨hnorthBox, northNeighbor, hnorthOld, hnorthBlock⟩,
          ⟨hsouthBox, southNeighbor, hsouthOld, hsouthBlock⟩,
          holdPath⟩).elim
      · exact ⟨.internal {
          first := first
          second := second
          first_in_box := hexceptional.1
          second_in_box := hexceptional.2.1
          bond_after := hexceptional.2.2.1
          incident := hexceptional.2.2.2
        }⟩
    · exact ⟨.southPort {
        cell := southCell
        neighbor := southNeighbor
        cell_in_box := hsouthBox
        bond_after := hsouthBond
        neighbor_block := hsouthBlock
        incident := hsouthIncident
      }⟩
  · exact ⟨.northPort {
      cell := northCell
      neighbor := northNeighbor
      cell_in_box := hnorthBox
      bond_after := hnorthBond
      neighbor_block := hnorthBlock
      incident := hnorthIncident
    }⟩

/-- Exact one-cell data at the first critical transition.  In particular, the
positive parent predates the critical tile; it is not reconstructed from a
post-event path. -/
structure CriticalStepData {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (scale : ℕ+) (column : ℤ)
    (before : S.State) (placement : S.Placement)
    (enabled : S.CanAttach before placement.position placement.tile) where
  not_before : ¬CriticalEvent scale column S.glue.interactionLaw before.1
  critical_after : CriticalEvent scale column S.glue.interactionLaw
    (S.attachState before placement.position placement.tile enabled).1
  parent : Geometry.Position 2
  parent_mem : parent ∈ before.1.support
  parent_bond : Bonded S.glue.interactionLaw
    (S.attachState before placement.position placement.tile enabled).1
    parent placement.position

namespace CriticalStepData

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {scale : ℕ+} {column : ℤ} {before : S.State}
  {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}

/-- The successor state named by the stored enabled placement. -/
def after (_data : CriticalStepData S scale column before placement enabled) :
    S.State :=
  S.attachState before placement.position placement.tile enabled

theorem child_vacant
    (_data : CriticalStepData S scale column before placement enabled) :
    Configuration.Vacant before.1 placement.position :=
  enabled.2.1

theorem parent_ne_child
    (data : CriticalStepData S scale column before placement enabled) :
    data.parent ≠ placement.position := by
  exact data.parent_bond.adjacent.ne

/-- If the stored critical successor realizes condition (1), its fresh tile
has one of the three exhaustive bond incidences above. -/
theorem boxCriticalCause
    (data : CriticalStepData S scale column before placement enabled)
    (hbox : BoxPortCritical scale column S.glue.interactionLaw data.after.1) :
    Nonempty (BoxCriticalCause scale column S.glue.interactionLaw before.1
      placement.position placement.tile) := by
  have hnotBox : ¬BoxPortCritical scale column S.glue.interactionLaw before.1 :=
    fun hcritical => data.not_before (Or.inl hcritical)
  rw [after, S.attachState_val] at hbox
  exact exists_boxCriticalCause_of_place scale column S.glue.interactionLaw
    before.1 placement.position placement.tile hnotBox hbox

/-- E4 (`EastWrapSoleBreak`): if condition (2) is the first critical event,
the critical tile itself lies in the flagpole macroblock.  Thus this block is
the unique forced break in the otherwise potentially live east wrap; the fact
is chronological, not inferred from target distance. -/
theorem eastWrapSoleBreak
    (data : CriticalStepData S scale column before placement enabled)
    (hflagpole : FlagpoleBlockOccupied scale column data.after.1) :
    Blocks.blockIndex scale placement.position = point (column + 1) 0 := by
  have hnotFlagpole : ¬FlagpoleBlockOccupied scale column before.1 :=
    fun hoccupied => data.not_before (Or.inr hoccupied)
  rw [after, S.attachState_val] at hflagpole
  exact Blocks.OccupiedBlock.blockIndex_of_place_of_not_occupied
    hflagpole hnotFlagpole

/-- The fresh tile of either first event lies in the complete finite replay
region.  This is the event taxonomy needed by the later two-directional
freshness proof. -/
theorem child_inCriticalReplayRegion
    (data : CriticalStepData S scale column before placement enabled) :
    InCriticalReplayRegion scale column placement.position := by
  rcases data.critical_after with hbox | hflagpole
  · rcases data.boxCriticalCause hbox with ⟨cause⟩
    exact Or.inl cause.child_inCriticalCollar
  · exact Or.inr (data.eastWrapSoleBreak hflagpole)

end CriticalStepData

/-- Package the chronological fragments on both sides of the first critical
transition. -/
structure FirstCriticalRunData {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (scale : ℕ+) (column : ℤ) where
  final : S.State
  leading : List S.Placement
  trailing : List S.Placement
  before : S.State
  placement : S.Placement
  enabled : S.CanAttach before placement.position placement.tile
  step : CriticalStepData S scale column before placement enabled
  leading_run : S.PlacementRun S.seedState leading before
  trailing_run : S.PlacementRun step.after trailing final

/-- Temperature one turns the enabled critical placement into a stored old
positive predecessor. -/
theorem exists_criticalStepData_of_enabled
    {Label : Type*} [DecidableEq Label] (S : System 2 Label)
    (htemperature : S.TemperatureOne) (scale : ℕ+) (column : ℤ)
    (before : S.State) (placement : S.Placement)
    (enabled : S.CanAttach before placement.position placement.tile)
    (hbefore : ¬CriticalEvent scale column S.glue.interactionLaw before.1)
    (hafter : CriticalEvent scale column S.glue.interactionLaw
      (S.attachState before placement.position placement.tile enabled).1) :
    Nonempty (CriticalStepData S scale column before placement enabled) := by
  change S.temperature = 1 at htemperature
  have henabledOne : EnabledAt 1 S.glue.interactionLaw before.1
      placement.position placement.tile := by
    simpa only [htemperature] using enabled.2
  rcases (enabledAt_one_iff S.glue.interactionLaw before.1
      placement.position placement.tile).mp henabledOne with
    ⟨_, direction, hpositive⟩
  rcases exists_neighbor_of_contribution_pos hpositive with
    ⟨parentTile, hparentTile⟩
  let parent := Geometry.Position.translate direction.step placement.position
  have hparentMem : parent ∈ before.1.support := by
    simp [parent, Configuration.support, hparentTile]
  have hface : PositiveBond S.glue.interactionLaw
      (before.1.place placement.position placement.tile)
      (Geometry.Face.based placement.position direction) := by
    unfold PositiveBond
    rw [faceStrength_place_at]
    exact hpositive
  have hbond : Bonded S.glue.interactionLaw
      (S.attachState before placement.position placement.tile enabled).1
      parent placement.position := by
    rw [S.attachState_val]
    apply Bonded.symm
    exact ⟨Geometry.Face.based placement.position direction, rfl, rfl, hface⟩
  exact ⟨{
    not_before := hbefore
    critical_after := hafter
    parent := parent
    parent_mem := hparentMem
    parent_bond := hbond
  }⟩

/-- Least-event extraction from an arbitrary finite placement run.

The returned equality is not bookkeeping decoration: later arguments know
facts about the supplied final state (for example its decoded Figure-4
shape).  Recording that the packaged trailing run ends at exactly that state
prevents those facts from being lost when the first critical transition is
selected. -/
theorem firstCriticalRunData_of_placementRun
    {Label : Type*} [DecidableEq Label] (S : System 2 Label)
    (htemperature : S.TemperatureOne) (scale : ℕ+) (column : ℤ)
    {placements : List S.Placement} {finish : S.State}
    (run : S.PlacementRun S.seedState placements finish)
    (hseed : ¬CriticalEvent scale column S.glue.interactionLaw S.seed)
    (hfinish : CriticalEvent scale column S.glue.interactionLaw finish.1) :
    ∃ data : FirstCriticalRunData S scale column, data.final = finish := by
  let P : S.State → Prop := fun state =>
    CriticalEvent scale column S.glue.interactionLaw state.1
  rcases run.exists_first_transition S P hseed hfinish with
    ⟨leading, placement, trailing, before, enabled, _hsplit,
      hleading, hbefore, hafter, htrailing⟩
  rcases exists_criticalStepData_of_enabled S htemperature scale column
      before placement enabled hbefore hafter with ⟨step⟩
  exact ⟨{
    final := finish
    leading := leading
    trailing := trailing
    before := before
    placement := placement
    enabled := enabled
    step := step
    leading_run := hleading
    trailing_run := htrailing
  }, rfl⟩

end Negative
end Tile
