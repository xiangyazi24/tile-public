/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.ConstraintGraph
public import Tile.Blocks.Clean
public import Tile.ATAM.FiniteRun

@[expose] public section


/-!
# Region-complete critical events for a three-dimensional simulator

The target system of the negative argument stays two-dimensional
(`Witness.T18.system`); only the *simulator* becomes three-dimensional and is
decoded through `Blocks.SliceEmbedding.plane2In3`, whose macroblock embedding
is `p ↦ ![p 0, p 1, 0]`.  This file is the three-dimensional counterpart of
`Tile.Negative.Critical`: it names the region in which the paper's first
critical event is allowed to happen, its north/south attachment ports, and the
graph-theoretic separator that exists as long as no such event has occurred.

## The repair lane

The printed condition (1) on page 20 is a *planar picture*: two macroblocks,
the prospective keystone macro-column and its western neighbour, both drawn in
the plane of the page.  Read literally in three dimensions this region is
**insufficient**, and the two-dimensional predicate must not be lifted
mechanically to the `z = 0` slice.  `Witness.T18.Shape.PreFlagpole` explicitly
permits `tail = .key repeats`, i.e. the keystone target cell may already be
represented; the keystone macro-column's `z = ±1` macroblock shadows are then
one macroblock face away from a represented target cell, hence *legal clean
fuzz*.  A positive-bond chain may run over or under the drawn keystone and
connect the northern and southern finger sides while the planar critical
predicate is still false.  This is the three-dimensional *analogue* of the
west-bypass recorded as `ERRATA` P1, and not that defect rotated: `ERRATA.md`
says of P1 that the obstruction already exists in two dimensions and needs no
third, and P1's escape runs through a block the printed condition (1)
explicitly names, whereas the macro-height lane below is named nowhere in the
source.  The two are independent gaps in the same printed region.

The repaired region below therefore carries **six** macroblocks: both
macro-columns `column - 1` and `column`, at all three clean-legal macro-heights
`z ∈ {-1, 0, 1}`.  All six together are a deliberately *conservative*,
translation-stable, height-closed superset.  Only the two keystone-column
shadows are the demonstrated bypass; the two western shadows are carried
without any claim about them, and **no emptiness of them is assumed or used
anywhere in this development**.  A larger region simply makes
`¬BoxPortCritical3` a stronger hypothesis, whereas assuming emptiness instead
of deriving it is precisely the move that produced the planar gap.

Every statement in this file is assembly-generic — no `MapsCleanlyTo`
hypothesis appears anywhere — so the six blocks are a *definition of where we
look*, never an assumption that nothing exists elsewhere.  Sufficiency of the
six blocks is therefore not a fact of this module: it needs, in addition, that
no occupied non-origin macroblock of a clean `plane2In3` simulator can sit at
`|z| ≥ 2`.  That is a genuine theorem of the clean-map layer, derived from
`Blocks.plane2In3_not_withinOneFace_of_remote_height` together with
`Blocks.plane2In3_withinOneFace_offSlice`, and it is consumed where the failure
of `BoxPortCritical3` is turned into geometry.  It is deliberately *not*
restated here, and nothing here silently assumes it.

## Coordinates

No three-dimensional Cartesian abbreviation is introduced.  Macroblock indices
are written in the primitive normal form `![x, y, z]`, which is what any later
`point3`-style abbreviation reduces to definitionally.  Keeping this module
free of a shared coordinate helper is what lets it be compiled independently of
its sibling three-dimensional modules.
-/

namespace Tile
namespace Negative
namespace ThreeD

open ATAM

/-- Physical simulator cells of the **repaired** critical region: the
prospective keystone macro-column `column` and its immediate western
neighbour `column - 1`, taken at *all three* clean-legal macro-heights
`z ∈ {-1, 0, 1}` rather than only on the decoded `z = 0` slice.

The four off-slice blocks are the repair lane described in the module
docstring, and the two pairs play different roles.  The *keystone-column* pair
`![column, 0, ±1]` is the essential one: when the keystone target cell is
represented those two blocks are legal clean fuzz, so a bond chain may occupy
them and bypass the planar region drawn on page 20.  The *western* pair
`![column - 1, 0, ±1]` is carried conservatively, with no claim that it is
legal and none that it is empty — for instance, when this definition is
instantiated with `column = repeats + 1`, at `repeats = 0` the western column
projects onto the seed cell, which is represented, so its shadows are
clean-legal too.

The height is a *bounded existential* rather than a three-way disjunction so
that the downstream case analyses stay two-way in the column and hand the
height off to `omega`. -/
def InCriticalBox3 (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) : Prop :=
  ∃ z : ℤ, -1 ≤ z ∧ z ≤ 1 ∧
    (Blocks.blockIndex scale p = ![column - 1, 0, z] ∨
      Blocks.blockIndex scale p = ![column, 0, z])

/-- Every cell of the repaired region sits in macro-row `0`: the repair
enlarges the drawn region in the macro-height direction only, never in the
macro-row direction. -/
theorem InCriticalBox3.blockRow_eq_zero
    {scale : ℕ+} {column : ℤ} {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale column p) :
    Blocks.blockIndex scale p 1 = 0 := by
  obtain ⟨z, _, _, hwest | heast⟩ := hp
  · rw [hwest]; simp
  · rw [heast]; simp

/-- The six critical macroblocks together with their north and south port
rows, at every clean-legal macro-height: `x ∈ {column - 1, column}`,
`y ∈ {-1, 0, 1}`, `z ∈ {-1, 0, 1}`, eighteen macroblocks in all.  This is the
complete location family for a first box event together with its external
attachment partner.

The collar is *height-closed by construction*: a north/south port step changes
only the macro-row, so the port neighbour of a box cell sitting at height `z`
again sits at height `z`.  A collar restricted to `z = 0` would be wrong, not
merely weak: `PortIncident3.child_inCriticalCollar3` below would then be
false for a port out of one of the four off-slice box blocks. -/
def InCriticalCollar3 (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) : Prop :=
  ∃ y z : ℤ, -1 ≤ y ∧ y ≤ 1 ∧ -1 ≤ z ∧ z ≤ 1 ∧
    (Blocks.blockIndex scale p = ![column - 1, y, z] ∨
      Blocks.blockIndex scale p = ![column, y, z])

/-- A box cell is a collar cell at macro-row `0` and its own macro-height. -/
theorem inCriticalBox3_implies_inCriticalCollar3
    {scale : ℕ+} {column : ℤ} {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale column p) :
    InCriticalCollar3 scale column p := by
  obtain ⟨z, hzlower, hzupper, hp⟩ := hp
  exact ⟨0, z, by omega, by omega, hzlower, hzupper, hp⟩

/-- The prospective flagpole macro-column immediately east of the keystone,
again at all three clean-legal macro-heights.

Unlike `InCriticalBox3`, the three shells here are **not** a repair: they are a
conservative, height-closed, assembly-generic carrier, and under cleanliness
they are equivalent to the single `z = 0` block.

The reason for each half of that sentence.  This file is assembly-generic — no
`MapsCleanlyTo` appears anywhere in it — because `CriticalEvent3` drives
least-index selection and monotonicity along a placement run, where the
macro-height of an occupied block is simply not known; the three-shell form is
what lets `Confinement.flagpoleColumnOccupied3_of_occupiedBlock` turn an
occupancy of unknown height into an instance of condition (2).  On the actual
clean chain, however, the two shadows are empty: `criticalEnvelope` caps the
macro-column at `repeats + 1`, and `flaggedEnvelope` extends it by exactly
`point (repeats+2) 0` and `point (repeats+3) 0` — the flagpole and flag cells,
which appear only *after* the critical event.  So `point (repeats+2) 0` is
unrepresented before the flagpole, and by the no-diagonal-fuzz rule an occupied
`![repeats+2, 0, ±1]` would force its projection to be represented.  See
`DoubleWindowBase.not_occupiedBlock_flagpoleShadow_of_preFlagpole`.

This is worth stating precisely because the opposite claim is exactly what the
*printed* clean-map condition would license: its `f` zeroes the third
coordinate, so it reads the shadow as one face from the keystone.  Under the
repaired simulator-L1 predicate the distance from `![repeats+2, 0, ±1]` to
`embed (point (repeats+1) 0)` is two faces, not one.  The contrast with
`InCriticalBox3` is the whole point: `p 0 = repeats + 1` *is* a disjunct of
`criticalEnvelope`, so the keystone shadows can be legal clean fuzz and that
widening cannot be dropped. -/
def InFlagpoleColumn3 (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) : Prop :=
  ∃ z : ℤ, -1 ≤ z ∧ z ≤ 1 ∧
    Blocks.blockIndex scale p = ![column + 1, 0, z]

/-- Complete location classification for the fresh tile of either first
critical event: the eighteen-block collar, or the three-block flagpole
column. -/
def InCriticalReplayRegion3 (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) : Prop :=
  InCriticalCollar3 scale column p ∨ InFlagpoleColumn3 scale column p

/-- Every cell of the complete replay region lies in macro-row `-1`, `0` or
`1`.  In particular replay can never touch either arm lane at macro-row `±3`.
The bound is independent of the critical column, of the scale, and — this is
the new content in three dimensions — of the macro-height. -/
theorem InCriticalReplayRegion3.blockRow_bounds
    {scale : ℕ+} {column : ℤ} {p : Geometry.Position 3}
    (hp : InCriticalReplayRegion3 scale column p) :
    -1 ≤ Blocks.blockIndex scale p 1 ∧
      Blocks.blockIndex scale p 1 ≤ 1 := by
  rcases hp with ⟨y, z, hylower, hyupper, _, _, hwest | heast⟩ |
    ⟨z, _, _, hflagpole⟩
  · rw [hwest]; simpa using ⟨hylower, hyupper⟩
  · rw [heast]; simpa using ⟨hylower, hyupper⟩
  · rw [hflagpole]; simp

/-- The three-dimensional replay-region **height** bound: every cell of the
replay region lies at macro-height `-1`, `0` or `1`.  This has no
two-dimensional counterpart and is what confines the whole replay argument to
the three clean-legal shells.

It is a definitional consequence of the region, so it needs no cleanliness
hypothesis; cleanliness enters one layer up, where it is used to show that no
occupied block at all can sit at `|z| ≥ 2`. -/
theorem InCriticalReplayRegion3.blockHeight_bounds
    {scale : ℕ+} {column : ℤ} {p : Geometry.Position 3}
    (hp : InCriticalReplayRegion3 scale column p) :
    -1 ≤ Blocks.blockIndex scale p 2 ∧
      Blocks.blockIndex scale p 2 ≤ 1 := by
  rcases hp with ⟨y, z, _, _, hzlower, hzupper, hwest | heast⟩ |
    ⟨z, hzlower, hzupper, hflagpole⟩
  · rw [hwest]; simpa using ⟨hzlower, hzupper⟩
  · rw [heast]; simpa using ⟨hzlower, hzupper⟩
  · rw [hflagpole]; simpa using ⟨hzlower, hzupper⟩

/-- The macro-row filter actually consumed by the replay layer: the replay
region is disjoint from the two arm lanes at macro-rows `3` and `-3`. -/
theorem InCriticalReplayRegion3.blockRow_ne_three
    {scale : ℕ+} {column : ℤ} {p : Geometry.Position 3}
    (hp : InCriticalReplayRegion3 scale column p) :
    Blocks.blockIndex scale p 1 ≠ 3 ∧
      Blocks.blockIndex scale p 1 ≠ -3 := by
  have hbounds := hp.blockRow_bounds
  omega

/-- An occupied cell of the six-block critical region carrying a positive bond
that leaves the region through the indicated north/south macroblock face.

Because the predicate quantifies over `InCriticalBox3`, the port families
automatically cover **all six** blocks, including the four off-slice shadows
at `z = ±1`; there is no separate "off-slice port".  The face displacement
`![0, sign.coefficient, 0]` moves one macroblock in the macro-row direction
and keeps the macro-height, which is why the attachment partner is again a
collar cell at the same height. -/
def IsBoxPort3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) (sign : Geometry.AxisSign)
    (p : Geometry.Position 3) : Prop :=
  InCriticalBox3 scale column p ∧
    ∃ neighbor,
      Bonded law assembly p neighbor ∧
        Blocks.blockIndex scale neighbor =
          Geometry.Position.translate ![0, sign.coefficient, 0]
            (Blocks.blockIndex scale p)

/-- A region cell attached northwards, i.e. across the `+y` macroblock face. -/
abbrev IsNorthPort3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) : Geometry.Position 3 → Prop :=
  IsBoxPort3 scale column law assembly .positive

/-- A region cell attached southwards, i.e. across the `-y` macroblock face. -/
abbrev IsSouthPort3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) : Geometry.Position 3 → Prop :=
  IsBoxPort3 scale column law assembly .negative

/-- The macroblock displacement used by the port predicate really is the unit
step across the macro-row (`y`) face, i.e. the macroblock analogue of the
lattice direction `⟨1, sign⟩`.  Recording this identity keeps the port family
tied to actual grid geometry rather than to a hand-written vector. -/
theorem portDisplacement_eq_directionStep (sign : Geometry.AxisSign) :
    (Geometry.Direction.mk (1 : Fin 3) sign).step =
      ![0, sign.coefficient, 0] := by
  funext i
  fin_cases i <;> simp [Geometry.Direction.step, Pi.single, Function.update]

/-- A port neighbour really leaves the critical region.  The region has
macro-row `0` throughout, and a north/south port step changes the macro-row by
`±1`, so the external endpoint of a port bond is never itself a region cell.
This is what makes `IsBoxPort3` an *escape* across a face of the region rather
than an internal bond. -/
theorem not_inCriticalBox3_of_port_neighbor
    {scale : ℕ+} {column : ℤ} {sign : Geometry.AxisSign}
    {p neighbor : Geometry.Position 3}
    (hbox : InCriticalBox3 scale column p)
    (hblock : Blocks.blockIndex scale neighbor =
      Geometry.Position.translate ![0, sign.coefficient, 0]
        (Blocks.blockIndex scale p)) :
    ¬InCriticalBox3 scale column neighbor := by
  intro hneighbor
  -- Both endpoints would have macro-row `0`, but they differ by `±1`.
  have hrow : Blocks.blockIndex scale p 1 = 0 := hbox.blockRow_eq_zero
  have hneighborRow : Blocks.blockIndex scale neighbor 1 = 0 :=
    hneighbor.blockRow_eq_zero
  have hstep : Blocks.blockIndex scale neighbor 1 =
      sign.coefficient + Blocks.blockIndex scale p 1 := by
    rw [hblock]; simp
  have hne : sign.coefficient ≠ 0 := Geometry.AxisSign.coefficient_ne_zero sign
  rw [hneighborRow, hrow] at hstep
  omega

/-- Region-complete condition (1) in three dimensions: a positive-bond
component that stays inside the six-block region touches both external port
families.

`Relation.ReflTransGen` is used deliberately, so that the zero-length path is
included: a single cell that is attached across both the north and the south
macroblock face already joins the two finger sides and is already critical. -/
def BoxPortCritical3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) : Prop :=
  ∃ northCell southCell,
    IsNorthPort3 scale column law assembly northCell ∧
      IsSouthPort3 scale column law assembly southCell ∧
        Relation.ReflTransGen
          (Geometry.RestrictedEdge (Bonded law assembly)
            (InCriticalBox3 scale column))
          northCell southCell

/-- Region-complete condition (2): some physical simulator tile has entered
the flagpole macro-column east of the prospective keystone, at one of its
three clean-legal macro-heights.  Compare `InFlagpoleColumn3`: forbidding only
the decoded `z = 0` block would leave the east wrap live through a shadow. -/
def FlagpoleColumnOccupied3 {SimulatorTile : Type*} (scale : ℕ+)
    (column : ℤ)
    (assembly : Configuration (Geometry.Position 3) SimulatorTile) : Prop :=
  ∃ z : ℤ, -1 ≤ z ∧ z ≤ 1 ∧
    Blocks.OccupiedBlock scale assembly ![column + 1, 0, z]

/-- The monotone event used for least-index selection along a placement
run. -/
def CriticalEvent3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) : Prop :=
  BoxPortCritical3 scale column law assembly ∨
    FlagpoleColumnOccupied3 scale column assembly

/-- Ports survive further growth: adding tiles can neither vacate the region
cell nor destroy an existing positive bond. -/
theorem isBoxPort3_mono {PortState : Type*} {scale : ℕ+} {column : ℤ}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly 3 PortState}
    (hsub : Configuration.IsSubconfiguration small large)
    {sign : Geometry.AxisSign} {p : Geometry.Position 3}
    (hport : IsBoxPort3 scale column law small sign p) :
    IsBoxPort3 scale column law large sign p := by
  rcases hport with ⟨hbox, neighbor, hbond, hblock⟩
  exact ⟨hbox, neighbor, hbond.mono hsub, hblock⟩

/-- Once the two port families are positively connected inside the region,
irreversible tile growth cannot undo that event. -/
theorem BoxPortCritical3.mono {PortState : Type*} {scale : ℕ+} {column : ℤ}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly 3 PortState}
    (hsub : Configuration.IsSubconfiguration small large)
    (hcritical : BoxPortCritical3 scale column law small) :
    BoxPortCritical3 scale column law large := by
  rcases hcritical with ⟨northCell, southCell, hnorth, hsouth, hpath⟩
  refine ⟨northCell, southCell, isBoxPort3_mono hsub hnorth,
    isBoxPort3_mono hsub hsouth, ?_⟩
  apply Relation.ReflTransGen.mono
    (r := Geometry.RestrictedEdge (Bonded law small)
      (InCriticalBox3 scale column))
    (p := Geometry.RestrictedEdge (Bonded law large)
      (InCriticalBox3 scale column))
  · intro first second hedge
    exact ⟨hedge.1, hedge.2.1, hedge.2.2.mono hsub⟩
  · exact hpath

/-- Occupancy of the flagpole column is monotone shell by shell. -/
theorem FlagpoleColumnOccupied3.mono {SimulatorTile : Type*}
    {scale : ℕ+} {column : ℤ}
    {small large : Configuration (Geometry.Position 3) SimulatorTile}
    (hsub : Configuration.IsSubconfiguration small large)
    (hoccupied : FlagpoleColumnOccupied3 scale column small) :
    FlagpoleColumnOccupied3 scale column large := by
  obtain ⟨z, hzlower, hzupper, hocc⟩ := hoccupied
  exact ⟨z, hzlower, hzupper, Blocks.OccupiedBlock.mono hsub hocc⟩

/-- The selection event is monotone, so "first state at which it holds" is
well defined along a placement run. -/
theorem CriticalEvent3.mono {PortState : Type*} {scale : ℕ+} {column : ℤ}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly 3 PortState}
    (hsub : Configuration.IsSubconfiguration small large)
    (hcritical : CriticalEvent3 scale column law small) :
    CriticalEvent3 scale column law large := by
  rcases hcritical with hbox | hflagpole
  · exact Or.inl (BoxPortCritical3.mono hsub hbox)
  · exact Or.inr (FlagpoleColumnOccupied3.mono hsub hflagpole)

/-- A local separator is a component-constant two-colouring of the
positive-bond graph *restricted to the six-block region*, with every
north-attached cell on one shore and every south-attached cell on the other.
`bond_constant` says that no positive bond inside the region crosses the
colour boundary, so the colouring really separates the two shores.

The colouring is total on `Geometry.Position 3`; nothing is restricted to the
decoded slice.  The separator is a *certificate produced from graph
consistency*, not from any planar drawing — which is precisely why the
two-dimensional argument survives the change of dimension. -/
structure BoxSeparator3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) where
  color : Geometry.Position 3 → Bool
  bond_constant : ConstraintGraph.EdgeConstant
    (Geometry.RestrictedEdge (Bonded law assembly)
      (InCriticalBox3 scale column)) color
  north : ∀ ⦃p⦄, IsNorthPort3 scale column law assembly p → color p = false
  south : ∀ ⦃p⦄, IsSouthPort3 scale column law assembly p → color p = true

/-- Before the first region-complete critical event, the required local
separator exists.

This is pure component-graph logic, taken verbatim from the existing
dimension-generic machinery in `Tile.Negative.ConstraintGraph`, instantiated
at `α := Geometry.Position 3`: failure of `BoxPortCritical3` says exactly that
no component of the region-restricted positive-bond graph contains both a
north-attached and a south-attached cell, and
`ConstraintGraph.exists_certificate_iff` turns that consistency statement into
a colouring.  No second separator theory, and no three-dimensional geometric
separation argument, is needed or used. -/
theorem exists_boxSeparator3_of_not_boxPortCritical3
    {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState)
    (hnot : ¬BoxPortCritical3 scale column law assembly) :
    Nonempty (BoxSeparator3 scale column law assembly) := by
  let edge := Geometry.RestrictedEdge (Bonded law assembly)
    (InCriticalBox3 scale column)
  let north : Set (Geometry.Position 3) :=
    {p | IsNorthPort3 scale column law assembly p}
  let south : Set (Geometry.Position 3) :=
    {p | IsSouthPort3 scale column law assembly p}
  -- The region-restricted bond relation is symmetric, since bonding is.
  have hsymm : ∀ ⦃x y⦄, edge x y → edge y x := by
    intro x y hxy
    exact ⟨hxy.2.1, hxy.1, hxy.2.2.symm⟩
  -- Non-criticality is exactly graph consistency of the two forced sets.
  have hconsistent : ConstraintGraph.Consistent edge north south := by
    intro x hx y hy hpath
    exact hnot ⟨x, y, hx, hy, hpath⟩
  rcases (ConstraintGraph.exists_certificate_iff hsymm north south).mpr
      hconsistent with ⟨color, hconstant, hforcing⟩
  exact ⟨⟨color, hconstant, hforcing.1, hforcing.2⟩⟩

/-- A newly created *external* port bond incident to the fresh tile: some
region cell is bonded across the north or south macroblock face, and the fresh
tile is one of the two endpoints. -/
structure PortIncident3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (before : RawAssembly 3 PortState) (child : Geometry.Position 3)
    (tile : TileType 3 PortState) (sign : Geometry.AxisSign) where
  cell : Geometry.Position 3
  neighbor : Geometry.Position 3
  cell_in_box : InCriticalBox3 scale column cell
  bond_after : Bonded law (before.place child tile) cell neighbor
  neighbor_block : Blocks.blockIndex scale neighbor =
    Geometry.Position.translate ![0, sign.coefficient, 0]
      (Blocks.blockIndex scale cell)
  incident : cell = child ∨ neighbor = child

/-- A newly created *internal* region bond incident to the fresh tile: both
endpoints lie in the six-block region and the fresh tile is one of them. -/
structure InternalIncident3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (before : RawAssembly 3 PortState) (child : Geometry.Position 3)
    (tile : TileType 3 PortState) where
  first : Geometry.Position 3
  second : Geometry.Position 3
  first_in_box : InCriticalBox3 scale column first
  second_in_box : InCriticalBox3 scale column second
  bond_after : Bonded law (before.place child tile) first second
  incident : first = child ∨ second = child

/-- Exhaustive source of a first region-complete box event.

There are exactly three constructors in three dimensions as well: a single
placement can only make the region critical by creating a north-port bond, a
south-port bond, or an internal region bond.  There is deliberately **no**
`±z` port constructor: the six-block region is closed under a macro-height
step of one (a `±z` bond out of a block at height `z ∈ {-1,0,1}` either lands
at height `z' ∈ {-1,0,1}`, hence stays in the region and is `internal`, or
lands at `|z'| = 2`, a macroblock that the clean-map semantics of `plane2In3`
eliminates one layer up).  The port families therefore stay two-sided. -/
inductive BoxCriticalCause3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (before : RawAssembly 3 PortState) (child : Geometry.Position 3)
    (tile : TileType 3 PortState) : Type _ where
  | northPort : PortIncident3 scale column law before child tile .positive →
      BoxCriticalCause3 scale column law before child tile
  | southPort : PortIncident3 scale column law before child tile .negative →
      BoxCriticalCause3 scale column law before child tile
  | internal : InternalIncident3 scale column law before child tile →
      BoxCriticalCause3 scale column law before child tile

/-- The fresh tile of a port incidence lies in the eighteen-block collar.

This is the one proof with genuinely new three-dimensional content: when the
fresh tile is the *external* endpoint, its macroblock is the box cell's
macroblock shifted by one macro-row, so its collar witness must reuse the box
cell's own macro-height `z`.  A collar restricted to the decoded `z = 0` slice
would make this statement false — take the box cell in the keystone shadow
`![column, 0, 1]` and the neighbour in `![column, 1, 1]`. -/
theorem PortIncident3.child_inCriticalCollar3
    {PortState : Type*} {scale : ℕ+} {column : ℤ}
    {law : Model.InteractionLaw PortState}
    {before : RawAssembly 3 PortState} {child : Geometry.Position 3}
    {tile : TileType 3 PortState} {sign : Geometry.AxisSign}
    (incident : PortIncident3 scale column law before child tile sign) :
    InCriticalCollar3 scale column child := by
  rcases incident.incident with hcell | hneighbor
  · rw [← hcell]
    exact inCriticalBox3_implies_inCriticalCollar3 incident.cell_in_box
  · rw [← hneighbor]
    obtain ⟨z, hzlower, hzupper, hbox⟩ := incident.cell_in_box
    refine ⟨sign.coefficient, z, ?_, ?_, hzlower, hzupper, ?_⟩
    · cases sign <;> simp [Geometry.AxisSign.coefficient]
    · cases sign <;> simp [Geometry.AxisSign.coefficient]
    · rcases hbox with hwest | heast
      · left
        calc
          Blocks.blockIndex scale incident.neighbor =
              Geometry.Position.translate ![0, sign.coefficient, 0]
                (Blocks.blockIndex scale incident.cell) :=
            incident.neighbor_block
          _ = ![column - 1, sign.coefficient, z] := by
            rw [hwest]
            funext i
            fin_cases i <;> simp
      · right
        calc
          Blocks.blockIndex scale incident.neighbor =
              Geometry.Position.translate ![0, sign.coefficient, 0]
                (Blocks.blockIndex scale incident.cell) :=
            incident.neighbor_block
          _ = ![column, sign.coefficient, z] := by
            rw [heast]
            funext i
            fin_cases i <;> simp

/-- Whatever the cause, the fresh tile lies in the eighteen-block collar. -/
theorem BoxCriticalCause3.child_inCriticalCollar3
    {PortState : Type*} {scale : ℕ+} {column : ℤ}
    {law : Model.InteractionLaw PortState}
    {before : RawAssembly 3 PortState} {child : Geometry.Position 3}
    {tile : TileType 3 PortState}
    (cause : BoxCriticalCause3 scale column law before child tile) :
    InCriticalCollar3 scale column child := by
  cases cause with
  | northPort incident | southPort incident =>
      exact incident.child_inCriticalCollar3
  | internal incident =>
      rcases incident.incident with hfirst | hsecond
      · rw [← hfirst]
        exact inCriticalBox3_implies_inCriticalCollar3 incident.first_in_box
      · rw [← hsecond]
        exact inCriticalBox3_implies_inCriticalCollar3 incident.second_in_box

/-- A one-cell placement can create the first region-complete box connection
only by creating a north-port bond, a south-port bond, or an internal region
bond, and in each case the new bond is explicitly incident to the fresh cell.

The argument is graph-theoretic and dimension-free: if both external port
bonds already existed, then the whole connecting path must contain a bond that
did not exist before (otherwise the event predates the placement), and
`Geometry.reflTransGen_old_or_exceptional` extracts that bond.  Nothing here
enumerates lattice directions, so the four-direction/six-direction difference
between two and three dimensions costs nothing. -/
theorem exists_boxCriticalCause3_of_place
    {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (before : RawAssembly 3 PortState) (child : Geometry.Position 3)
    (tile : TileType 3 PortState)
    (hbefore : ¬BoxPortCritical3 scale column law before)
    (hafter : BoxPortCritical3 scale column law (before.place child tile)) :
    Nonempty (BoxCriticalCause3 scale column law before child tile) := by
  rcases hafter with ⟨northCell, southCell, hnorth, hsouth, hpath⟩
  rcases hnorth with ⟨hnorthBox, northNeighbor, hnorthBond, hnorthBlock⟩
  rcases hsouth with ⟨hsouthBox, southNeighbor, hsouthBond, hsouthBlock⟩
  rcases hnorthBond.place_old_or_incident with hnorthOld | hnorthIncident
  · rcases hsouthBond.place_old_or_incident with hsouthOld | hsouthIncident
    · -- Both port bonds are old, so the fresh cell must lie on the path.
      let oldEdge := Geometry.RestrictedEdge (Bonded law before)
        (InCriticalBox3 scale column)
      let newEdge := Geometry.RestrictedEdge
        (Bonded law (before.place child tile)) (InCriticalBox3 scale column)
      let exceptional : Geometry.Position 3 → Geometry.Position 3 → Prop :=
        fun first second =>
          InCriticalBox3 scale column first ∧
            InCriticalBox3 scale column second ∧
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

/-- Exact one-cell data at the first critical transition of a
three-dimensional simulator run.  The positive parent is recorded as part of
the data, so it genuinely predates the critical tile; it is never
reconstructed after the fact from a post-event path. -/
structure CriticalStepData3 {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+) (column : ℤ)
    (before : S.State) (placement : S.Placement)
    (enabled : S.CanAttach before placement.position placement.tile) where
  not_before : ¬CriticalEvent3 scale column S.glue.interactionLaw before.1
  critical_after : CriticalEvent3 scale column S.glue.interactionLaw
    (S.attachState before placement.position placement.tile enabled).1
  parent : Geometry.Position 3
  parent_mem : parent ∈ before.1.support
  parent_bond : Bonded S.glue.interactionLaw
    (S.attachState before placement.position placement.tile enabled).1
    parent placement.position

namespace CriticalStepData3

variable {Label : Type*} [DecidableEq Label] {S : System 3 Label}
  {scale : ℕ+} {column : ℤ} {before : S.State}
  {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}

/-- The successor state named by the stored enabled placement. -/
def after (_data : CriticalStepData3 S scale column before placement enabled) :
    S.State :=
  S.attachState before placement.position placement.tile enabled

/-- The critical placement really lands on an empty site. -/
theorem child_vacant
    (_data : CriticalStepData3 S scale column before placement enabled) :
    Configuration.Vacant before.1 placement.position :=
  enabled.2.1

/-- The stored positive parent is a different lattice site from the fresh
tile, because bonded cells are face-adjacent. -/
theorem parent_ne_child
    (data : CriticalStepData3 S scale column before placement enabled) :
    data.parent ≠ placement.position :=
  data.parent_bond.adjacent.ne

/-- If the stored critical successor realizes condition (1), then its fresh
tile has one of the three exhaustive bond incidences. -/
theorem boxCriticalCause3
    (data : CriticalStepData3 S scale column before placement enabled)
    (hbox : BoxPortCritical3 scale column S.glue.interactionLaw data.after.1) :
    Nonempty (BoxCriticalCause3 scale column S.glue.interactionLaw before.1
      placement.position placement.tile) := by
  have hnotBox :
      ¬BoxPortCritical3 scale column S.glue.interactionLaw before.1 :=
    fun hcritical => data.not_before (Or.inl hcritical)
  rw [after, S.attachState_val] at hbox
  exact exists_boxCriticalCause3_of_place scale column S.glue.interactionLaw
    before.1 placement.position placement.tile hnotBox hbox

/-- Three-dimensional `EastWrapSoleBreak`: if condition (2) is the first
critical event, the fresh tile itself lies in the flagpole macro-column, at
one of the three clean-legal macro-heights.  So that column is the unique
forced break in the otherwise potentially live east wrap.

As in two dimensions the fact is chronological — the previous state had that
particular shell empty — and is not inferred from any distance to the target.
Unlike two dimensions the conclusion is a whole macro-column rather than a
single macroblock, because the event now fires shell by shell. -/
theorem eastWrapSoleBreak3
    (data : CriticalStepData3 S scale column before placement enabled)
    (hflagpole : FlagpoleColumnOccupied3 scale column data.after.1) :
    InFlagpoleColumn3 scale column placement.position := by
  obtain ⟨z, hzlower, hzupper, hocc⟩ := hflagpole
  have hnotFlagpole :
      ¬Blocks.OccupiedBlock scale before.1 ![column + 1, 0, z] :=
    fun hoccupied => data.not_before (Or.inr ⟨z, hzlower, hzupper, hoccupied⟩)
  rw [after, S.attachState_val] at hocc
  exact ⟨z, hzlower, hzupper,
    Blocks.OccupiedBlock.blockIndex_of_place_of_not_occupied hocc
      hnotFlagpole⟩

/-- The fresh tile of either first event lies in the complete finite replay
region: the eighteen-block collar or the three-block flagpole column.  This is
the event taxonomy consumed by the two-directional freshness argument. -/
theorem child_inCriticalReplayRegion3
    (data : CriticalStepData3 S scale column before placement enabled) :
    InCriticalReplayRegion3 scale column placement.position := by
  rcases data.critical_after with hbox | hflagpole
  · rcases data.boxCriticalCause3 hbox with ⟨cause⟩
    exact Or.inl cause.child_inCriticalCollar3
  · exact Or.inr (data.eastWrapSoleBreak3 hflagpole)

end CriticalStepData3

/-- Package the chronological fragments on both sides of the first critical
transition of a three-dimensional simulator run. -/
structure FirstCriticalRunData3 {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+) (column : ℤ) where
  final : S.State
  leading : List S.Placement
  trailing : List S.Placement
  before : S.State
  placement : S.Placement
  enabled : S.CanAttach before placement.position placement.tile
  step : CriticalStepData3 S scale column before placement enabled
  leading_run : S.PlacementRun S.seedState leading before
  trailing_run : S.PlacementRun step.after trailing final

/-- Temperature one turns the enabled critical placement into a stored *old*
positive predecessor: at temperature one a single face already carries the
whole attachment strength, so one specific already-placed neighbour bonds the
fresh tile.

The lattice direction supplied by `enabledAt_one_iff` is used abstractly and
never case-split, so this proof is insensitive to the number of lattice
directions; it reads the same for three dimensions as for two. -/
theorem exists_criticalStepData3_of_enabled
    {Label : Type*} [DecidableEq Label] (S : System 3 Label)
    (htemperature : S.TemperatureOne) (scale : ℕ+) (column : ℤ)
    (before : S.State) (placement : S.Placement)
    (enabled : S.CanAttach before placement.position placement.tile)
    (hbefore : ¬CriticalEvent3 scale column S.glue.interactionLaw before.1)
    (hafter : CriticalEvent3 scale column S.glue.interactionLaw
      (S.attachState before placement.position placement.tile enabled).1) :
    Nonempty (CriticalStepData3 S scale column before placement enabled) := by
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

The returned equality `data.final = finish` is not bookkeeping decoration:
later arguments know facts about the supplied final state (for example its
decoded Figure-4 shape).  Recording that the packaged trailing run ends at
exactly that state prevents those facts from being lost when the first
critical transition is selected. -/
theorem firstCriticalRunData3_of_placementRun
    {Label : Type*} [DecidableEq Label] (S : System 3 Label)
    (htemperature : S.TemperatureOne) (scale : ℕ+) (column : ℤ)
    {placements : List S.Placement} {finish : S.State}
    (run : S.PlacementRun S.seedState placements finish)
    (hseed : ¬CriticalEvent3 scale column S.glue.interactionLaw S.seed)
    (hfinish : CriticalEvent3 scale column S.glue.interactionLaw finish.1) :
    ∃ data : FirstCriticalRunData3 S scale column, data.final = finish := by
  let P : S.State → Prop := fun state =>
    CriticalEvent3 scale column S.glue.interactionLaw state.1
  rcases run.exists_first_transition S P hseed hfinish with
    ⟨leading, placement, trailing, before, enabled, _hsplit,
      hleading, hbefore, hafter, htrailing⟩
  rcases exists_criticalStepData3_of_enabled S htemperature scale column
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

/-!
## Coordinate normal forms of the region

The two statements below are the export surface used by the three-dimensional
double window: one gives the region in the inequality form that `omega` can
consume, the other expands it into the explicit six macroblocks needed when
the region is realized as a finite macroblock patch.
-/

/-- Coordinate form of the six-block region: the macro-column is `column - 1`
or `column`, the macro-row is `0`, and the macro-height is one of the three
clean-legal shells. -/
theorem inCriticalBox3_iff_coords (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) :
    InCriticalBox3 scale column p ↔
      (Blocks.blockIndex scale p 0 = column - 1 ∨
          Blocks.blockIndex scale p 0 = column) ∧
        Blocks.blockIndex scale p 1 = 0 ∧
          -1 ≤ Blocks.blockIndex scale p 2 ∧
            Blocks.blockIndex scale p 2 ≤ 1 := by
  constructor
  · rintro ⟨z, hzlower, hzupper, hwest | heast⟩
    · refine ⟨Or.inl ?_, ?_, ?_, ?_⟩ <;> rw [hwest] <;> simp <;> omega
    · refine ⟨Or.inr ?_, ?_, ?_, ?_⟩ <;> rw [heast] <;> simp <;> omega
  · rintro ⟨hx, hy, hzlower, hzupper⟩
    refine ⟨Blocks.blockIndex scale p 2, hzlower, hzupper, ?_⟩
    rcases hx with hx | hx
    · left
      funext i
      fin_cases i <;> simp [hx, hy]
    · right
      funext i
      fin_cases i <;> simp [hx, hy]

/-- Explicit six-fold disjunction: the repaired region really is the six
macroblocks `{column - 1, column} × {0} × {-1, 0, 1}`.  This is the form a
finite macroblock patch (`Finset` of macroblock indices) is built from. -/
theorem inCriticalBox3_iff_six (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) :
    InCriticalBox3 scale column p ↔
      Blocks.blockIndex scale p = ![column - 1, 0, -1] ∨
      Blocks.blockIndex scale p = ![column - 1, 0, 0] ∨
      Blocks.blockIndex scale p = ![column - 1, 0, 1] ∨
      Blocks.blockIndex scale p = ![column, 0, -1] ∨
      Blocks.blockIndex scale p = ![column, 0, 0] ∨
      Blocks.blockIndex scale p = ![column, 0, 1] := by
  constructor
  · rintro ⟨z, hzlower, hzupper, hcase⟩
    have hz : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases hz with rfl | rfl | rfl <;> rcases hcase with h | h <;> tauto
  · rintro (h | h | h | h | h | h)
    · exact ⟨-1, by omega, by omega, Or.inl h⟩
    · exact ⟨0, by omega, by omega, Or.inl h⟩
    · exact ⟨1, by omega, by omega, Or.inl h⟩
    · exact ⟨-1, by omega, by omega, Or.inr h⟩
    · exact ⟨0, by omega, by omega, Or.inr h⟩
    · exact ⟨1, by omega, by omega, Or.inr h⟩

/-- Coordinate form of the eighteen-block collar. -/
theorem inCriticalCollar3_iff_coords (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) :
    InCriticalCollar3 scale column p ↔
      (Blocks.blockIndex scale p 0 = column - 1 ∨
          Blocks.blockIndex scale p 0 = column) ∧
        (-1 ≤ Blocks.blockIndex scale p 1 ∧
            Blocks.blockIndex scale p 1 ≤ 1) ∧
          -1 ≤ Blocks.blockIndex scale p 2 ∧
            Blocks.blockIndex scale p 2 ≤ 1 := by
  constructor
  · rintro ⟨y, z, hylower, hyupper, hzlower, hzupper, hwest | heast⟩
    · refine ⟨Or.inl ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [hwest] <;> simp <;> omega
    · refine ⟨Or.inr ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [heast] <;> simp <;> omega
  · rintro ⟨hx, ⟨hylower, hyupper⟩, hzlower, hzupper⟩
    refine ⟨Blocks.blockIndex scale p 1, Blocks.blockIndex scale p 2,
      hylower, hyupper, hzlower, hzupper, ?_⟩
    rcases hx with hx | hx
    · left
      funext i
      fin_cases i <;> simp [hx]
    · right
      funext i
      fin_cases i <;> simp [hx]

/-- Coordinate form of the three-block flagpole column. -/
theorem inFlagpoleColumn3_iff_coords (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) :
    InFlagpoleColumn3 scale column p ↔
      Blocks.blockIndex scale p 0 = column + 1 ∧
        Blocks.blockIndex scale p 1 = 0 ∧
          -1 ≤ Blocks.blockIndex scale p 2 ∧
            Blocks.blockIndex scale p 2 ≤ 1 := by
  constructor
  · rintro ⟨z, hzlower, hzupper, hflagpole⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hflagpole] <;> simp <;> omega
  · rintro ⟨hx, hy, hzlower, hzupper⟩
    refine ⟨Blocks.blockIndex scale p 2, hzlower, hzupper, ?_⟩
    funext i
    fin_cases i <;> simp [hx, hy]

end ThreeD
end Negative
end Tile
