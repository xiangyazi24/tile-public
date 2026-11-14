/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.CanonicalPlan
import Tile.Gadgets.Primitives.SharedGatewaySelector.Capstones
import Tile.Section4.Encoding.BindingMatrix
import Tile.Section4.Encoding.SideList
import Tile.Section4.Encoding.SourceLayout
import Tile.Section4.GlobalInventory.Roles
import Tile.Section4.Orientation
import Tile.Section4.Paper.Alphabet
import Tile.Section4.Paper.LayerDiscipline
import Tile.Section4.Paper.OrientedProbeLedger
import Tile.Section4.Paper.ReadWriteBit
import Tile.Section4.Paper.ReadWriteWord
import Tile.Section4.Paper.ReadWriteWordFixture
import Tile.Section4.Paper.ReadWriteWordInventory
import Tile.Section4.ReturnReadback.Atlas
import Tile.Section4.ReturnReadback.Physics
import Tile.Section4.ReturnReadback.Protocol
import Tile.Simulation.IntrinsicCompiler
import Tile.Section4.Paper.DeadGlueSideCriterion
import Tile.Section4.Paper.C7CommitmentFreshness

/-! Evidence cited by docs/errata/section4-source-atoms.md.

These imports retain local fixtures and interfaces. They do not upgrade the
paper's source-gap or source-underdetermined claims to completed constructions.
-/
