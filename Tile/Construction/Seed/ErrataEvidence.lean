/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.CanonicalPlan
import Tile.Gadgets.Primitives.SharedGatewaySelector.Capstones
import Tile.Construction.Encoding.BindingMatrix
import Tile.Construction.Encoding.SideList
import Tile.Construction.Encoding.SourceLayout
import Tile.Construction.GlobalInventory.Roles
import Tile.Construction.Orientation
import Tile.Construction.Seed.Alphabet
import Tile.Construction.Seed.LayerDiscipline
import Tile.Construction.Seed.OrientedProbeLedger
import Tile.Construction.Seed.ReadWriteBit
import Tile.Construction.Seed.ReadWriteWord
import Tile.Construction.Seed.ReadWriteWordFixture
import Tile.Construction.Seed.ReadWriteWordInventory
import Tile.Construction.ReturnReadback.Atlas
import Tile.Construction.ReturnReadback.Physics
import Tile.Construction.ReturnReadback.Protocol
import Tile.Simulation.IntrinsicCompiler
import Tile.Construction.Seed.DeadGlueSideCriterion
import Tile.Construction.Seed.C7CommitmentFreshness

/-! Evidence cited by docs/errata/section4-source-atoms.md.

These imports retain local fixtures and interfaces. They do not upgrade the
paper's source-gap or source-underdetermined claims to completed constructions.
-/
