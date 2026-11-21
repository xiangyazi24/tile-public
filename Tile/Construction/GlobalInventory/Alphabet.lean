/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.BitReaderChain.Alphabet
import Tile.Gadgets.Primitives.SharedGatewaySelector.Alphabet
import Tile.Construction.ReturnReadback.Physics
import Mathlib.Tactic.DeriveFintype

/-!
# Global physical glue alphabet for the first Section 4 inventory

The local reader, selector, and return/readback developments use unrelated
glue carriers.  Equal constructor spellings in two local carriers are not a
physical seam.  This file embeds all three carriers into one fixed finite
alphabet and identifies only the two handoffs already certified by the
reader/collector geometry: `OD` to the down collector and `OU` to the up
collector.

The construction is a certified physical integration layer, not a
transcription of a tile table from Meunier et al.  Section 4 supplies diagrams
and role descriptions but no complete global glue table.  Candidate sets,
reachability, and simulation are deliberately downstream of this file.
-/

namespace Tile.Construction.GlobalInventory

open Tile.ATAM

/-! ## 1. The explicit seam whitelist -/

set_option backward.isDefEq.respectTransparency false in
/-- The only cross-role glue identifications certified at this stage.

Both seams live inside the reader-chain fragment: the branch output and its
collector use one physical identity.  No selector or return/readback glue is
identified merely because it has a similar purpose or name. -/
inductive Seam where
  | readDown
  | readUp
  deriving DecidableEq, Fintype, Repr

set_option backward.isDefEq.respectTransparency false in
/-- Reader glues that remain private after removing the two collector seams.
The constructors mirror the local reader alphabet except for `OD` and `OU`. -/
inductive ReaderPrivateGlue where
  | U | D | SEL | C0 | K0 | C1 | K1 | E | OE
  deriving DecidableEq, Fintype, Repr

set_option backward.isDefEq.respectTransparency false in
/-- Every selector glue is private in the first global inventory.  In
particular, the selector's `E` and `OE` are distinct from the identically named
reader glues. -/
inductive SelectorPrivateGlue where
  | G | B0 | B1 | O0 | O1 | E | OE
  deriving DecidableEq, Fintype, Repr

/-- One finite physical glue carrier for the currently implemented Section 4
fragments.

The four constructors are disjoint by construction.  Return/readback glues
already carry their macrotile side in `OrientedGlue`; retaining that whole
finite carrier prevents equal return-wire names on different sides from
interacting. -/
inductive GlobalGlue where
  | seam : Seam → GlobalGlue
  | reader : ReaderPrivateGlue → GlobalGlue
  | selector : SelectorPrivateGlue → GlobalGlue
  | readback : Tile.Construction.ReturnReadback.OrientedGlue → GlobalGlue
  deriving DecidableEq, Fintype, Repr

/-! ## 2. Local-to-global injections -/

/-- Embed a reader glue, turning precisely `OD` and `OU` into the two named
collector seams and keeping every other reader identity private. -/
def embedReaderGlue : Gadgets.BitReader.Glue → GlobalGlue
  | .U => .reader .U
  | .D => .reader .D
  | .OU => .seam .readUp
  | .OD => .seam .readDown
  | .SEL => .reader .SEL
  | .C0 => .reader .C0
  | .K0 => .reader .K0
  | .C1 => .reader .C1
  | .K1 => .reader .K1
  | .E => .reader .E
  | .OE => .reader .OE

/-- Embed every selector identity into the selector-private summand. -/
def embedSelectorGlue : Gadgets.SharedGatewaySelector.Glue → GlobalGlue
  | .G => .selector .G
  | .B0 => .selector .B0
  | .B1 => .selector .B1
  | .O0 => .selector .O0
  | .O1 => .selector .O1
  | .E => .selector .E
  | .OE => .selector .OE

/-- Embed an oriented return/readback identity without changing either its
side tag or its protocol glue. -/
def embedReadbackGlue : Tile.Construction.ReturnReadback.OrientedGlue → GlobalGlue :=
  GlobalGlue.readback

/-- No two reader identities collapse under the seam/private split. -/
theorem embedReaderGlue_injective : Function.Injective embedReaderGlue := by
  intro a b h
  cases a <;> cases b <;> simp_all [embedReaderGlue]

/-- The selector-private embedding is injective. -/
theorem embedSelectorGlue_injective : Function.Injective embedSelectorGlue := by
  intro a b h
  cases a <;> cases b <;> simp_all [embedSelectorGlue]

/-- The return/readback summand embedding is injective. -/
theorem embedReadbackGlue_injective : Function.Injective embedReadbackGlue := by
  intro a b h
  exact GlobalGlue.readback.inj h

/-- Equality of embedded reader labels reflects equality of their local
identities, including the two labels represented by named seams. -/
@[simp]
theorem embedReaderGlue_eq_iff (a b : Gadgets.BitReader.Glue) :
    embedReaderGlue a = embedReaderGlue b ↔ a = b :=
  embedReaderGlue_injective.eq_iff

/-- Equality of selector-private global labels is exactly equality in the
local selector alphabet. -/
@[simp]
theorem embedSelectorGlue_eq_iff
    (a b : Gadgets.SharedGatewaySelector.Glue) :
    embedSelectorGlue a = embedSelectorGlue b ↔ a = b :=
  embedSelectorGlue_injective.eq_iff

/-- The readback summand preserves and reflects equality of oriented protocol
glues. -/
@[simp]
theorem embedReadbackGlue_eq_iff (a b : Tile.Construction.ReturnReadback.OrientedGlue) :
    embedReadbackGlue a = embedReadbackGlue b ↔ a = b :=
  embedReadbackGlue_injective.eq_iff

/-! ## 3. Exact seam preimages and cross-fragment separation -/

/-- A local reader glue maps to the down seam exactly when it is `OD`. -/
@[simp]
theorem embedReaderGlue_eq_readDown_iff (glue : Gadgets.BitReader.Glue) :
    embedReaderGlue glue = .seam .readDown ↔ glue = .OD := by
  cases glue <;> simp [embedReaderGlue]

/-- A local reader glue maps to the up seam exactly when it is `OU`. -/
@[simp]
theorem embedReaderGlue_eq_readUp_iff (glue : Gadgets.BitReader.Glue) :
    embedReaderGlue glue = .seam .readUp ↔ glue = .OU := by
  cases glue <;> simp [embedReaderGlue]

/-- Selector labels never enter the reader/collector seam summand. -/
theorem embedSelectorGlue_ne_seam
    (glue : Gadgets.SharedGatewaySelector.Glue) (seam : Seam) :
    embedSelectorGlue glue ≠ .seam seam := by
  cases glue <;> cases seam <;> simp [embedSelectorGlue]

/-- Return/readback labels never enter the reader/collector seam summand. -/
theorem embedReadbackGlue_ne_seam
    (glue : Tile.Construction.ReturnReadback.OrientedGlue) (seam : Seam) :
    embedReadbackGlue glue ≠ .seam seam := by
  simp [embedReadbackGlue]

/-- A reader label and a selector label are always different globally,
including the two pairs locally spelled `E` and `OE`. -/
theorem embedReaderGlue_ne_embedSelectorGlue
    (reader : Gadgets.BitReader.Glue)
    (selector : Gadgets.SharedGatewaySelector.Glue) :
    embedReaderGlue reader ≠ embedSelectorGlue selector := by
  cases reader <;> cases selector <;>
    simp [embedReaderGlue, embedSelectorGlue]

/-- A reader label and an oriented return/readback label are always different
in the current whitelist. -/
theorem embedReaderGlue_ne_embedReadbackGlue
    (reader : Gadgets.BitReader.Glue)
    (readback : Tile.Construction.ReturnReadback.OrientedGlue) :
    embedReaderGlue reader ≠ embedReadbackGlue readback := by
  cases reader <;> simp [embedReaderGlue, embedReadbackGlue]

/-- A selector label and an oriented return/readback label are always
different in the current whitelist. -/
theorem embedSelectorGlue_ne_embedReadbackGlue
    (selector : Gadgets.SharedGatewaySelector.Glue)
    (readback : Tile.Construction.ReturnReadback.OrientedGlue) :
    embedSelectorGlue selector ≠ embedReadbackGlue readback := by
  cases selector <;> simp [embedSelectorGlue, embedReadbackGlue]

/-! ## 4. Strength-one physics and preservation of local bonds -/

/-- All global identities have strength one, agreeing with every local glue
law.  Temperature belongs to a downstream `System` and is not asserted by
this alphabet-level definition. -/
def physics : GluePhysics GlobalGlue where
  strength := fun _ => 1

/-- Every admitted global glue contributes one unit of strength, matching the
three local temperature-one physics tables. -/
@[simp]
theorem physics_strength (glue : GlobalGlue) : physics.strength glue = 1 := rfl

/-- Mapping ports through an injective strength-preserving glue map preserves
the standard aTAM bond value.  The proof separates the blank, equal-label, and
mismatched-label cases; injectivity is exactly what prevents the last case
from becoming a new bond. -/
theorem bond_map_of_injective
    {LocalGlue : Type*} [DecidableEq LocalGlue]
    (localPhysics : GluePhysics LocalGlue)
    (embed : LocalGlue → GlobalGlue)
    (hinjective : Function.Injective embed)
    (hstrength : ∀ glue, physics.strength (embed glue) =
      localPhysics.strength glue)
    (first second : GluePort LocalGlue) :
    physics.bond (first.map embed) (second.map embed) =
      localPhysics.bond first second := by
  cases first with
  | none => simp
  | some firstGlue =>
      cases second with
      | none => simp
      | some secondGlue =>
          by_cases h : firstGlue = secondGlue
          · subst secondGlue
            simpa [GluePhysics.bond] using (hstrength firstGlue)
          · have hembed : embed firstGlue ≠ embed secondGlue :=
              fun heq => h (hinjective heq)
            simp [GluePhysics.bond, h, hembed]

/-- Reader port interactions are unchanged by the global embedding. -/
theorem reader_bond_preserved
    (first second : GluePort Gadgets.BitReader.Glue) :
    physics.bond (first.map embedReaderGlue) (second.map embedReaderGlue) =
      Gadgets.BitReader.gluePhysics.bond first second := by
  apply bond_map_of_injective Gadgets.BitReader.gluePhysics embedReaderGlue
    embedReaderGlue_injective
  intro glue
  rfl

/-- Selector port interactions are unchanged by the global embedding. -/
theorem selector_bond_preserved
    (first second : GluePort Gadgets.SharedGatewaySelector.Glue) :
    physics.bond (first.map embedSelectorGlue) (second.map embedSelectorGlue) =
      Gadgets.SharedGatewaySelector.gluePhysics.bond first second := by
  apply bond_map_of_injective Gadgets.SharedGatewaySelector.gluePhysics
    embedSelectorGlue embedSelectorGlue_injective
  intro glue
  rfl

/-- Return/readback port interactions are unchanged by the global embedding. -/
theorem readback_bond_preserved
    (first second : GluePort Tile.Construction.ReturnReadback.OrientedGlue) :
    physics.bond (first.map embedReadbackGlue) (second.map embedReadbackGlue) =
      Tile.Construction.ReturnReadback.physics.bond first second := by
  apply bond_map_of_injective Tile.Construction.ReturnReadback.physics embedReadbackGlue
    embedReadbackGlue_injective
  intro glue
  rfl

/-- The current global alphabet has 98 identities: two shared reader seams,
nine reader-private labels, seven selector-private labels, and eighty
side-oriented return/readback labels. -/
theorem card_globalGlue : Fintype.card GlobalGlue = 98 := by decide

end Tile.Construction.GlobalInventory
