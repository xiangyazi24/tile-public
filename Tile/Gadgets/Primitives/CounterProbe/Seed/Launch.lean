/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.Seed.Vacancy

@[expose] public section


/-!
# The counter probe as a temperature-one system, and how it attaches

This module packages the launch layer of the previous four modules as a genuine
`ATAM.System` at temperature one over the fixed finite inventory, and then
proves the two elimination/introduction rules every candidate theorem of this
development consumes.

## Why an `iff` for `CanAttach`, and not an example

At temperature one an attachment is *vacancy plus one matching face*
(`enabledAt_one_iff`). `canAttach_iff` is that statement transported to this
system, and `canAttach_elim` is its usable form: an attachment exhibits a role
whose tile is the attaching tile, a direction, the tile already occupying the
neighbouring cell in that direction, and one glue label carried by both facing
faces. Every "exactly these candidates" theorem downstream is proved by running
`canAttach_elim` and then classifying the neighbour, so no candidate statement
is ever decided by a finite truth table.

## The one face of the seed that points into vacuum

`seed_face_vacuum` is the dynamic form of `Sites.port_positive_occupied`: in any
state that still contains the seed, a positive seed face can point at a vacant
cell **only** if it is the start tile's east face, and that cell is then hub
zero. This is what makes the initial candidate set a single pair rather than
merely nonempty, and it is used again at every later stage to rule out a second
growth front inside the launch layer.

**Certified reimplementation, not a transcription.** Meunier et al. §4.2.3 gives
no seed and no attachment table; everything here stands on its own proofs.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Seed

open Tile.ATAM
open Tile.Gadgets.CounterProbe.Inventory

/-! ## 1. The system -/

/-- **The counter probe's tile assembly system**, for an arbitrary admissible
layout: the fixed finite inventory of `Inventory.tileSet`, the strength-one glue
physics, the occupancy seed of `Seed.Assembly`, and temperature one. Nothing
about the system depends on the initial value except through the seed's own
bump/guard occupancy. -/
noncomputable def system (L : Layout.Data) : System 3 Glue where
  glue := physics
  tileSet := tileSet
  seed := rawSeed L
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := rawSeed_finite L
  seed_isAssembly := rawSeed_isAssembly L
  seed_usesOnly := rawSeed_usesOnly L
  seed_stable := rawSeed_stable L

/-- The system is at temperature one, so no attachment of this development is
cooperative. -/
theorem system_temperatureOne (L : Layout.Data) : (system L).TemperatureOne := rfl

/-- The system's temperature is the numeral one. -/
@[simp] theorem system_temperature (L : Layout.Data) :
    (system L).temperature = 1 := rfl

/-- The system's inventory is exactly the fixed finite tile set. -/
@[simp] theorem system_tileSet (L : Layout.Data) :
    (system L).tileSet = tileSet := rfl

/-- The system's glue physics is the strength-one physics of the inventory. -/
@[simp] theorem system_glue (L : Layout.Data) : (system L).glue = physics := rfl

/-- The system's seed is the occupancy launch layer. -/
@[simp] theorem system_seed (L : Layout.Data) : (system L).seed = rawSeed L := rfl

/-- The seed state's underlying assembly is the launch layer. -/
@[simp] theorem seedState_val (L : Layout.Data) :
    ((system L).seedState).1 = rawSeed L := rfl

/-! ## 2. Attachment is vacancy plus one matching face

The whole content of temperature one, specialised to this alphabet. -/

/-- One direction's contribution to a candidate placement, when that neighbour
is occupied: the glue interaction of the candidate's face with the neighbour's
facing face. -/
theorem contribution_some {a : RawAssembly 3 (GluePort Glue)}
    {p : Tile.Geometry.Position 3} {t u : TileType 3 (GluePort Glue)}
    {d : Tile.Geometry.Direction 3}
    (hu : a (Tile.Geometry.Position.translate d.step p) = some u) :
    contribution physics.interactionLaw a p t d =
      physics.bond (t d) (u d.opposite) := by
  rw [contribution, hu]
  rfl

/-- One direction's contribution to a candidate placement, when that neighbour
is absent: nothing. -/
theorem contribution_none {a : RawAssembly 3 (GluePort Glue)}
    {p : Tile.Geometry.Position 3} {t : TileType 3 (GluePort Glue)}
    {d : Tile.Geometry.Direction 3}
    (hu : a (Tile.Geometry.Position.translate d.step p) = none) :
    contribution physics.interactionLaw a p t d = 0 := by
  rw [contribution, hu]

/-- **The attachment law of this system.** A tile attaches at a cell exactly
when it belongs to the inventory, the cell is vacant, and some neighbouring cell
is occupied by a tile whose facing face interacts positively with it. Both
directions are proved from `EnabledAt`; nothing is postulated. -/
theorem canAttach_iff (L : Layout.Data) (st : (system L).State)
    (p : Tile.Geometry.Position 3) (t : TileType 3 (GluePort Glue)) :
    (system L).CanAttach st p t ↔
      t ∈ tileSet ∧ st.1 p = none ∧
        ∃ (d : Tile.Geometry.Direction 3) (u : TileType 3 (GluePort Glue)),
          st.1 (Tile.Geometry.Position.translate d.step p) = some u ∧
            0 < physics.bond (t d) (u d.opposite) := by
  constructor
  · rintro ⟨htile, henabled⟩
    obtain ⟨hvac, d, hside⟩ :=
      (enabledAt_one_iff physics.interactionLaw st.1 p t).mp henabled
    refine ⟨htile, hvac, d, ?_⟩
    rw [SupportingSide] at hside
    cases hu : st.1 (Tile.Geometry.Position.translate d.step p) with
    | none => rw [contribution_none hu] at hside; exact absurd hside (by simp)
    | some u => rw [contribution_some hu] at hside; exact ⟨u, rfl, hside⟩
  · rintro ⟨htile, hvac, d, u, hu, hbond⟩
    refine ⟨htile, (enabledAt_one_iff physics.interactionLaw st.1 p t).mpr
      ⟨hvac, d, ?_⟩⟩
    rw [SupportingSide, contribution_some hu]
    exact hbond

/-- **Elimination form of an attachment.** Every attachment in this system
exhibits: a role whose tile is the attaching tile, a face direction, the tile
that already occupies the neighbouring cell along that face, and one glue label
carried by both of the two facing faces. This is the form every exact candidate
theorem below starts from. -/
theorem canAttach_elim (L : Layout.Data) {st : (system L).State}
    {p : Tile.Geometry.Position 3} {t : TileType 3 (GluePort Glue)}
    (h : (system L).CanAttach st p t) :
    ∃ (r : Role) (d : Tile.Geometry.Direction 3) (u : TileType 3 (GluePort Glue))
      (g : Glue), roleTile r = t ∧ st.1 p = none ∧
        st.1 (Tile.Geometry.Position.translate d.step p) = some u ∧
        port r d = some g ∧ u d.opposite = some g := by
  obtain ⟨htile, hvac, d, u, hu, hbond⟩ := (canAttach_iff L st p t).mp h
  obtain ⟨r, hr⟩ := exists_role_of_mem_tileSet htile
  obtain ⟨g, hg, hg'⟩ := (bond_pos_iff _ _).mp hbond
  exact ⟨r, d, u, g, hr, hvac, hu, by rw [← hr] at hg; exact hg, hg'⟩

/-- **Introduction form of an attachment.** A role attaches at a vacant cell as
soon as one neighbouring cell is occupied by a tile whose facing face carries
the same label. -/
theorem canAttach_intro (L : Layout.Data) {st : (system L).State}
    {p : Tile.Geometry.Position 3} (r : Role) (d : Tile.Geometry.Direction 3)
    {u : TileType 3 (GluePort Glue)} {g : Glue} (hvac : st.1 p = none)
    (hu : st.1 (Tile.Geometry.Position.translate d.step p) = some u)
    (h1 : port r d = some g) (h2 : u d.opposite = some g) :
    (system L).CanAttach st p (roleTile r) := by
  refine (canAttach_iff L st p (roleTile r)).mpr
    ⟨roleTile_mem_tileSet r, hvac, d, u, hu, ?_⟩
  rw [roleTile_apply, h1, h2, GluePhysics.bond_same]
  exact Nat.zero_lt_one

/-! ## 3. Growth preserves the launch layer

Every state reachable from the seed still contains the seed, so the occupancy
facts of `Seed.Vacancy` remain available at every later stage. -/

/-- **The seed survives every finite production.** aTAM growth is immutable, so
a state produced from the seed state extends the launch layer pointwise. -/
theorem finiteProduces_subconfiguration (L : Layout.Data)
    {st : (system L).State}
    (h : (system L).FiniteProduces (system L).seedState st) :
    Configuration.IsSubconfiguration (rawSeed L) st.1 := by
  change Relation.ReflTransGen (system L).OneStep (system L).seedState st at h
  induction h with
  | refl => exact Configuration.isSubconfiguration_refl _
  | @tail middle finish _ hstep ih =>
      exact ih.trans (System.OneStep.isSubconfiguration _ hstep)

/-! ## 4. The launch layer's only face into vacuum

The dynamic form of `Sites.port_positive_occupied`. -/

/-- **The seed points at exactly one vacant cell, for ever.** In any state whose
assembly still contains the launch layer, a positive face of a seed cell can
point at a vacant cell only if it is the start tile's east face; that face
carries the fixed initial borrow, and the cell it points at is hub zero.

This is the theorem that turns "some tile might attach somewhere on the seed"
into "no tile attaches on the seed at all, once hub zero is occupied". -/
theorem seed_face_vacuum (L : Layout.Data)
    {asm : RawAssembly 3 (GluePort Glue)}
    (hsub : Configuration.IsSubconfiguration (rawSeed L) asm)
    {q : Tile.Geometry.Position 3} {u : TileType 3 (GluePort Glue)}
    (hq : rawSeed L q = some u) {d : Tile.Geometry.Direction 3} {g : Glue}
    (hd : u d = some g)
    (hvac : asm (Tile.Geometry.Position.translate d.step q) = none) :
    q = sitePos L .start ∧ d = east ∧ g = .borrow true ∧
      Tile.Geometry.Position.translate d.step q = hubCell L 0 := by
  -- The occupied cell is a site of the layout, and its tile is that site's role.
  have hne : rawSeed L q ≠ none := by rw [hq]; exact Option.some_ne_none _
  obtain ⟨s, hs, rfl⟩ := (rawSeed_ne_none_iff L q).mp hne
  rw [rawSeed_sitePos hs] at hq
  have hport : port (role L s) d = some g := by
    rw [← Option.some.inj hq] at hd
    exact hd
  -- Every other positive face of the seed points at another seed cell, which
  -- the state still occupies; that contradicts vacancy.
  by_cases hstart : s = .start ∧ d = east
  · obtain ⟨rfl, rfl⟩ := hstart
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [port_start_east L] at hport
      exact (Option.some.inj hport).symm
    · rw [hubCell_zero_eq_translate]
  · exfalso
    obtain ⟨t, ht, htpos⟩ := port_positive_occupied hs hport hstart
    have hocc : rawSeed L (Tile.Geometry.Position.translate d.step (sitePos L s)) =
        some (roleTile (role L t)) := by
      have hpos : sitePos L t =
          Tile.Geometry.Position.translate d.step (sitePos L s) := by
        rw [sitePos, sitePos, htpos, Frame.frameEmbed_translate]
      rw [← hpos, rawSeed_sitePos ht]
    rw [hsub _ _ hocc] at hvac
    exact absurd hvac (Option.some_ne_none _)

end Seed
end CounterProbe
end Gadgets
end Tile
