/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.System

@[expose] public section


/-!
# Every tile of a seed has a partner in the stock

A recurring temptation, when a construction needs a distinguished tile to be
unforgeable, is to ask the tile set for a census of the form

> no stocked tile positively bonds to this one.

That statement is not merely hard.  It is **false** for any tile occurring in a
seed that has a second tile in it, and the reason is the seed's own stability:
the cut isolating the tile's cell is nontrivial, so at temperature at least one
it carries a positively bonded crossing face, and the tile across that face is
stocked.  A distinguished tile bonded into a connected seed therefore always has
a stocked partner, and a census refusing all partners is refuted before any
dynamics is considered.

The file proves that, and keeps it as a permanent guard.  What a construction
should ask for instead is one of the statements this does *not* refute: that the
partner's matching face is never **exposed** in a producible state, that the
receiving cell is never **vacant**, or that the geometry keeps the pair apart.
Those are about occurrences, not about the inventory.

The cut argument is stated at the level of an arbitrary window, so the same
refutation covers every *modularity* census as well: no part of a stable
assembly is bond-isolated from the rest, so a construction cannot ask that its
centre not bond to its connectors, or that one arm not bond to the others, or
that a private module not bond to the ordinary one.

One nuance the argument does keep open: it forces a stocked partner *type*,
possibly the same type.  A tile whose face matches its own opposite face is its
own partner, and that is exactly how this repository's witness platform grows an
unbounded chain out of the simulated plane.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- **Every nontrivial cut of a stable assembly carries a positive bond.**

Stability supplies a finite family of correctly oriented crossing faces whose
weight already reaches the temperature; at temperature at least one the family
is nonempty and one of its faces is positively bonded.  Stated at the level of
an arbitrary window, because that is the level at which it refutes things: a
window is a set of cells, so this says no part of a stable assembly can be
bond-isolated from the rest.  "The centre does not bond to the connectors",
"one arm does not bond to the rest", "the private module is isolated from the
ordinary one" are all refuted by the same argument, not only the singleton
case. -/
theorem exists_positiveBond_of_nontrivialCut {temperature : ℕ}
    (htemp : 1 ≤ temperature)
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    (hstable : Stable temperature law assembly) {side : Geometry.Window d}
    (hcut : NontrivialCut assembly side) :
    ∃ f : Geometry.Face d, side f.cell = false ∧ side f.neighbor = true ∧
      PositiveBond law assembly f := by
  obtain ⟨edges, hedges, hweight⟩ := hstable side hcut
  have hsum : ∑ f ∈ edges, faceStrength law assembly f ≠ 0 := by omega
  obtain ⟨f, hf, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact ⟨f, hedges f hf⟩

/-- **A stable assembly binds each of its cells to a neighbour.**  The singleton
window, which is the case a tile-level census runs into. -/
theorem exists_positiveBond_of_stable {temperature : ℕ} (htemp : 1 ≤ temperature)
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    (hstable : Stable temperature law assembly)
    {p q : Geometry.Position d} (hp : p ∈ assembly.support)
    (hq : q ∈ assembly.support) (hne : q ≠ p) :
    ∃ f : Geometry.Face d, f.cell = p ∧ PositiveBond law assembly f := by
  classical
  obtain ⟨f, hfalse, -, hpos⟩ :=
    exists_positiveBond_of_nontrivialCut htemp hstable
      (side := fun x => decide (x ≠ p))
      ⟨⟨p, hp, by simp⟩, ⟨q, hq, by simp [hne]⟩⟩
  refine ⟨f, ?_, hpos⟩
  simpa using hfalse

variable {Label : Type*} [DecidableEq Label]

/-- **A tile of a nondegenerate stable assembly has a stocked partner.** -/
theorem exists_stocked_partner {S : System d Label} (htemp : 1 ≤ S.temperature)
    {c : RawAssembly d (GluePort Label)} (hused : UsesOnly S.tileSet c)
    (hstable : Stable S.temperature S.glue.interactionLaw c)
    {p q : Geometry.Position d} {t : TileType d (GluePort Label)}
    (hpt : c p = some t) (hq : q ∈ c.support) (hne : q ≠ p) :
    ∃ (u : TileType d (GluePort Label)) (e : Geometry.Direction d),
      u ∈ S.tileSet ∧ 0 < bondStrength S.glue.interactionLaw t u e := by
  have hp : p ∈ c.support := by
    rw [Configuration.mem_support, hpt]
    exact Option.some_ne_none _
  obtain ⟨f, hcell, hpos⟩ := exists_positiveBond_of_stable htemp hstable hp hq hne
  cases hn : c f.neighbor with
  | none =>
      simp only [PositiveBond, faceStrength, hcell, hpt, hn, lt_self_iff_false] at hpos
  | some u =>
      refine ⟨u, f.direction, hused _ _ hn, ?_⟩
      simpa only [PositiveBond, faceStrength, hcell, hpt, hn] using hpos

/-- **The guard, at the seed.**  So no construction can make its distinguished
seed tile partnerless, and unforgeability has to be argued about occurrences. -/
theorem exists_stocked_partner_of_seed {S : System d Label} (htemp : 1 ≤ S.temperature)
    {p q : Geometry.Position d} {t : TileType d (GluePort Label)}
    (hpt : S.seedState.1 p = some t) (hq : q ∈ S.seedState.1.support) (hne : q ≠ p) :
    ∃ (u : TileType d (GluePort Label)) (e : Geometry.Direction d),
      u ∈ S.tileSet ∧ 0 < bondStrength S.glue.interactionLaw t u e :=
  exists_stocked_partner htemp S.seedState.2.1 S.seedState.2.2.2 hpt hq hne

/-! ## The census that does work: what the exposed faces accept

The refuted shape asked the inventory to contain no partner.  The shape that
survives asks, of each *exposed* seed face, that every stocked tile positively
matching it is one the construction declared.  Internal seed faces are exempt --
they must bond, by the cut argument above -- and they are also harmless, because
their receiving cell is already occupied.

`ExposedReceiversDeclared` is the safety half of that census, and
`launch_declared_of_exposed` is what it buys: at temperature one, the first
attachment anywhere adjacent to the seed is one of the declared launches.  It is
a finite check -- one bond evaluation per (seed occurrence, outward direction,
stocked tile).

Safety alone is vacuous if the declared list is empty, so the census a
construction should state is the *equality* of the two receiver sets:
`DeclaredLaunchesRealizable` is the other half, and `canAttach_seed_iff` is the
pair.  Together they describe the seed's frontier rather than bounding it, which
is the base case a provenance argument out of the seed needs. -/

/-- Every stocked tile that positively matches an *exposed* seed face is
declared. -/
def ExposedReceiversDeclared (S : System d Label)
    (Launch : Geometry.Position d → Geometry.Direction d →
      TileType d (GluePort Label) → Prop) : Prop :=
  ∀ (q : Geometry.Position d) (t : TileType d (GluePort Label)),
    S.seedState.1 q = some t →
    ∀ e : Geometry.Direction d,
      Geometry.Position.translate e.step q ∉ S.seedState.1.support →
      ∀ u ∈ S.tileSet,
        0 < bondStrength S.glue.interactionLaw u t e.opposite → Launch q e u

/-- **The first attachment out of the seed is a declared launch.** -/
theorem launch_declared_of_exposed {S : System d Label}
    (htemperature : S.TemperatureOne)
    {Launch : Geometry.Position d → Geometry.Direction d →
      TileType d (GluePort Label) → Prop}
    (H : ExposedReceiversDeclared S Launch)
    {r : Geometry.Position d} {u : TileType d (GluePort Label)}
    (hattach : S.CanAttach S.seedState r u) :
    ∃ (q : Geometry.Position d) (e : Geometry.Direction d),
      Geometry.Position.translate e.step q = r ∧ Launch q e u := by
  have htemp : S.temperature = 1 := htemperature
  have henabled : EnabledAt 1 S.glue.interactionLaw S.seedState.1 r u := by
    simpa only [htemp] using hattach.2
  obtain ⟨-, f, hpos⟩ := (enabledAt_one_iff _ _ _ _).mp henabled
  obtain ⟨t, ht⟩ := exists_neighbor_of_contribution_pos hpos
  have hround : Geometry.Position.translate f.opposite.step
      (Geometry.Position.translate f.step r) = r := by
    funext axis
    rw [Geometry.Position.translate_apply, Geometry.Position.translate_apply,
      Geometry.Direction.step_opposite]
    simp
  refine ⟨Geometry.Position.translate f.step r, f.opposite, hround, ?_⟩
  refine H _ t ht f.opposite ?_ u hattach.1 ?_
  · rw [hround]
    intro hmem
    exact (Configuration.mem_support _ _).mp hmem
      (show S.seedState.1 r = none from hattach.2.1)
  · rw [Geometry.Direction.opposite_opposite]
    change 0 < contribution S.glue.interactionLaw S.seedState.1 r u f at hpos
    unfold contribution at hpos
    rw [ht] at hpos
    exact hpos

/-- **Every declared launch is a real opportunity.**

The reverse inclusion, and the reason it is not decoration: a construction that
declares nothing satisfies `ExposedReceiversDeclared` vacuously, and
`launch_declared_of_exposed` then says only that no attachment is possible.  The
useful census is the *equality* of the two receiver sets -- no undeclared
receiver, and no declared receiver that is not attachable. -/
def DeclaredLaunchesRealizable (S : System d Label)
    (Launch : Geometry.Position d → Geometry.Direction d →
      TileType d (GluePort Label) → Prop) : Prop :=
  ∀ (q : Geometry.Position d) (e : Geometry.Direction d)
    (u : TileType d (GluePort Label)),
    Launch q e u → S.CanAttach S.seedState (Geometry.Position.translate e.step q) u

/-- **A declared launch makes the seed non-terminal.**  The anti-vacuity guard:
`launch_declared_of_exposed` is about an attachment that exists. -/
theorem exists_canAttach_of_declaredLaunch {S : System d Label}
    {Launch : Geometry.Position d → Geometry.Direction d →
      TileType d (GluePort Label) → Prop}
    (H : DeclaredLaunchesRealizable S Launch)
    {q : Geometry.Position d} {e : Geometry.Direction d}
    {u : TileType d (GluePort Label)} (hq : Launch q e u) :
    ∃ (p : Geometry.Position d) (t : TileType d (GluePort Label)),
      S.CanAttach S.seedState p t :=
  ⟨_, u, H q e u hq⟩

/-- **The first attachments out of the seed are exactly the declared launches.**

Both inclusions of the census, in the form a construction actually wants: the
seed's frontier is described, not merely bounded. -/
theorem canAttach_seed_iff {S : System d Label} (htemperature : S.TemperatureOne)
    {Launch : Geometry.Position d → Geometry.Direction d →
      TileType d (GluePort Label) → Prop}
    (Hsafe : ExposedReceiversDeclared S Launch)
    (Hreal : DeclaredLaunchesRealizable S Launch)
    (r : Geometry.Position d) (u : TileType d (GluePort Label)) :
    S.CanAttach S.seedState r u ↔
      ∃ (q : Geometry.Position d) (e : Geometry.Direction d),
        Geometry.Position.translate e.step q = r ∧ Launch q e u := by
  constructor
  · exact launch_declared_of_exposed htemperature Hsafe
  · rintro ⟨q, e, rfl, hq⟩
    exact Hreal q e u hq

end ATAM
end Tile

namespace Tile.ATAM
#check @exists_positiveBond_of_nontrivialCut
#check @exists_positiveBond_of_stable
#check @exists_stocked_partner
#check @exists_stocked_partner_of_seed
#check @ExposedReceiversDeclared
#check @launch_declared_of_exposed
#check @DeclaredLaunchesRealizable
#check @exists_canAttach_of_declaredLaunch
#check @canAttach_seed_iff

#print axioms exists_positiveBond_of_stable
#print axioms exists_stocked_partner_of_seed
#print axioms launch_declared_of_exposed
#print axioms canAttach_seed_iff
end Tile.ATAM
