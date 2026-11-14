/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.SelfSupportedStep

@[expose] public section


/-!
# The route-owned core, stated against the existing extension relation

Root 1733 proved that a step whose enablement names its own support survives
arbitrary further growth, using an ad-hoc preservation hypothesis
`∀ q, raw q ≠ none → larger q = raw q`.  The project already has the relation
that says exactly this: `Configuration.IsSubconfiguration`, with `refl`, `trans`
and `support_mono` available.

This file connects the two and then states the form an environment-parameterised
obligation actually wants: the support lives in a **route-owned core** assembly,
and the theorem concludes attachment in *any* ambient state extending that core
and leaving the target vacant.

Keeping the core raw rather than a `System.State` is deliberate.  The route owns
a set of placements; it does not own the legality of the whole ambient assembly,
and requiring it to exhibit one would force the route's own lemmas to quantify
over environments they know nothing about.  The ambient legality comes from the
state the theorem is applied at.

The three factors stay separated, which is the point of the decomposition:

* inventory membership -- invariant under growth;
* named support -- monotone under extension;
* target vacancy -- anti-monotone under growth.

Vacancy is deliberately *not* a field of the monotone certificate.
-/

set_option autoImplicit false

namespace Tile
namespace Gadgets
namespace SelfSupportedStep

open Tile.ATAM
open Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
/-- The ad-hoc preservation hypothesis of root 1733 is exactly the project's
existing subconfiguration relation. -/
theorem preserves_iff_isSubconfiguration
    (small large : RawAssembly d (GluePort Label)) :
    (∀ q, small q ≠ none → large q = small q) ↔
      Configuration.IsSubconfiguration small large := by
  constructor
  · intro h q a hq
    rw [h q (by rw [hq]; exact Option.some_ne_none _), hq]
  · intro h q hq
    cases hsmall : small q with
    | none => exact absurd hsmall hq
    | some a => exact h q a hsmall

/-- A named support in a route-owned core survives into any extension of that
core.  This is `SelfSupported.mono` stated against the existing relation. -/
def SelfSupported.monoSub {S : System d Label}
    {core : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (h : SelfSupported S core p tile)
    {ambient : RawAssembly d (GluePort Label)}
    (hsub : Configuration.IsSubconfiguration core ambient) :
    SelfSupported S ambient p tile :=
  h.mono ((preserves_iff_isSubconfiguration core ambient).2 hsub)

/-- **The route-owned form.**  A route that supplies its own support attaches in
every ambient state extending its core and leaving the target vacant.

The environment is arbitrary: it may contain any other fragment's material, in
any phase, and the only thing asked of it is that it has not occupied this
cell. -/
theorem attaches_in_any_extension {S : System d Label}
    {core : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (h : SelfSupported S core p tile) (htemp : S.temperature = 1)
    (hmem : tile ∈ S.tileSet) {ambient : S.State}
    (hsub : Configuration.IsSubconfiguration core ambient.1)
    (hvac : Configuration.Vacant ambient.1 p) :
    S.CanAttach ambient p tile :=
  (h.monoSub hsub).canAttach htemp rfl hmem hvac

/-- Cores compose: a support owned by a smaller core is owned by any larger one.
This is what lets a route's early steps keep their certificates as the route
grows. -/
def SelfSupported.ofSubcore {S : System d Label}
    {small large : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (h : SelfSupported S small p tile)
    (hsub : Configuration.IsSubconfiguration small large) :
    SelfSupported S large p tile :=
  h.monoSub hsub

/-- And the certificate is stable along a chain of extensions, which is the
shape an induction over a route's steps consumes. -/
def SelfSupported.transport {S : System d Label}
    {a b c : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (h : SelfSupported S a p tile)
    (hab : Configuration.IsSubconfiguration a b)
    (hbc : Configuration.IsSubconfiguration b c) :
    SelfSupported S c p tile :=
  h.monoSub (hab.trans hbc)

end SelfSupportedStep
end Gadgets
end Tile
