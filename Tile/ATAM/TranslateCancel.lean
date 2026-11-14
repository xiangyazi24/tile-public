/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.TranslationDynamics

@[expose] public section


/-!
# Translating back

`translateSystem` moves a system's seed and copies everything else.  To use it
as a *change of origin* -- to say that a system whose seed sits at `w` is the
translate by `w` of one whose seed sits at the origin -- the two directions have
to cancel, and that is an equation between `System` values.

`System` carries five proof fields, so the equation needs an extensionality
lemma, which the tree did not have.  `System.ext` supplies it: two systems with
the same glue physics, inventory, seed and temperature are equal, because the
remaining fields are proofs of propositions about exactly those four.

Everything downstream is then immediate, since `Configuration.translate_neg_left`
already cancels at the configuration level.

These belong beside `translateSystem` in `Tile/ATAM/TranslationDynamics.lean`;
they live here so that adding them does not invalidate that module's very large
set of dependents.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

open Tile.Geometry
open Tile.ATAM.TranslationDynamics

universe v

variable {d : ℕ} {Label : Type v} [DecidableEq Label]

/-- **A system is determined by its four data fields.**  Finiteness, assembly,
inventory use and stability are propositions about the glue physics, the
inventory, the seed and the temperature, so once those agree the proofs are
irrelevant. -/
theorem System.ext {S T : System d Label}
    (hglue : S.glue = T.glue) (htileSet : S.tileSet = T.tileSet)
    (hseed : S.seed = T.seed) (htemperature : S.temperature = T.temperature) :
    S = T := by
  cases S
  cases T
  simp only at hglue htileSet hseed htemperature
  subst hglue
  subst htileSet
  subst hseed
  subst htemperature
  rfl

/-- **Translating back cancels.**  Only the seed moves, and
`Configuration.translate_neg_left` returns it. -/
@[simp]
theorem translateSystem_translateSystem_neg (v : Position d) (S : System d Label) :
    translateSystem v (translateSystem (-v) S) = S :=
  System.ext rfl rfl (Configuration.translate_neg_left v S.seed) rfl

/-- The mirror cancellation. -/
@[simp]
theorem translateSystem_neg_translateSystem (v : Position d) (S : System d Label) :
    translateSystem (-v) (translateSystem v S) = S :=
  System.ext rfl rfl (Configuration.translate_neg v S.seed) rfl

/-- Translation acts on the seed support by translating it. -/
theorem seed_support_translateSystem (v : Position d) (S : System d Label) :
    (translateSystem v S).seed.support = Position.translate v '' S.seed.support :=
  Configuration.support_translate v S.seed

/-- **A seed concentrated at one cell moves to the origin.**  This is the shape
the coverage argument wants: a singleton seed anywhere is a singleton seed at
the origin, translated. -/
theorem seed_support_translateSystem_singleton (w : Position d)
    (S : System d Label) (hsupport : S.seed.support = {w}) :
    (translateSystem (-w) S).seed.support = {(0 : Position d)} := by
  rw [seed_support_translateSystem, hsupport, Set.image_singleton]
  have : Position.translate (-w) w = (0 : Position d) := neg_add_cancel w
  rw [this]

end ATAM
end Tile

namespace Tile.ATAM
#check @System.ext
#check @translateSystem_translateSystem_neg
#check @seed_support_translateSystem_singleton
#print axioms System.ext
#print axioms translateSystem_translateSystem_neg
#print axioms translateSystem_neg_translateSystem
#print axioms seed_support_translateSystem
#print axioms seed_support_translateSystem_singleton
end Tile.ATAM
