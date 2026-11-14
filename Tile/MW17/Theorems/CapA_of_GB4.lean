/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Term
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace MW17

/-- **Reduction of CAP-A to GB4** (PLAN §3 row CAP-A; F r01 §3.10 G5-G7): under the fixed-target
setup, a producible assembly with no tile at height `h = 10m` that conflicts with every h-successful
path is impossible.  This is TERM1 (a low terminal extension) followed by TERM2 (no low terminal
assembly), applied to GB4's output; Z3 is not a premise. -/
theorem false_of_equivalentProductions_blocker.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (α : S.State) (hα : S.Producible α)
    (hlow : ∀ p ∈ α.1.support, p 1 ≠ hHeight m)
    (hblock : ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1) :
    False := by
  obtain ⟨β, hβ, hterm, _hsub, hbelow⟩ :=
    Proofs.term1_terminal_extension_low S htemp N hN m R hEP α hα hlow hblock
  obtain ⟨p, hp, hge⟩ :=
    Proofs.term2_no_low_terminal S htemp N hN m R hEP β hβ hterm
  exact (not_lt_of_ge hge) (hbelow p hp)

end MW17

#print axioms MW17.false_of_equivalentProductions_blocker
