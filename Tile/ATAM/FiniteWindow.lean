/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PointwiseInvariant
public import Tile.ATAM.Terminal

@[expose] public section


/-!
# Finite window lemma

Every producible assembly agrees with some *finitely* producible assembly on
a given finite set of cells.  The finite case is trivial; the omega case uses
`finite_eventually_eq_limitRaw` to find a single stage that has settled on
every cell in the window.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

open Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem System.finite_window (S : System d Label)
    (F : Finset (Position d))
    {st : S.State} (hst : S.Producible st) :
    ∃ fin : S.State, S.FiniteProduces S.seedState fin ∧
      Configuration.IsSubconfiguration fin.1 st.1 ∧
      ∀ p ∈ F, fin.1 p = st.1 p := by
  rcases hst with hfin | ⟨run, rfl⟩
  · exact ⟨st, hfin, Configuration.isSubconfiguration_refl _, fun _ _ => rfl⟩
  · obtain ⟨N, hN⟩ := run.finite_eventually_eq_limitRaw S F
    exact ⟨run.state N,
      S.omega_stage_finiteProduces run N,
      run.stage_le_limitRaw S N,
      fun p hp => hN N (le_refl N) p hp⟩

end ATAM
end Tile
