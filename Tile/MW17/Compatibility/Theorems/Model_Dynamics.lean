/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Model.Dynamics

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Model.Dynamics
section

def mw17Signature_produces_refl {State : Type*} (M : Dynamics State) (s : State) : Prop :=
    M.Produces s s
end
end Tile.Model.Dynamics

namespace Tile.Model.Dynamics
section

def mw17Signature_produces_step {State : Type*} (M : Dynamics State) {s t : State}
    (h : M.step s t) : Prop := M.Produces s t
end
end Tile.Model.Dynamics

namespace Tile.Model.Dynamics
section

def mw17Signature_produces_trans {State : Type*} (M : Dynamics State) {r s t : State}
    (hrs : M.Produces r s) (hst : M.Produces s t) : Prop := M.Produces r t
end
end Tile.Model.Dynamics

namespace Tile.Model.Dynamics.OmegaRun
section

def mw17Signature_finiteProduces_state {State : Type*} {M : Dynamics State}
    {initial : State} (run : M.OmegaRun initial) (n : Nat) : Prop :=
    M.FiniteProduces initial (run.state n)
end
end Tile.Model.Dynamics.OmegaRun

