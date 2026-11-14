/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.NoHighExtension
import Tile.MW17.Definitions.Def_Tile_ATAM_TerminalExtension_r3
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F19: the blocker has a low terminal extension (ANSWER-d6 §10 (iv) item 12)

ANSWER-d6 §10 (iv): "no extension of α* reaches height h; a terminal extension exists and is
low".  Frozen-predicate form of batch1 `Tile.MW17.blocker_terminalExtension_of_seedBelow`:
a terminal extension exists for every state (`Tile.ATAM.System.exists_terminalExtension`,
frozen Def_Tile_ATAM_TerminalExtension_r3), it is producible and contains `α`, and by F18
(`MW17.NoHighExtension.no_high_extension`) all its tiles are below `h = hHeight m`.

Consumers (ANSWER-d6 §16): F21 (terminal-image contradiction), F22.
-/

namespace MW17.LowTerminal

open Tile Tile.ATAM MW17

variable {Label : Type*} [DecidableEq Label]

/-- **F19.** Under SeedBelow(h), a producible `α` conflicting with every h-successful path has
a terminal, producible extension all of whose tiles are below `h = hHeight m`. -/
theorem low_terminal_extension (S : System 2 Label) (htemp : S.TemperatureOne) (m : ℕ+)
    (hseed : ∀ p ∈ S.seed.support, p 1 < hHeight m) {α : S.State} (hα : S.Producible α)
    (hblock : ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1) :
    ∃ β : S.State, S.Produces α β ∧ S.Producible β ∧ S.Terminal β ∧
      Configuration.IsSubconfiguration α.1 β.1 ∧
        ∀ (p : Pos) (t : TileType 2 (GluePort Label)), β.1 p = some t → p 1 < hHeight m := by
  obtain ⟨β, hprod, hterm⟩ := S.exists_terminalExtension α
  have hβ : S.Producible β := System.Produces.trans S hα hprod
  have hsub := System.Produces.isSubconfiguration S hprod
  exact ⟨β, hprod, hβ, hterm, hsub, fun p t hp =>
    NoHighExtension.no_high_extension S htemp m hseed hblock hβ hsub hp⟩

end MW17.LowTerminal
