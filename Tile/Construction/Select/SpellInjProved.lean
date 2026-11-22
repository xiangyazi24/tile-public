/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.SpellInj
public import Tile.Construction.Select.StaticProved

@[expose] public section


/-!
# Field 8: H1 (`Tile.Construction.Select.Fibres.SpellInjCanon`) proved


**Mock M15 (compiled in the cloud):** `canon`, `StockLabel`, `SpellInjCanon` and
`evenData_stockCheck` are copied verbatim; `h1` compiles unchanged on them.

`h1 k`: two labels of the even stock of side `k` have templates and successful spellings
(`Tile.Construction.Select.StoreSpelling.stock_valid` with
`Tile.Construction.Select.StaticProved.evenData_stockCheck`).
`Tile.Construction.Select.SpellInj.spellInjU` then gives the same values and the same class under
`canonU`, which is a verbatim copy of `Tile.Construction.Select.Fibres.canon`.

With `Tile.Construction.Select.StaticProved`, this completes the static part of
`Tile.Construction.Select.Confine.Facts`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInjProved


/-- **H1 (`Facts.h1`).** -/
theorem h1 (k : Fin 4) : Tile.Construction.Select.Fibres.SpellInjCanon k := by
  intro l l' hl hl' h
  obtain ⟨hT, hv⟩ :=
    Tile.Construction.Select.StoreSpelling.stock_valid _
        (Tile.Construction.Select.StaticProved.evenData_stockCheck k) l hl
  obtain ⟨hT', hv'⟩ :=
    Tile.Construction.Select.StoreSpelling.stock_valid _
        (Tile.Construction.Select.StaticProved.evenData_stockCheck k) l' hl'
  exact Tile.Construction.Select.SpellInj.spellInjU k l l' hT hv hT' hv' h

end Tile.Construction.Select.SpellInjProved

#print axioms Tile.Construction.Select.SpellInjProved.h1
