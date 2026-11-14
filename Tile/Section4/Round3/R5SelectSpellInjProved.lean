/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.SelectSpellInj
public import Tile.Section4.Round3.R5SelectStaticProved

@[expose] public section


/-!
# Field 8: H1 (`R5SelectFibres.SpellInjCanon`) proved


**Mock M15 (compiled in the cloud):** `canon`, `StockLabel`, `SpellInjCanon` and
`evenData_stockCheck` are copied verbatim; `h1` compiles unchanged on them.

`h1 k`: two labels of the even stock of side `k` have templates and successful spellings
(`SelectStoreSpelling.stock_valid` with `R5SelectStaticProved.evenData_stockCheck`).
`SelectSpellInj.spellInjU` then gives the same values and the same class under `canonU`, which
is a verbatim copy of `R5SelectFibres.canon`.

With `R5SelectStaticProved`, this completes the static part of `R5SelectConfine.Facts`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SelectSpellInjProved

open Tile.Section4.U4

/-- **H1 (`Facts.h1`).** -/
theorem h1 (k : Fin 4) : R5SelectFibres.SpellInjCanon k := by
  intro l l' hl hl' h
  obtain ⟨hT, hv⟩ :=
    SelectStoreSpelling.stock_valid _ (R5SelectStaticProved.evenData_stockCheck k) l hl
  obtain ⟨hT', hv'⟩ :=
    SelectStoreSpelling.stock_valid _ (R5SelectStaticProved.evenData_stockCheck k) l' hl'
  exact SelectSpellInj.spellInjU k l l' hT hv hT' hv' h

end Tile.Section4.Round3.R5SelectSpellInjProved

#print axioms Tile.Section4.Round3.R5SelectSpellInjProved.h1
