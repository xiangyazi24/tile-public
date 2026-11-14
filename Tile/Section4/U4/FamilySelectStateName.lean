/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverSelectBase

@[expose] public section


/-! Source CBP state names shared by the generated SELECT spelling and decoder. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5CommonSelectSourceDecoder

/-- Source CBP state names, independent of their generated numeric indices. -/
inductive StateName where
  | q (n : Nat)
  | sel | al | pa | out

/-- The exact source spelling of a SELECT station state. -/
def StateName.text : StateName → String
  | .q n => "q" ++ toString n
  | .sel => "H.sel" | .al => "H.al" | .pa => "H.pa" | .out => "H.out"

end Tile.Section4.Round3.R5CommonSelectSourceDecoder
