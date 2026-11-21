/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module

@[expose] public section

set_option autoImplicit false

/-!
# The piece kinds of the chain from the Q6SER handoff to the PROBE6 launch

After the last Q6SER station the working reset runs west over the whole row, the periodic return
Q6RET runs east again, and Q6SEAL runs west over the probe columns and ends at the launch LU of
PROBE6. The chain splits at its forks into pieces, each a translate of one of eight templates by a
whole number of columns, followed by the exit. `CKind` names these nine kinds; the templates
themselves (`Q6serGen.chainTmpl`) are in `Tile.Construction.Prefix.ReaderChain`.
-/

namespace Tile.Construction.Prefix.Q6serGen

/-- The piece kinds of the chain: working-reset tail `P`, first `F`, middle
`M` and head `HE`; Q6RET middle `Q` and terminal `TC`; Q6SEAL west `W` and
head `HS`; the exit `X` (the PROBE6 launch LU, one entry). -/
inductive CKind where
  | P | F | M | HE | Q | TC | W | HS | X
  deriving DecidableEq, Repr

end Tile.Construction.Prefix.Q6serGen
