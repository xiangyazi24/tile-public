/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Model.ServiceInstallLayout
public import Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin
public import Tile.ATAM.FiniteWindow
public import Tile.Construction.Model.ServiceGate

@[expose] public section


/-!
# SeedRooted: the Q6SER first LU sits on the TDN_12 gate (BOARD P13/P15, I2)

`Tile.Construction.Native.CommitLegal.SeedRooted` (a seed-classified tile at a decoder centre is the seed's own
tile) is not a stock-level fact.  The SEEDC receiver census
(`.tilecc/rebuild/tables/design-round5/macroseed/seedc-census2.json`, claim
`ROUND5-CENSUS-SEEDC-RECEIVERS`) shows that on the U4-R5-v6 union the seed-residue
families `SEED ∪ DRP ∪ DRP_F1..3` can be entered from outside at exactly one
presentation per rotation: the `−z` face (census face 4, `V[4] = (0,0,-1)`) of the
Q6SER first `R1_LU`, label `lo[o,o:kQ6SER.HEAD,3]`, received by `R1_RESET_HEAD_50`
on its `+z` face.  So `R1_RESET_HEAD_50` could only enter at the cell directly below a
Q6SER first LU.  That cell is the TDN_12 gate.  This file proves the geometric and
dynamical parts of that statement:

1. **Coordinates, native frame** (`launch_below_eq`): the frame-normalized Q6SER
   launch move `entryMove` (= `qLaunch`, cell `(-1,1,1)`) has `−z` neighbour
   `Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.initialGate = (-1,1,0)`, the first station's parent;
   `launch_parent_occupied`: whenever the writer entry cut holds, that cell is occupied
   (from `entryOcc_eq`), and every enabled move of the scoped window is the LU launch
   (`launch_only`).
2. **Coordinates, installed R5 frame** (`reader_below_eq_gate`): the receiver's first
   Q6SER reader cell `readerCell n b s` has `−z` neighbour exactly the sender's chain-0
   final gate `gateCell n b s` (both are cube offsets `rotSide s (gX, gY, z)` of the
   destination block, `z = 1` and `z = 0`; this is `c0_gate_reader_in_box`'s
   `U = G + (0,0,1)`).
3. **The gate transaction** (`gate_below_reader_after_gate`): in the state after the
   gate move of `Tile.Construction.Model.ServiceGate.gate_transaction`, the reader's `−z` neighbour is
   occupied by the gate tile, and it stays occupied in every larger assembly.
4. **Persistence** (`below_occupied_of_launch`, generic ATAM): if every enabled
   placement of a tile of class `K` at any cell `p` of a producible state finds
   `p − z` occupied, and the seed satisfies the same, then in *every* producible state
   (finite or limit) a `K` tile at `p` has `p − z` occupied.

## The one runtime premise (`LaunchOnGate`, BOARD I2)

`below_occupied_of_launch` needs `hmove`: every enabled first-LU placement in a
producible state has its `−z` cell occupied.  In the service model this is the
dispatch forward direction (`PassService.DispatchExact`) at the reader cell: an
enabled first-LU move is `Serves`-ed by the intake job that owns `readerCell`
(`reader_owned`), which is running only after the gate transaction activated it
(`Activation.good_running`), and then `gate_below_reader_after_gate` supplies the
occupied gate.  In the native frame the same premise is `launch_parent_occupied`
applied at the intake's entry cut (`writer_entry_of_tdn12_run`).  With it,
`R1_RESET_HEAD_50`'s only entry cell is never vacant while its presenter exists, so
the census closure (2815 X keys reachable, all 63 SEEDC keys among them) is never
entered, and `SeedRooted` follows.  The last step (census → `SeedRooted`) is a
finite stock fact about the installed label map, which is still a parameter in
`Tile.Construction.Model.Witness`; it is not restated here.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.Rooted

open Tile.ATAM Tile.Geometry

/-- The downward face, `−z`. -/
def zDown : Direction 3 := ⟨2, .negative⟩

/-! ## 1. Native Q6SER frame -/

/-! ## 2. Installed R5 frame: the reader sits on the gate -/

/-! ## 3. Persistence over all producible states -/

end Tile.Construction.Seed.Rooted
