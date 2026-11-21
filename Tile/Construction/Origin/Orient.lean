/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Origin.Codebook

@[expose] public section


/-!
# ORIGIN: the input faces, computed from the installed rows

The ORIGIN cone is the static downstream closure of the seal port: the seal sends its port label
(`cS`) on `zp`; every row receiving a label sends on all its other nonblank faces.  This module
**computes** that closure from the installed coded rows (`Tile.Construction.Family.OriginEProbeData.nativeRowsTree`,
the 17,842 probe/race rows, then the 195 RET/CD′ rows `Tile.Construction.Origin.Codebook.rcRows`), with no
supplied orientation data:

* `index`: for every extended code, the incidences `(face, row)` carrying it (a binary trie
  keyed by the code);
* `dfs`: a depth-first walk from the seal; a row is entered on the face that carries a label
  sent towards it, and it then sends on its other nonblank faces;
* `outMask`: the sender face `d` of every code `c` sent during the walk, as the 3-bit field
  `d + 1` at bit `3 c` of one natural number.

`outAt c` reads that field.  Nothing about the walk is proved: the contact checker of
`Tile.Construction.Origin.Contact` validates the computed sender faces, and its soundness holds for any
function `outAt`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Origin.Orient

open Tile.Checker.IndexTree
open Tile.Checker.TreeStock (TileRow blankRow)
open Tile.Construction.Family.OriginEProbeData (nativeRowsTree)
open Tile.Construction.Origin.Codebook (rcRows cS cG)

/-! ## 1. A binary trie of lists keyed by the bits of a natural number -/

/-- A binary trie; `nil` is the empty subtree. -/
inductive Tr where
  | nil
  | leaf (v : List Nat)
  | node (a b : Tr)

/-- The list stored at key `k` in a trie of depth `d`. -/
def Tr.get : Nat → Tr → Nat → List Nat
  | 0, .leaf v, _ => v
  | 0, _, _ => []
  | _ + 1, .nil, _ => []
  | _ + 1, .leaf _, _ => []
  | d + 1, .node a b, k => if k % 2 = 0 then Tr.get d a (k / 2) else Tr.get d b (k / 2)

/-! ## 2. The incidences of the installed rows -/

/-- The face code of a row at face index `0 … 5`. -/
def codeAt (r : TileRow) : Nat → Nat
  | 0 => r.xmCode
  | 1 => r.xpCode
  | 2 => r.ymCode
  | 3 => r.ypCode
  | 4 => r.zmCode
  | _ => r.zpCode

/-! ## 3. The walk from the seal -/

/-- The row with number `i`. -/
def rowAt (i : Nat) : TileRow :=
  if i < 17842 then (nativeRowsTree.get? i).getD blankRow else rcRows.getD (i - 17842) blankRow

/-- Bit `i` of `m`. -/
def bitAt (m i : Nat) : Bool := (m >>> i) % 2 = 1

/-- The opposite face index. -/
def opp (f : Nat) : Nat := if f % 2 = 0 then f + 1 else f - 1

/-- Push every unvisited row carrying code `c` on face `f`, entered on `f`. -/
def push (idx : Tr) (vis c f : Nat) (s : List (Nat × Nat)) : List (Nat × Nat) :=
  (idx.get 15 c).foldr (fun e s =>
    if e / 32768 = f ∧ bitAt vis (e % 32768) = false then (e % 32768, f) :: s else s) s

/-- The state of the walk: the stack of `(row, input face)`, the visited rows (a bit mask), and
the `(code, sender face)` pairs sent so far. -/
structure St where
  stack : List (Nat × Nat)
  vis : Nat
  outs : List (Nat × Nat)

/-- Row `i`, entered on face `p`, sends on its other nonblank faces. -/
def sendFace (idx : Tr) (i p d : Nat) (st : St) : St :=
  let c := codeAt (rowAt i) d
  if d = p ∨ c = 0 then st
  else ⟨push idx st.vis (c - 1) (opp d) st.stack, st.vis, (c - 1, d) :: st.outs⟩

/-- Row `i`, entered on face `p`. -/
def visit (idx : Tr) (i p : Nat) (st : St) : St :=
  sendFace idx i p 5 (sendFace idx i p 4 (sendFace idx i p 3 (sendFace idx i p 2
    (sendFace idx i p 1 (sendFace idx i p 0 ⟨st.stack, st.vis ||| (1 <<< i), st.outs⟩)))))

/-- The seal sends `cS` on `zp` (face `5`): the walk starts at its receivers, entered on `zm`. -/
def start (idx : Tr) : St := ⟨push idx 0 cS 4 [], 0, [(cS, 5)]⟩

/-- The sender face of code `c` in a sender mask (`6`: not sent). -/
def outAtM (m c : Nat) : Nat :=
  if (m >>> (3 * c)) % 8 = 0 then 6 else (m >>> (3 * c)) % 8 - 1

end Tile.Construction.Origin.Orient
