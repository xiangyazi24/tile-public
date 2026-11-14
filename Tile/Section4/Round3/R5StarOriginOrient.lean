/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOriginCodebook

@[expose] public section


/-!
# ORIGIN: the input faces, computed from the installed rows

The ORIGIN cone is the static downstream closure of the seal port: the seal sends its port label
(`cS`) on `zp`; every row receiving a label sends on all its other nonblank faces.  This module
**computes** that closure from the installed coded rows (`FamilyOriginEProbeData.nativeRowsTree`,
the 17,842 probe/race rows, then the 195 RET/CD′ rows `R5StarOriginCodebook.rcRows`), with no
supplied orientation data:

* `index`: for every extended code, the incidences `(face, row)` carrying it (a binary trie
  keyed by the code);
* `dfs`: a depth-first walk from the seal; a row is entered on the face that carries a label
  sent towards it, and it then sends on its other nonblank faces;
* `outMask`: the sender face `d` of every code `c` sent during the walk, as the 3-bit field
  `d + 1` at bit `3 c` of one natural number.

`outAt c` reads that field.  Nothing about the walk is proved: the contact checker of
`R5StarOriginContact` validates the computed sender faces, and its soundness holds for any
function `outAt`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOriginOrient

open Tile.Checker.IndexTree
open Tile.Checker.TreeStock (TileRow blankRow)
open Tile.Section4.U4.FamilyOriginEProbeData (nativeRowsTree)
open Tile.Section4.Round3.R5StarOriginCodebook (rcRows cS cG)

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

/-- A node whose left child is evaluated first (strict path updates). -/
def Tr.nodeL : Tr → Tr → Tr
  | .nil, b => .node .nil b
  | .leaf v, b => .node (.leaf v) b
  | .node x y, b => .node (.node x y) b

/-- A node whose right child is evaluated first. -/
def Tr.nodeR (a : Tr) : Tr → Tr
  | .nil => .node a .nil
  | .leaf v => .node a (.leaf v)
  | .node x y => .node a (.node x y)

/-- Add `v` to the list at key `k` (depth `d`). -/
def Tr.ins : Nat → Tr → Nat → Nat → Tr
  | 0, .leaf l, _, v => .leaf (v :: l)
  | 0, _, _, v => .leaf [v]
  | d + 1, .node a b, k, v =>
      if k % 2 = 0 then Tr.nodeL (Tr.ins d a (k / 2) v) b else Tr.nodeR a (Tr.ins d b (k / 2) v)
  | d + 1, _, k, v =>
      if k % 2 = 0 then Tr.nodeL (Tr.ins d .nil (k / 2) v) .nil
      else Tr.nodeR .nil (Tr.ins d .nil (k / 2) v)

/-- Continue with a trie after evaluating it to a constructor. -/
def Tr.seq {β : Type} (t : Tr) (k : Tr → β) : β :=
  match t with
  | .nil => k .nil
  | .leaf v => k (.leaf v)
  | .node a b => k (.node a b)

/-- Insert a list of `(key, value)` pairs, strictly. -/
def Tr.insAll : List (Nat × Nat) → Tr → Tr
  | [], t => t
  | (k, v) :: xs, t => Tr.seq (Tr.ins 15 t k v) (Tr.insAll xs)

/-! ## 2. The incidences of the installed rows -/

/-- The face code of a row at face index `0 … 5`. -/
def codeAt (r : TileRow) : Nat → Nat
  | 0 => r.xmCode
  | 1 => r.xpCode
  | 2 => r.ymCode
  | 3 => r.ypCode
  | 4 => r.zmCode
  | _ => r.zpCode

/-- One incidence: code `c - 1` carried by row `i` on face `f`, stored as `f * 32768 + i`. -/
def inc (i f c : Nat) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
  if c = 0 then acc else (c - 1, f * 32768 + i) :: acc

/-- The incidences of one row. -/
def rowInc (i : Nat) (r : TileRow) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
  inc i 0 r.xmCode (inc i 1 r.xpCode (inc i 2 r.ymCode (inc i 3 r.ypCode
    (inc i 4 r.zmCode (inc i 5 r.zpCode acc)))))

/-- The incidences of a tree of rows, row `o` first. -/
def treeInc : T TileRow → Nat → List (Nat × Nat) → List (Nat × Nat)
  | .leaf, _, acc => acc
  | .node _ l v r, o, acc => treeInc l o (rowInc (o + l.size) v (treeInc r (o + l.size + 1) acc))

/-- The incidences of a list of rows, row `o` first. -/
def listInc : List TileRow → Nat → List (Nat × Nat) → List (Nat × Nat)
  | [], _, acc => acc
  | r :: rs, o, acc => rowInc o r (listInc rs (o + 1) acc)

/-- **The incidence index** of all ORIGIN rows: probe/race rows `0 … 17841`, then the RET/CD′
rows `17842 …`. -/
def index : Tr := Tr.insAll (treeInc nativeRowsTree 0 (listInc rcRows 17842 [])) .nil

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

/-- The walk, with fuel. -/
def dfs (idx : Tr) : Nat → St → St
  | 0, st => st
  | n + 1, ⟨[], v, o⟩ => ⟨[], v, o⟩
  | n + 1, ⟨(i, p) :: s, v, o⟩ =>
      if bitAt v i then dfs idx n ⟨s, v, o⟩ else dfs idx n (visit idx i p ⟨s, v, o⟩)

/-- The seal sends `cS` on `zp` (face `5`): the walk starts at its receivers, entered on `zm`. -/
def start (idx : Tr) : St := ⟨push idx 0 cS 4 [], 0, [(cS, 5)]⟩

/-- The finished walk over an index. -/
def walkWith (idx : Tr) : St := dfs idx 60000 (start idx)

/-- **The walk** over the incidence index of the installed rows. -/
def walk : St := walkWith index

/-- Continue with a natural number after evaluating it. -/
def nseq {β : Type} (n : Nat) (k : β) : β := if n = 0 then k else k

/-- The 3-bit sender field `d + 1` of every sent code `c`, at bit `3 c`. -/
def mask : List (Nat × Nat) → Nat → Nat
  | [], m => m
  | (c, d) :: xs, m => nseq m (mask xs (m ||| ((d + 1) <<< (3 * c))))

/-- The sender faces of the walk over an index. -/
def outMaskWith (idx : Tr) : Nat := mask (walkWith idx).outs 0

/-- **The sender faces**, computed. -/
def outMask : Nat := outMaskWith index

/-- The sender face of code `c` in a sender mask (`6`: not sent). -/
def outAtM (m c : Nat) : Nat :=
  if (m >>> (3 * c)) % 8 = 0 then 6 else (m >>> (3 * c)) % 8 - 1

/-- The sender face of code `c` (`6`: not sent). -/
def outAt (c : Nat) : Nat := outAtM outMask c

end Tile.Section4.Round3.R5StarOriginOrient

#print axioms Tile.Section4.Round3.R5StarOriginOrient.outAt
