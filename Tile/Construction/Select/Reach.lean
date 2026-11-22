/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Fast

@[expose] public section


/-!
# Code tables as reachable sets

A code table of the BF driver (`Tile.Construction.Select.Scan`,
`Tile.Construction.Select.SelectTable`) pairs each reachable state of a wrapped word scan with the
table state the bit machine is in at that symbol boundary. It is not data: it is the set of pairs
reachable from the start pair under the product step, and this module computes it.

`reachCodes` adds the new pairs layer by layer and keeps the list sorted by the key code of the
state, the order `codesOK` (`Tile.Construction.Select.Fast`) asks for; a state is kept with the
first table state it was reached with. The symbol, end and header checks of the scans then read the
computed list exactly as they read the literal one (`Data.scanCheckB_of_fast`, `table_pass`): those
generic lemmas are the closure and start facts, and the kernel checks are the finite comparison of
the two machines on the reachable pairs.

## Kernel evaluation depth

The checks evaluate the search inside `decide +kernel`, so its definitions are written for the
kernel's lazy evaluation, where a term is reduced only when a match or a `Nat` operation needs its
value, and a reduced term is remembered for the rest of the check. The evaluation depth is how many
such needs are pending at once. Three choices in the definitions bound it.

- **No `length`.** The merge fuel is the constant `listFuel`. A fuel `xs.length + ys.length` would
  need the length of every list, one pending addition per pair.
- **Balanced sort.** A layer's successors are sorted by `sortByCode`, a bottom-up merge sort of
  depth `⌈log₂ m⌉`. Forcing one cell of its result needs one cell of each of the two runs under it,
  so at most `⌈log₂ m⌉` merges are pending. The former `foldl insertByCode` built a chain of `m`
  inserts, and forcing its first cell needed all of them.
- **Strict layers.** Before the next layer is computed, `ready` walks the new layer and the merged
  `seen` list and forces every cell, every code and every table state. A successor's state and table
  state are computed from its parent's, and the parent was forced one layer earlier. `newByCode` and
  `mergeByCode` read cells of `seen` and of the new layer that were forced in the same way. So no
  forcing chain crosses a layer. Without the walk, the table state of a pair `k` layers deep was a
  chain of `k` pending six-bit table scans back to the start pair. Such a chain made the ALIGN chunk
  `align_scan1` exceed the kernel's depth (uis2-57): rows 64-127 are deep pairs, and their ancestors
  were not forced in that check.

So forcing any value of the search nests `O(log m)` merges, plus one six-bit table scan from a
forced table state, plus a constant. The bound does not depend on the number of layers (`48` for the
scans, `353` for `BFQ.qReach`) or on the number of pairs (up to `2904`), nor on the order in which a
check asks for the cells. `ready` is always `true` (`ready_eq_true`), so the walk does not change
the result.

`reachCodes` is `@[irreducible]`, so the elaborator does not evaluate the search when it unifies two
names of the same computed table. The seven sibling instances transfer the `BF` checks; before this
attribute, elaborating those transfers unfolded `BF.alignCode` into the search and reached
`maxRecDepth`.

`.tilecc/rebuild/tables/gen_round5_bf_codes.py` mirrors these definitions and checked that they give
the former literal tables (ALIGN 129, PACE 49, SELECT 81, OUT 455 codes per side; at most 48 layers)
entry for entry.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Checker.IndexTree
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Select.TraceTable (Rec recTree)
open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Reach

variable {σ : Type} (code : σ → ℕ)

/-- The fuel of the list merges: more steps than any merge takes (the lists have at most a few
thousand pairs). A constant, so no `length` is evaluated. -/
def listFuel : ℕ := 65536

/-- The pairs of the sorted list `xs` whose code does not occur in the sorted list `ys` (`fuel`
bounds the total length). -/
def newByCode : ℕ → List (σ × ℕ) → List (σ × ℕ) → List (σ × ℕ)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
      if code x.1 < code y.1 then x :: newByCode f xs (y :: ys)
      else if code x.1 = code y.1 then newByCode f xs ys
      else newByCode f (x :: xs) ys

/-- Merge two lists sorted by code (`fuel` bounds the total length). -/
def mergeByCode : ℕ → List (σ × ℕ) → List (σ × ℕ) → List (σ × ℕ)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
      if code x.1 ≤ code y.1 then x :: mergeByCode f xs (y :: ys)
      else y :: mergeByCode f (x :: xs) ys

/-- Merge two lists sorted by code, one pair per code; on equal codes the pair of the left list
stays (it was listed first) (`fuel` bounds the total length). -/
def unionByCode : ℕ → List (σ × ℕ) → List (σ × ℕ) → List (σ × ℕ)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
      if code x.1 < code y.1 then x :: unionByCode f xs (y :: ys)
      else if code x.1 = code y.1 then x :: unionByCode f xs ys
      else y :: unionByCode f (x :: xs) ys

/-- One pass of the bottom-up merge sort: neighbouring runs merged. -/
def unionPass : List (List (σ × ℕ)) → List (List (σ × ℕ))
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => unionByCode code listFuel xs ys :: unionPass rest

/-- Passes until one run is left (`fuel` bounds the passes). -/
def unionRuns : ℕ → List (List (σ × ℕ)) → List (σ × ℕ)
  | 0, runs => runs.flatten
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | n + 1, xs :: ys :: rest => unionRuns n (unionPass code (xs :: ys :: rest))

/-- **Sort by code, one pair per code, the first listed pair of each code staying**: a bottom-up
merge sort (`unionRuns` from singleton runs; `32` passes sort `2 ^ 32` pairs). The result is a
balanced tree of `unionByCode` of depth `⌈log₂ m⌉` over the `m` pairs, so forcing any cell nests
`O(log m)` merges. It is the list `foldl (insertByCode code) []` built, without the `m`-deep chain
of inserts that fold leaves. -/
def sortByCode (l : List (σ × ℕ)) : List (σ × ℕ) :=
  unionRuns code 32 (l.map fun x => [x])

/-- **Forces a layer**: every cell, every code and every table state of the list (always `true`,
`ready_eq_true`). `List.all` puts the recursive call in tail position of `&&`, so the walk itself
does not nest (as the 5808-row `data_opts` walk of the certificates). -/
def ready (l : List (σ × ℕ)) : Bool :=
  l.all fun x => Nat.ble 0 (code x.1 + x.2)

/-- **The reachable pairs**, layer by layer: `seen` (sorted by code) and the last layer `frontier`;
the next layer is the successors of the frontier not seen yet, sorted by code with the first pair of
each code. Stops when a layer is empty or the fuel is spent. The layer is forced (`ready`) before
the next one is computed.

`@[irreducible]`: only the kernel evaluates the search (inside `decide +kernel`). The elaborator
never unfolds it, so a unification between two names of the same computed table (`BF1e.alignCode`
and `BFTable.bf0e.alignCode`, both `BF.alignCode`) cannot fall into evaluating the search; the
lemmas about it use its equations (`reachCodes_sound`). -/
@[irreducible] def reachCodes (succ : σ × ℕ → List (σ × ℕ)) : ℕ → List (σ × ℕ) → List (σ × ℕ) →
    List (σ × ℕ)
  | 0, seen, _ => seen
  | f + 1, seen, frontier =>
      let new := newByCode code listFuel (sortByCode code (frontier.flatMap succ)) seen
      if new.isEmpty then seen
      else
        let seen' := mergeByCode code listFuel seen new
        if ready code new && ready code seen' then reachCodes succ f seen' new else seen'

end Reach

/-- The fuel of the code tables: more layers than any BF scan needs (at most `48`). -/
def reachFuel : ℕ := 64

section Scans

variable {σ : Type} (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool) (alpha : List Sym) (t : T Rec)

/-- The successors of a pair under a wrapped scan: every admissible symbol of the alphabet, with the
table state after reading its encoding. -/
def scanSucc (x : σ × ℕ) : List (σ × ℕ) :=
  alpha.filterMap fun s =>
    if adm x.1 s then some ((step x.1 s).2, (tableScanT t x.2 (symBitsF s)).1) else none

/-- **The code table of a wrapped scan**: the pairs reachable from `(q0, table state after the
header bit)`. -/
def scanReach (D : Data) (K : KeyCode σ) (start : ℕ) (q0 : σ) : List (σ × ℕ) :=
  reachCodes K.code (scanSucc step adm alpha (recTree D)) reachFuel
    [(q0, (D.pick start true false).2)] [(q0, (D.pick start true false).2)]

end Scans

/-- The successors of a SELECT pair: every symbol the grammar accepts, under either act `selectStep`
accepts, with the table state after reading its encoding under that act. -/
def selSucc (alpha : List Sym) (t : T Rec) (x : (Ph × (Bool × Bool × Bool × Bool)) × ℕ) :
    List ((Ph × (Bool × Bool × Bool × Bool)) × ℕ) :=
  alpha.flatMap fun s => [Act.skip, Act.take].filterMap fun a =>
    if phStep x.1.1 s = phBad then none
    else (selectStep (fun _ => a) (canon x.1.2) s).map fun r =>
      ((phStep x.1.1 s, sig r.2), (tableScanT t x.2 ((encF s).map fun b => (b, isTake a))).1)

/-- **The SELECT code table**: the pairs reachable from `((ph0, no signature), table state after the
header bit)`. -/
def selReach (alpha : List Sym) (D : Data) (K : KeyCode (Ph × (Bool × Bool × Bool × Bool)))
    (start : ℕ) :
    List ((Ph × (Bool × Bool × Bool × Bool)) × ℕ) :=
  reachCodes K.code (selSucc alpha (recTree D)) reachFuel
    [((ph0, (false, false, false, false)), (D.pick start true false).2)]
    [((ph0, (false, false, false, false)), (D.pick start true false).2)]

end Tile.Construction.Select.Select
