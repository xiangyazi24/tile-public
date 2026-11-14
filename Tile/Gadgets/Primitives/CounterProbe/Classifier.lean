/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.ClassifierCore
public import Tile.Gadgets.Primitives.CounterProbe.ClassifierSameColumn
public import Tile.Gadgets.Primitives.CounterProbe.ClassifierAdjacentColumn
public import Tile.Gadgets.Primitives.CounterProbe.ClassifierConsecutiveRow
public import Tile.Gadgets.Primitives.CounterProbe.ClassifierDiagonal
public import Tile.Gadgets.Primitives.CounterProbe.ClassifierBodyEquality

@[expose] public section


/-!
# The contact classifier of the counter column

This module declares no new mathematics. It is the **facade** of the classifier:
importing it brings in the placement-invariance core and all four exhaustive
phase-contact ledgers, which live one to a module so that each can be checked on
its own. Everything below is stated in the namespace
`Tile.Gadgets.CounterProbe.Classifier`.

**Certified reimplementation, not a transcription.** No coordinate table for the
counter appears in Meunier et al. §4.2.3 or its delegated references. No paper
erratum is claimed.

## What the classifier is for

`Geometry.lean` generates the twenty-six cells of one reader/writer column and
proves that consecutive cells are grid-adjacent. Two cells of the plan can also
be adjacent *without* being consecutive on the route. Such a pair is not a
geometric error, but it is a proof obligation for the tile layer: at every such
contact the two facing ports must be nonbinding, or the target must already be
occupied at the relevant prefix. Otherwise a schedule could take the contact as
a shortcut and skip part of the route, which at temperature one is exactly how a
construction loses its determinism.

A list of contacts is therefore not enough. What a port audit needs is the
guarantee that the list is **complete**, and that is what the four ledgers give:
each is an `iff` quantified over arbitrary phases, so it decides every phase
pair rather than confirming a chosen few.

## The layers

| module | content |
| --- | --- |
| `ClassifierCore` | translation and equality reductions, `OffContact`, phase offsets |
| `ClassifierSameColumn` | `sameColumn_contact_iff` |
| `ClassifierAdjacentColumn` | `adjacentColumn_contact_iff` |
| `ClassifierConsecutiveRow` | `consecutiveRow_contact_iff` |
| `ClassifierDiagonal` | diagonal no-contact and distinctness theorems |
| `ClassifierBodyEquality` | `adjacentColumn_ne`, `consecutiveRow_ne` |

The ledger modules are the expensive ones to check, so the two coupled
distinctness theorems are kept out of them: they are structural window
arguments, share none of the ledger machinery, and belong with the equality
question rather than with contact enumeration.

The core is what makes the ledgers finite. Contact questions are asked for
arbitrary columns `i` and rows `r`, but they must not *depend* on `i` and `r`:
placement at a column and row is a lattice translation, and grid adjacency is
exactly translation-invariant, so every question reduces to the same question
about the fixed twenty-six-entry offset table of `Incidence.lean`.

## The four ledgers

| relative position of the two cells | contacts |
| --- | --- |
| one column, `a + 1 < b` | fifteen fixed pairs; `1–14`, `2–17` iff the bits differ |
| columns `i`, `i + 1` | `25–0`, `24–15`; `21–12`, `23–14` iff outputs agree |
| coupled rows `r`, `r + 1` | six fixed pairs and five output-equality pairs |
| one column *and* one row apart, either diagonal | none, and no shared cell either |

The six fixed coupled-row pairs are `5–4`, `13–0`, `15–0`, `16–3`,
`18–3`, and `24–25`. The five conditional pairs are `9–8`, `13–14`,
`18–17`, `20–7`, and `21–22`; each occurs exactly when the next row's output
bit equals the shared bit handed to it by the preceding row.

Three of these are semantically load-bearing rather than merely tolerated.
`25–0` is the intended positive route edge from one column's exit to the next
column's hub, and its two facing ports must bond. `13–0` and `15–0` are the
occupancy selectors: the written bump blocks one `z` door of the hub that reads
it, and the guard blocks that hub's outward end-of-word door. Their face rule is
asymmetric — blocker side blank, hub side active — so selection happens by
occupancy, not by a mismatch on both sides. Every other listed pair is a face
obligation to be sealed.

## Why these four exhaust the geometry

Two cells of the generated body lie in one column, in adjacent columns of one
row, in one column of consecutive rows, in a diagonal position, or two or more
columns or rows apart. The last case is already closed without case analysis by
the window arguments of `Geometry.lean`
(`columnPath_disjoint_of_column_gap`, `columnPath_not_adjacent_of_column_gap`
and their row counterparts). The four ledgers close the rest. A tile-face
argument that seals every pair listed above, and that consumes the route's own
consecutive edges, has therefore accounted for every way two cells of the
construction can touch.

Consecutive phases `b = a + 1` are deliberately outside the same-column ledger.
They are the route's own edges, already classified by
`Geometry.columnPath_isChain`, and they must bond rather than be sealed.

## The equality half, and the global `Nodup`

Adjacency is one of two questions a generated row asks. The other is where two
cells *coincide*, because the plan's positions must be `Nodup`, and the same
case division answers it:

| relative position | distinctness |
| --- | --- |
| one column | `Incidence.columnCell_injective` |
| columns `i`, `i + 1` of one row | `adjacentColumn_ne` (`ClassifierBodyEquality`) |
| rows `r`, `r + 1` of one column, coupled | `consecutiveRow_ne` (`ClassifierBodyEquality`) |
| either diagonal | `diagonal_ne`, `antidiagonal_ne` (`ClassifierDiagonal`) |
| two or more columns or rows apart | the column-gap and row-gap theorems |

Three of these are pure window arguments — the four-lane and three-plane windows
of `Geometry.lean` separate the cells outright. The consecutive-row case is the
exception, and it is the one that consumes the micro-z band rule: the two rows
really do share a plane, and it is the row handoff that keeps the writing
sweep's band `{σ, 2σ, 3σ}` disjoint from the reading sweep's `{0, -σ}`.

## What the proofs depend on

The proofs are structural throughout: a placement-invariance reduction, the
arithmetic kernel, a phase-offset interface, and then one private slice per
first phase, each splitting only the bits its coordinates actually mention and
reducing every second phase to the generated offsets of
`Incidence.columnOffsets`. The resulting proof terms depend on no generated
table, no external certificate and no decision procedure over phase pairs. The
finite scripts recorded in the the source analysis response were used to fix the design before
these statements were written, and remain regression targets only.
-/
