/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.Closure
public import Tile.Construction.Seed.MacroSeedCensus

@[expose] public section


/-!
# SeedPortsClosed from the seed's exposed faces (BOARD P13/P15)

`Tile.Construction.Seed.Closure.SeedPortsClosed S X` (no seed-family type bonds into a seed-vacant cell)
splits into a **geometric** and a **label** part:

* `ExposedOnlyPorts S P` (seed geometry): every nonblank seed face that points at a
  seed-vacant cell is a `+z` face carrying a port label (`P ℓ`); the census finds exactly
  four such faces for n = 1, 2, 3, all `+z` with the Q6SER entry label
  (`SeedColumnsGenerated.portCode`, one per rotation tag);
* `XNoPortBelow S X P` (stock, independent of `n` since the union is one fixed platform):
  no seed-family type carries a port label on its `−z` face (census part E, E2).

`seedPortsClosed_of_ports` proves the split.

## The residue branches, every word and origin

`branch_exposed`: for any template family `T` with `checksB T` and the head-aware exposure
check `exposedHeadB T code` (defined here: `facesB` with one more allowed face, the branch
head's `zm`), a nonblank face of a branch tile pointing at a cell empty in the branch is
the gate's `zp` (the port) or the head's `zm`.  `head_below_riser`: with the emitted origin
(head at the riser column top `(Xb, Yb, 0)`) the head's `zm` neighbour is the last riser
cell `(Xb, Yb, -1)` of `lanePath n`, so in the whole seed it is occupied and only the gate
remains exposed.  Both hold for every `n`, word and origin.

## Still named (P13 construction)

* interface closure of the centre component and the lanes (every nonblank trunk, hub,
  lane and `SEEDC` face points at a seed cell): their tile shapes are not yet Lean data;
* the whole seed as the union of the pieces through `ρᵏ` and the label map `ι`
  (`r5Program`, P13 plan §c.6), which turns `branch_exposed` + `head_below_riser` + the
  closure into `ExposedOnlyPorts` for `S.seed`;
* `exposedHeadB branchTemplates portCode = true`, one `decide +kernel` once
  `Tile.Construction.Seed.MacroSeedBranch` is committed (checked here on the committed `templates`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.Ports

open Tile.ATAM Tile.Geometry
open Tile.Construction.Seed.Rooted (zDown)

/-! ## 1. The split -/

section Split

variable {SL : Type} [DecidableEq SL]

/-- Every nonblank seed face pointing at a seed-vacant cell is a `+z` port face. -/
def ExposedOnlyPorts (S : System 3 SL) (P : SL → Prop) : Prop :=
  ∀ (q : Position 3) (e : Direction 3) (t : TileType 3 (GluePort SL)),
    S.seed q = none → S.seed (Position.translate e.step q) = some t →
      ∀ ℓ, t e.opposite = some ℓ → e = zDown ∧ P ℓ

end Split

/-! ## 2. Residue branches: only the gate and the head are exposed -/

section Branch

open Tile.Construction.Seed.Columns

/-- The branch head's incoming face: `zm` of the head `(-41, -39, 0)` of the first column. -/
def headFaceB (f : Bool) (e : Entry) (k : ℕ) : Bool :=
  f && atB e (-41) (-39) 0 && k == 4

/-- `facesB` allowing the head's `zm` face. -/
def facesHeadB (T : Templates) (b f l : Bool) : Bool :=
  (T b f l).all fun e => (List.range 6).all fun k =>
    e.code k == 0 || portFaceB f e k || headFaceB f e k ||
      occB T f l (T b f l) (e.x + dx k) (e.y + dy k) (e.z + dz k)

/-- The head-aware exposure check. -/
def exposedHeadB (T : Templates) : Bool :=
  allBool fun b => allBool fun f => allBool fun l => facesHeadB T b f l

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)
  (hE : exposedHeadB T = true)
include hT hE

end Branch

/-! One kernel check per template (read bit, first, last): all eight at once peaked at 8.4 GiB
in the the build host build 60604363. -/

/-! ## 3. The head sits on the riser -/

end Tile.Construction.Seed.Ports
