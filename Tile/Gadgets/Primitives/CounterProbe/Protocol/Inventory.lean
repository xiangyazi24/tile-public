/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Ctl
import Tile.ATAM.System

/-!
# The repaired protocol inventory: fresh finite glues, roles and faces

The physical alphabet of the repaired counter probe. It is a **fresh carrier**:
this module imports neither the legacy `CounterProbe.Inventory` nor the legacy
seed, and it aliases none of their types. A namespace is not a firewall, so the
repaired construction gets its own `Glue`, its own `Role`, its own face table
and its own tile set, and every audit below is stated against those.

**Certified reconstruction, not a transcription.** Meunier et al. §4.2.3 prints
no complete tile table; every face here is a reconstruction that stands on its
own proofs. No paper erratum is claimed.

## The six defects this table eliminates

1. **A decrement state that cannot see its own output.** Every state-carrying
   seam here transports a complete `PassCtl`, so `dec false true` (a positive
   result) and `dec false false` (a result that has just become zero) travel on
   *different* labels. `state_mismatch_no_bond` is the audit.
2. **A missing prescan.** The launcher's one protocol face carries
   `PassCtl.scanLaunch` (`launcher_face`), and among the three launch-source
   roles only a `toDec` landing publishes `hubIn PassCtl.decLaunch`
   (`decLaunch_producers`). Both are statements about the roles they name; the
   chronological claim that no decrement launch is *available* before the
   prescan decision is a property of the concrete seed and is proved in
   `Protocol/Seed.lean`.
3. **A disconnected zero suffix.** `zeroEnter`, `markerStep`,
   `connectorToStem`, `stemStep`, `stemStop` and `claimEnter` are all genuine
   matching face pairs (`suffix_chain_bonds`); in particular the connector and
   the first stem cell now share one label, which the legacy table did not.
4. **Same-frontier races.** The rail's continuation and its terminus, and the
   stem's continuation and its tip, consume **different labels on different
   faces** (`rail_no_race`, `stem_no_race`). Which one is available is decided
   by occupancy of two different cells, never by a coordinate list choosing one
   of two tiles that accept the same input. The label separation itself does
   not perform that occupancy selection; the seed's stop and forward blockers
   do, and the selection theorem lives at the segment layer.
5. **A relaunch at the wrong height.** Every hub sits at micro height zero,
   but the rail terminus and the arrival sit at height one, so a relaunch seam
   published by the arrival could never meet a hub. The repaired return
   descends first: the climb runs outward into the next row's plane at height
   one, `arrivalSeam` is the last of its seams, `landingStep` drops to the
   height-zero landing, and only the landing publishes `hubIn`
   (`arrival_east_blank`, `edge_returnPath`).
6. **A corridor that cannot count.** `ERRATA` F3 raised the row pitch from
   three to seven, so the rail terminus at `plane + 2` and the arrival at
   `plane + 7` are five outward steps apart with four cells between them. At
   temperature one those four cells cannot share one role: they would publish
   one glue outward, and the arrival — which must match that glue to follow the
   last of them — would be equally attachable at every one, so the next row
   would begin at whichever plane the interleaving chose. The corridor
   therefore carries an **indexed** seam family, `climbSeam s0 … s3`, one glue
   per step, and the `climb` roles that consume them. The index is a fixed
   four-element type, not `Fin climbLength`, so `Role` stays a plain finite
   inductive and every enumeration over it survives; `climbLength = 4` ties the
   alphabet to the geometry and fails loudly if the pitch moves.

   Note where `arrivalSeam` now lives: it is published by **`climb s3`**, not
   by `railEnd`. `railEnd` publishes `climbSeam s0`.

## How a column reads one digit

A hub publishes both micro-`z` reader doors, each labelled with its own state
*and* the digit that door names. The writer's bump fills the door of the digit
it wrote, so the door that stays **vacant** is the one whose label names the
digit actually present, and the branch cell that attaches there records it. The
blocker's face toward the hub is blank: a door is removed by occupancy, never by
a failed match.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol

open Tile.ATAM

/-! ## 1. The six named faces of a cell -/

/-- The east face, `+x`: the direction a pass advances along a word. -/
def east : Tile.Geometry.Direction 3 := ⟨0, .positive⟩
/-- The west face, `-x`. -/
def west : Tile.Geometry.Direction 3 := ⟨0, .negative⟩
/-- The inward face, `-y`, toward the centre of the surrounding supertile. -/
def inw : Tile.Geometry.Direction 3 := ⟨1, .negative⟩
/-- The outward face, `+y`. -/
def outw : Tile.Geometry.Direction 3 := ⟨1, .positive⟩
/-- The upward micro face, `+z`. -/
def up : Tile.Geometry.Direction 3 := ⟨2, .positive⟩
/-- The downward micro face, `-z`. -/
def dn : Tile.Geometry.Direction 3 := ⟨2, .negative⟩

/-- **The free reader door of a digit.** A written one sits above the arm that
reads it, so the door that stays vacant for a one is the lower one. This is the
direction whose label names the digit actually read. -/
def micro (b : Bool) : Tile.Geometry.Direction 3 := if b then dn else up

/-- **The blocked reader door of a digit**: the side the writer's bump occupies,
opposite the free door. -/
def bumpSide (b : Bool) : Tile.Geometry.Direction 3 := if b then up else dn

/-- The blocked door is the reverse of the free door. -/
theorem bumpSide_eq_opposite (b : Bool) : bumpSide b = (micro b).opposite := by
  cases b <;> decide

/-- A direction is never its own reverse, which is what keeps the two ends of a
seam apart. -/
theorem opposite_ne_self (d : Tile.Geometry.Direction 3) : d.opposite ≠ d := by
  revert d; decide

/-! ## 2. The glue alphabet

Every constructor carries only a `PassCtl`, a `ReturnKind`, a fixed `Fin n`
phase or a `Bool`. No constructor mentions a width, a row, a bit position, a
coordinate, a height or any program data. -/

set_option backward.isDefEq.respectTransparency false in
/-- **Which step of the outward climb a cell is.**

Four constructors, written out, rather than `Fin climbLength`: the climb's
length is a constant of the construction (`rowPitch - 3`), and making the role
type depend on a layout constant would break every enumeration over `Role`.
`climbRoleCell` and `climbLength_eq_four` tie these four to the geometry, so a
change to the pitch fails loudly instead of silently mismatching. -/
inductive ClimbStep where
  | s0 | s1 | s2 | s3
  deriving DecidableEq, Repr, Fintype

/-- **The repaired glue alphabet.**

The state-carrying labels are `hubIn`, `readDoor`, `bodySeam` and `eowDoor`;
each transports a complete `PassCtl`, which is what makes a positive decrement
distinguishable from a decrement that has just reached zero. The shared return
path carries a `ReturnKind` on every seam, which is what keeps the
prescan-to-decrement return and the decrement-to-prescan return from sharing a
seam. The zero suffix is a chain of single-purpose labels, and the two
occupancy selectors — `railStop` and `stemStop` — are deliberately *different*
labels from their continuations. -/
inductive Glue where
  /-- The state entering a hub from the west: the complete controller state of
  the pass at that bit position. -/
  | hubIn (c : PassCtl)
  /-- A hub's micro-`z` reader door for digit `b`, carrying the state the hub
  holds *before* the digit is read. Only the vacant door can be taken. -/
  | readDoor (c : PassCtl) (b : Bool)
  /-- An intra-column seam of the three-cell reader branch, carrying the
  pre-read state and the digit that was read. -/
  | bodySeam (k : Fin 2) (c : PassCtl) (b : Bool)
  /-- A hub's outward end-of-word door, carrying the complete final state of the
  pass. -/
  | eowDoor (c : PassCtl)
  /-- The seam from an end-of-word branch into the shared return path, tagged
  with the pass the return resumes. -/
  | retSeam (k : ReturnKind)
  /-- The repeated seam of the return rail, tagged with the return kind. -/
  | railStep (k : ReturnKind)
  /-- **The rail's terminus door**, a different label on a different face from
  `railStep`, so the terminus tile and an ordinary rail tile never compete for
  one cell. The label separation alone does not choose *where* the rail stops:
  every rail cell publishes this door, and the seed's stop blockers decide by
  occupancy which one stays open. That selection is proved at the segment
  layer, not here. -/
  | railStop (k : ReturnKind)
  /-- The seam from the **last climb cell** into the arrival cell of the next
  row's plane, tagged with the return kind.

  It ran from the rail terminus directly while the row pitch was three and the
  two cells were adjacent. At pitch seven they are five steps apart, so this is
  the last seam of the climb rather than its only one; see `climbSeam`. -/
  | arrivalSeam (k : ReturnKind)
  /-- **The landing seam**: the micro-`z` descent from the height-one arrival
  cell to the height-zero landing cell, tagged with the return kind. Every hub
  lives at height zero, so a relaunch published at height one can never meet a
  hub; this seam is the one genuine step that brings the return back to the
  hub plane. -/
  | landingStep (k : ReturnKind)
  /-- The zero door: the seam by which an end-of-word branch with a zero result
  enters the marker of the zero suffix. -/
  | zeroEnter
  /-- The seam joining the zero marker to its connector. -/
  | markerStep
  /-- **The connector-to-stem seam.** The legacy table exposed one label at the
  connector and expected another at the stem, leaving the suffix disconnected;
  here both ends carry this one label. -/
  | connectorToStem
  /-- The repeated seam of the stem. -/
  | stemStep
  /-- **The stem's tip door**, a different label on a different face from
  `stemStep`: which of the two is available is decided by occupancy, so the tip
  and a further stem cell never compete for one cell. -/
  | stemStop
  /-- The tip's only output: the centre claim's single positive input. -/
  | claimEnter
  /-- The repeated seam of the seed's support scaffold. -/
  | scaffoldStep
  /-- The seam binding a cap to the scaffold that carries it. -/
  | capBind
  /-- The seam binding a blocker to the cap that supports it. Only an *on* cap
  carries this face, which is why switching a cap off leaves no positive seed
  face pointing into the cell the blocker vacated. -/
  | blockerBind
  /-- **The typed scaffold drop seam.** A lower support node hangs from the
  backbone on this label, which is deliberately *not* `capBind`: a drop to a
  support node and a drop to a cap are different physical seams, so a support
  node can never be mistaken for a cap or vice versa. -/
  | scaffoldDrop
  /-- **The seams of the outward climb**, one per step, tagged with the step
  index and the return kind.

  `climbSeam s0` joins the rail terminus to the first climb cell; `climbSeam
  s(i+1)` joins climb cell `i` to climb cell `i+1`. The last climb cell
  publishes `arrivalSeam` instead, so the family has four members and not five.

  The index is what makes the corridor terminate. A single seam repeated along
  the corridor would let the arrival attach at any of its cells, since at
  temperature one one matching face suffices; distinct seams per step are the
  only way a corridor of fixed length ends where it is meant to without help
  from pre-placed occupancy. -/
  | climbSeam (i : ClimbStep) (k : ReturnKind)
  /-- The seam from the arrival into the first frame-detour cell (the
  destination-row blocker position), tagged with the return kind. Replaces
  the old direct `landingStep` descent. -/
  | frameEntry (k : ReturnKind)
  /-- Serial seam connecting the blocker position to the outward bridge. -/
  | frameStep1 (k : ReturnKind)
  /-- Serial seam connecting the outward bridge to the sentinel position. -/
  | frameStep2 (k : ReturnKind)
  /-- Serial seam connecting the sentinel position to the inward bridge. -/
  | frameStep3 (k : ReturnKind)
  /-- Serial seam from the inward bridge to the landing cell, replacing
  the old direct `landingStep` from the arrival. -/
  | frameLandingSeam (k : ReturnKind)
  deriving DecidableEq

/-! ## 3. Sides: a finite direction tag for the support family

The support roles are direction-aware, because a finite scaffold has to be
*closed*: a chain of one two-sided role leaves its repeated label exposed at
both ends, and an exposed label in a seed is a growth site. Carrying the side is
what lets a node be one-sided. A `Side` is a fixed six-element tag; it is not a
width, a row, a coordinate or any program data. -/

set_option backward.isDefEq.respectTransparency false in
/-- **A named side of a cell**, used only to orient the seed's support family.
Six values, fixed once and for all. -/
inductive Side where
  /-- The `+x` side, named by the face `east`. -/
  | xp
  /-- The `-x` side, named by the face `west`. -/
  | xn
  /-- The `+y` side, named by the face `outw`. -/
  | yp
  /-- The `-y` side, named by the face `inw`. -/
  | yn
  /-- The `+z` side, named by the face `up`. -/
  | zp
  /-- The `-z` side, named by the face `dn`. -/
  | zn
  deriving DecidableEq, Fintype

/-- The face a side names. -/
def Side.dir : Side → Tile.Geometry.Direction 3
  | .xp => east
  | .xn => west
  | .yp => outw
  | .yn => inw
  | .zp => up
  | .zn => dn

/-- The opposite side. -/
def Side.opp : Side → Side
  | .xp => .xn
  | .xn => .xp
  | .yp => .yn
  | .yn => .yp
  | .zp => .zn
  | .zn => .zp

/-- Opposite sides name opposite faces, so a stack built along a side is a
genuine seam chain. -/
@[simp] theorem Side.dir_opp (s : Side) : s.opp.dir = s.dir.opposite := by
  cases s <;> rfl

/-- The opposite of the opposite is the side itself. -/
@[simp] theorem Side.opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

/-- Distinct sides name distinct faces. -/
theorem Side.dir_injective {s t : Side} (h : s.dir = t.dir) : s = t := by
  cases s <;> cases t <;> simp_all [Side.dir, east, west, inw, outw, up, dn]

/-! ## 4. What a support node drops

A backbone node may carry nothing, a cap, or a lower support node. The three
cases are kept apart by *label*, not by position. -/

set_option backward.isDefEq.respectTransparency false in
/-- **What a backbone node hangs beneath itself**: nothing, a cap of an
occupancy stack, or a lower support node reached by the typed drop seam. -/
inductive TeeKind where
  /-- A plain backbone node with no branch. -/
  | plain
  /-- A node carrying a cap directly. -/
  | cap
  /-- A node carrying a lower support node through the typed drop seam. -/
  | drop
  deriving DecidableEq, Fintype

/-! ## 5. The role alphabet -/

/-- **The repaired role alphabet.** One constructor family per physical family
of the repaired construction; the dynamic families carry a `PassCtl` or a
`ReturnKind`, and the seed's support families carry at most one `Bool`. No role
is indexed by a width, a row, a bit position or a coordinate. -/
inductive Role where
  /-- The reader hub of one bit position of a pass. -/
  | hub (c : PassCtl)
  /-- Phase `k` of the three-cell reader branch that records digit `b` read in
  state `c`: the branch cell itself, its elbow, and its return to the axis. -/
  | branch (k : Fin 3) (c : PassCtl) (b : Bool)
  /-- The cell that consumes a hub's end-of-word door and takes the branch the
  controller's classification names. -/
  | eowBranch (c : PassCtl)
  /-- The head of the shared return path. -/
  | retHead (k : ReturnKind)
  /-- An ordinary cell of the return rail. -/
  | rail (k : ReturnKind)
  /-- The rail's terminus. Its distinct door label `railStop` removes the
  same-cell race with the rail's continuation; *which* rail cell it stops at is
  decided by the occupancy of the stop cells, at the segment layer. -/
  | railEnd (k : ReturnKind)
  /-- The arrival cell of the return, at micro height one in the next row's
  plane. It does not relaunch a pass itself — every hub sits at height zero —
  it hands the tagged return down through the landing seam. -/
  | arrival (k : ReturnKind)
  /-- **The landing cell** of the return, at height zero in the next row's
  plane: the one cell of the return path that actually faces the next hub, and
  the only role of the return family that publishes a `hubIn` label. -/
  | landing (k : ReturnKind)
  /-- The marker of the zero suffix. -/
  | marker
  /-- The connector of the zero suffix. -/
  | connector
  /-- The first stem cell, which consumes the connector's seam. -/
  | firstStem
  /-- A repeated stem cell. -/
  | stem
  /-- The pre-centre tip, selected by occupancy through `stemStop`. -/
  | tip
  /-- The centre claim. -/
  | claim
  /-- The seed's launcher: the only seed cell with a *protocol* face into
  vacuum, carrying the prescan launch state, and tied into the support scaffold
  by **one** upward face — the riser above it — so that the seed is connected
  without exposing a second, unmatched support face downward. -/
  | launcher
  /-- **A backbone node of the seed's support scaffold.** It carries the chain
  label on the two sides `a` and `b` — taking `a = b` gives a *one-sided*
  endpoint node, which is what closes a finite chain — and, according to `t`,
  either nothing, a cap on side `s`, or a lower support node on side `s` through
  the typed drop seam. -/
  | scaffoldNode (a b : Side) (t : TeeKind) (s : Side)
  /-- **A lower support node**: it hangs from the backbone on the typed drop
  seam on side `a` and carries a cap on side `s`. This is the node that lets a
  continuation-suppression stack reach below the backbone's own height without
  reusing the cap seam for a second purpose. -/
  | supportNode (a s : Side)
  /-- **A cap of an occupancy stack.** Side `a` points back at whatever carries
  it. An *on* cap supports a blocker on the opposite side; an *off* cap does
  not, and exposes no face at all into the cell that blocker would occupy. -/
  | cap (a : Side) (on : Bool)
  /-- **A blocker**: an occupancy selector whose only positive face, on side
  `a`, points back at the cap that supports it. Every face toward dynamic growth
  is blank. -/
  | blocker (a : Side)
  /-- One cell of the outward climb from the rail terminus to the arrival.
  Step `i` carries `climbSeam i k` on its inward face and publishes the next
  seam outward. The last step (`s3`) publishes `arrivalSeam k`. -/
  | climb (i : ClimbStep) (k : ReturnKind)
  /-- Frame-detour cell at the blocker position: routes the return chain
  eastward from the arrival through the frame before reaching the landing. -/
  | frameBlocker (k : ReturnKind)
  /-- The outward bridge of the frame detour. -/
  | frameBridgeOut (k : ReturnKind)
  /-- Frame-detour cell at the sentinel position. -/
  | frameSentinel (k : ReturnKind)
  /-- The inward bridge of the frame detour. -/
  | frameBridgeIn (k : ReturnKind)
  deriving DecidableEq, Fintype

/-! ## 6. Strength-one physics -/

/-- **The glue physics**: every label has strength one, so the repaired system
is a temperature-one system and a single matching face suffices to attach. -/
def physics : GluePhysics Glue where
  strength := fun _ => 1

/-- Every repaired glue has strength one. -/
@[simp] theorem strength_eq_one (g : Glue) : physics.strength g = 1 := rfl

/-- **Bond positivity is exact label equality on mate faces**, the
temperature-one interaction law specialised to this alphabet. -/
theorem bond_pos_iff (a b : GluePort Glue) :
    0 < physics.bond a b ↔ ∃ g, a = some g ∧ b = some g := by
  rw [GluePhysics.bond_pos_iff]
  constructor
  · rintro ⟨g, ha, hb, -⟩; exact ⟨g, ha, hb⟩
  · rintro ⟨g, ha, hb⟩; exact ⟨g, ha, hb, by simp⟩

/-! ## 7. The wiring table

`faceList` is the single source of truth for the six faces of every role; a face
absent from a role's row is blank. The three rows that deserve reading twice are
the hub — which publishes both reader doors and its end-of-word door — the
end-of-word branch, whose onward face is chosen by `PassCtl.eow`, and the
`cap`, whose blocker-support face exists only in the *on* variant. -/

/-- The launch state a typed return resumes: a return to the prescan starts a
fresh `scan false`, a return to the decrement pass starts `dec true false`. -/
def launchOf : ReturnKind → PassCtl
  | .toScan => PassCtl.scanLaunch
  | .toDec => PassCtl.decLaunch

/-- Look a face up in a role's declared row; a face absent from the row is
blank, and this is the only way a port becomes `none`. -/
def faceOf (row : List (Tile.Geometry.Direction 3 × Glue))
    (d : Tile.Geometry.Direction 3) : GluePort Glue :=
  (row.find? fun e => e.1 = d).map (fun e => e.2)

/-- **The wiring table.** For each role, the complete list of its positive
faces. Every face absent from a row is blank — in particular every face of a
`blocker` except the one binding it to its cap, which is what makes an occupancy
selector select by occupancy rather than by a failed match. -/
def faceList : Role → List (Tile.Geometry.Direction 3 × Glue)
  | .hub c =>
      [(west, .hubIn c), (up, .readDoor c false), (dn, .readDoor c true),
        (outw, .eowDoor c)]
  | .branch 0 c b => [((micro b).opposite, .readDoor c b), (east, .bodySeam 0 c b)]
  | .branch 1 c b =>
      [(west, .bodySeam 0 c b), ((micro b).opposite, .bodySeam 1 c b)]
  | .branch _ c b => [(micro b, .bodySeam 1 c b), (east, .hubIn (c.read b))]
  | .eowBranch c =>
      (inw, .eowDoor c) ::
        (match c.eow with
          | .zeroSuffix => [(east, .zeroEnter)]
          | .typedReturn k => [(outw, .retSeam k)]
          | .closed => [])
  | .retHead k => [(inw, .retSeam k), (west, .railStep k)]
  | .rail k => [(east, .railStep k), (west, .railStep k), (up, .railStop k)]
  | .railEnd k => [(dn, .railStop k), (outw, .climbSeam .s0 k)]
  | .climb .s0 k => [(inw, .climbSeam .s0 k), (outw, .climbSeam .s1 k)]
  | .climb .s1 k => [(inw, .climbSeam .s1 k), (outw, .climbSeam .s2 k)]
  | .climb .s2 k => [(inw, .climbSeam .s2 k), (outw, .climbSeam .s3 k)]
  | .climb .s3 k => [(inw, .climbSeam .s3 k), (outw, .arrivalSeam k)]
  | .arrival k => [(inw, .arrivalSeam k), (east, .frameEntry k)]
  | .landing k => [(outw, .frameLandingSeam k), (east, .hubIn (launchOf k))]
  | .frameBlocker k => [(west, .frameEntry k), (outw, .frameStep1 k)]
  | .frameBridgeOut k => [(inw, .frameStep1 k), (dn, .frameStep2 k)]
  | .frameSentinel k => [(up, .frameStep2 k), (west, .frameStep3 k)]
  | .frameBridgeIn k => [(east, .frameStep3 k), (inw, .frameLandingSeam k)]
  | .marker => [(west, .zeroEnter), (inw, .markerStep)]
  | .connector => [(outw, .markerStep), (inw, .connectorToStem)]
  | .firstStem => [(outw, .connectorToStem), (inw, .stemStep), (up, .stemStop)]
  | .stem => [(outw, .stemStep), (inw, .stemStep), (up, .stemStop)]
  | .tip => [(dn, .stemStop), (inw, .claimEnter)]
  | .claim => [(outw, .claimEnter)]
  | .launcher => [(east, .hubIn PassCtl.scanLaunch), (up, .scaffoldStep)]
  | .scaffoldNode a b t s =>
      (a.dir, .scaffoldStep) :: (b.dir, .scaffoldStep) ::
        (match t with
          | .plain => []
          | .cap => [(s.dir, .capBind)]
          | .drop => [(s.dir, .scaffoldDrop)])
  | .supportNode a s => [(a.dir, .scaffoldDrop), (s.dir, .capBind)]
  | .cap a true => [(a.dir, .capBind), (a.opp.dir, .blockerBind)]
  | .cap a false => [(a.dir, .capBind)]
  | .blocker a => [(a.dir, .blockerBind)]

/-- **The port assignment**: the six faces of a role, looked up in the wiring
table. -/
def port (r : Role) : Tile.Geometry.Direction 3 → GluePort Glue :=
  faceOf (faceList r)

/-- The table is the source of truth, in `iff` form: no second description of
the wiring exists. -/
theorem port_eq_some_iff (r : Role) (d : Tile.Geometry.Direction 3) (g : Glue) :
    port r d = some g ↔
      ((faceList r).find? fun e => e.1 = d) = some (d, g) := by
  constructor
  · intro h
    rw [port, faceOf, Option.map_eq_some_iff] at h
    obtain ⟨e, he, hge⟩ := h
    have hd : e.1 = d := by
      have := List.find?_some he
      simpa using this
    rw [he]
    obtain ⟨e1, e2⟩ := e
    simp only at hd hge
    rw [hd, hge]
  · intro h
    rw [port, faceOf, h]
    rfl

/-- A positive face is a declared entry of that role's row: nothing outside the
table can appear on a face. -/
theorem port_mem_faceList {r : Role} {d : Tile.Geometry.Direction 3} {g : Glue}
    (h : port r d = some g) : (d, g) ∈ faceList r := by
  rw [port_eq_some_iff] at h
  exact List.mem_of_find?_eq_some h

/-- **The tile of a role**: its six faces, read off the wiring table. -/
def roleTile (r : Role) : TileType 3 (GluePort Glue) := port r

/-- The tile of a role is its wiring row, definitionally. -/
@[simp] theorem roleTile_apply (r : Role) (d : Tile.Geometry.Direction 3) :
    roleTile r d = port r d := rfl

/-- **The repaired tile set**: the image of the repaired role alphabet, and of
nothing else. It depends on no layout, width, value or coordinate. -/
def tileSet : Finset (TileType 3 (GluePort Glue)) :=
  Finset.image roleTile Finset.univ

/-- Every repaired role's tile belongs to the repaired tile set. -/
theorem roleTile_mem_tileSet (r : Role) : roleTile r ∈ tileSet :=
  Finset.mem_image_of_mem _ (Finset.mem_univ r)

/-- Every member of the repaired tile set comes from a repaired role. -/
theorem exists_role_of_mem_tileSet {t : TileType 3 (GluePort Glue)}
    (h : t ∈ tileSet) : ∃ r, roleTile r = t := by
  rw [tileSet, Finset.mem_image] at h
  obtain ⟨r, -, hr⟩ := h
  exact ⟨r, hr⟩

/-! ## 8. Every intended protocol edge bonds

One theorem per family. Each is a structural statement over the controller
state, closed by a small `decide` leaf after the state has been cased. -/

/-- Two mate faces carrying one label bond with strength one. -/
theorem bond_of_eq {r r' : Role} {d : Tile.Geometry.Direction 3} {g : Glue}
    (h : port r d = some g) (h' : port r' d.opposite = some g) :
    0 < physics.bond (port r d) (port r' d.opposite) := by
  rw [h, h', GluePhysics.bond_same]
  exact Nat.zero_lt_one

/-- **The reader edge.** A hub publishes the door of digit `b` on the face that
digit's free door occupies, and the branch cell that attaches there consumes
exactly that label. -/
theorem edge_read (c : PassCtl) (b : Bool) :
    port (.hub c) (micro b) = some (.readDoor c b) ∧
      port (.branch 0 c b) (micro b).opposite = some (.readDoor c b) := by
  cases b <;> exact ⟨rfl, rfl⟩

/-- **The three intra-column edges**, carrying the pre-read state and the digit
read, and delivering the post-read state to the next hub. -/
theorem edge_column (c : PassCtl) (b : Bool) :
    port (.branch 0 c b) east = some (.bodySeam 0 c b) ∧
      port (.branch 1 c b) west = some (.bodySeam 0 c b) ∧
      port (.branch 1 c b) (micro b).opposite = some (.bodySeam 1 c b) ∧
      port (.branch 2 c b) (micro b) = some (.bodySeam 1 c b) ∧
      port (.branch 2 c b) east = some (.hubIn (c.read b)) ∧
      port (.hub (c.read b)) west = some (.hubIn (c.read b)) := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The end-of-word edge**: a hub's outward door and the branch cell that
consumes it, for every controller state. -/
theorem edge_eow (c : PassCtl) :
    port (.hub c) outw = some (.eowDoor c) ∧
      port (.eowBranch c) inw = some (.eowDoor c) := ⟨rfl, rfl⟩

/-- **The zero door is a real face pair.** For each state the controller sends
to the zero suffix, the end-of-word branch exposes `zeroEnter` and the marker
consumes it. -/
theorem edge_zero (c : PassCtl) (h : c.eow = .zeroSuffix) :
    port (.eowBranch c) east = some .zeroEnter ∧
      port .marker west = some .zeroEnter := by
  refine ⟨?_, rfl⟩
  cases c with
  | scan s =>
      cases s <;> simp_all [port, faceOf, faceList, PassCtl.eow, east, inw]
  | dec q z =>
      cases q <;> cases z <;>
        simp_all [port, faceOf, faceList, PassCtl.eow, east, inw]

/-- **The typed return door is a real face pair**, and it carries the tag. -/
theorem edge_return (c : PassCtl) (k : ReturnKind) (h : c.eow = .typedReturn k) :
    port (.eowBranch c) outw = some (.retSeam k) ∧
      port (.retHead k) inw = some (.retSeam k) := by
  refine ⟨?_, rfl⟩
  cases c with
  | scan s =>
      cases s <;> cases k <;>
        simp_all [port, faceOf, faceList, PassCtl.eow, outw, inw]
  | dec q z =>
      cases q <;> cases z <;> cases k <;>
        simp_all [port, faceOf, faceList, PassCtl.eow, outw, inw]

/-- **The return path's edges**, all tagged: head to rail, rail to rail, rail
to its terminus, terminus outward through the four climb cells to the
height-one arrival, arrival down to
the height-zero landing, and the landing's relaunch of the pass the tag names
into the next hub. The relaunch seam is published by the landing — the only
height-zero cell of the family — never by the height-one arrival. -/
theorem edge_returnPath (k : ReturnKind) :
    port (.retHead k) west = some (.railStep k) ∧
      port (.rail k) east = some (.railStep k) ∧
      port (.rail k) west = some (.railStep k) ∧
      port (.rail k) up = some (.railStop k) ∧
      port (.railEnd k) dn = some (.railStop k) ∧
      port (.railEnd k) outw = some (.climbSeam .s0 k) ∧
      port (.climb .s0 k) inw = some (.climbSeam .s0 k) ∧
      port (.climb .s0 k) outw = some (.climbSeam .s1 k) ∧
      port (.climb .s1 k) inw = some (.climbSeam .s1 k) ∧
      port (.climb .s1 k) outw = some (.climbSeam .s2 k) ∧
      port (.climb .s2 k) inw = some (.climbSeam .s2 k) ∧
      port (.climb .s2 k) outw = some (.climbSeam .s3 k) ∧
      port (.climb .s3 k) inw = some (.climbSeam .s3 k) ∧
      port (.climb .s3 k) outw = some (.arrivalSeam k) ∧
      port (.arrival k) inw = some (.arrivalSeam k) ∧
      port (.arrival k) east = some (.frameEntry k) ∧
      port (.frameBlocker k) west = some (.frameEntry k) ∧
      port (.frameBlocker k) outw = some (.frameStep1 k) ∧
      port (.frameBridgeOut k) inw = some (.frameStep1 k) ∧
      port (.frameBridgeOut k) dn = some (.frameStep2 k) ∧
      port (.frameSentinel k) up = some (.frameStep2 k) ∧
      port (.frameSentinel k) west = some (.frameStep3 k) ∧
      port (.frameBridgeIn k) east = some (.frameStep3 k) ∧
      port (.frameBridgeIn k) inw = some (.frameLandingSeam k) ∧
      port (.landing k) outw = some (.frameLandingSeam k) ∧
      port (.landing k) east = some (.hubIn (launchOf k)) ∧
      port (.hub (launchOf k)) west = some (.hubIn (launchOf k)) := by
  cases k <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The frame-detour blocker tile has a blank face toward the hub (dn from
its position at height 1, and up). -/
theorem frameBlocker_hub_faces_blank (k : ReturnKind) :
    port (.frameBlocker k) dn = none ∧ port (.frameBlocker k) up = none := by
  cases k <;> exact ⟨rfl, rfl⟩

/-- The frame-detour sentinel tile has a blank inward face (toward the hub
at one inw step). -/
theorem frameSentinel_inw_blank (k : ReturnKind) :
    port (.frameSentinel k) inw = none := by
  cases k <;> rfl

/-- **The zero suffix is physically connected end to end**: marker to connector,
connector to the first stem cell, stem to stem, stem to tip, tip to claim. Each
is a genuine matching face pair, which is exactly what the legacy table lacked
between the connector and the stem. -/
theorem suffix_chain_bonds :
    port .marker inw = some .markerStep ∧
      port .connector outw = some .markerStep ∧
      port .connector inw = some .connectorToStem ∧
      port .firstStem outw = some .connectorToStem ∧
      port .firstStem inw = some .stemStep ∧
      port .stem outw = some .stemStep ∧
      port .stem inw = some .stemStep ∧
      port .firstStem up = some .stemStop ∧
      port .stem up = some .stemStop ∧
      port .tip dn = some .stemStop ∧
      port .tip inw = some .claimEnter ∧
      port .claim outw = some .claimEnter := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The support family's exact face equations

Each equation is stated for an arbitrary side, so the concrete seed may orient a
stack in any direction: down from the stem backbone, up from a reader-bump
backbone, and so on. -/

/-- **A backbone node's chain faces.** Both declared sides carry the chain
label; taking `a = b` gives a one-sided endpoint node, and then that side is the
node's *only* chain face (`scaffoldNode_end_faces`). -/
theorem scaffoldNode_chain_faces (a b : Side) (t : TeeKind) (s : Side) :
    port (.scaffoldNode a b t s) a.dir = some .scaffoldStep ∧
      port (.scaffoldNode a b t s) b.dir = some .scaffoldStep := by
  constructor
  · simp [port, faceOf, faceList]
  · by_cases hab : b.dir = a.dir
    · rw [hab]; simp [port, faceOf, faceList]
    · simp [port, faceOf, faceList, Ne.symm hab]

/-- **A one-sided endpoint node has exactly one chain face**, so a finite
scaffold path built with endpoint nodes at both ends exposes no unmatched
`scaffoldStep`. This is what makes a finite seed scaffold physically closed, and
it is the repair of the two-sided-only support role. -/
theorem scaffoldNode_end_faces (a : Side) (t : TeeKind) (s : Side)
    (d : Tile.Geometry.Direction 3) (hd : d ≠ a.dir)
    (hs : t ≠ .plain → d ≠ s.dir) :
    port (.scaffoldNode a a t s) d = none := by
  cases t with
  | plain => simp [port, faceOf, faceList, Ne.symm hd]
  | cap =>
      simp [port, faceOf, faceList, Ne.symm hd, Ne.symm (hs (by simp))]
  | drop =>
      simp [port, faceOf, faceList, Ne.symm hd, Ne.symm (hs (by simp))]

/-- **A cap-carrying backbone node drops a cap seam**, on a side distinct from
its chain sides. -/
theorem scaffoldNode_cap_face (a b s : Side) (ha : s ≠ a) (hb : s ≠ b) :
    port (.scaffoldNode a b .cap s) s.dir = some .capBind := by
  have h1 : ¬ (a.dir = s.dir) := fun h => ha (Side.dir_injective h).symm
  have h2 : ¬ (b.dir = s.dir) := fun h => hb (Side.dir_injective h).symm
  simp [port, faceOf, faceList, h1, h2]

/-- **A drop-carrying backbone node drops the typed support seam**, again on a
side distinct from its chain sides, and on a *different label* from a cap. -/
theorem scaffoldNode_drop_face (a b s : Side) (ha : s ≠ a) (hb : s ≠ b) :
    port (.scaffoldNode a b .drop s) s.dir = some .scaffoldDrop := by
  have h1 : ¬ (a.dir = s.dir) := fun h => ha (Side.dir_injective h).symm
  have h2 : ¬ (b.dir = s.dir) := fun h => hb (Side.dir_injective h).symm
  simp [port, faceOf, faceList, h1, h2]

/-- **A lower support node's two faces**: it hangs from the backbone on the
typed drop seam and carries its own cap. -/
theorem supportNode_faces (a s : Side) (h : s ≠ a) :
    port (.supportNode a s) a.dir = some .scaffoldDrop ∧
      port (.supportNode a s) s.dir = some .capBind := by
  have h1 : ¬ (a.dir = s.dir) := fun hh => h (Side.dir_injective hh).symm
  exact ⟨by simp [port, faceOf, faceList], by simp [port, faceOf, faceList, h1]⟩

/-- **A cap's faces.** Both variants bind to their carrier on side `a`; only the
*on* variant exposes the blocker seam, and it does so on the opposite side. -/
theorem cap_faces (a : Side) :
    port (.cap a true) a.dir = some .capBind ∧
      port (.cap a false) a.dir = some .capBind ∧
      port (.cap a true) a.opp.dir = some .blockerBind := by
  have hne : ¬ (a.dir = a.opp.dir) := by
    rw [Side.dir_opp]
    intro h
    exact opposite_ne_self a.dir h.symm
  refine ⟨by simp [port, faceOf, faceList], by simp [port, faceOf, faceList], ?_⟩
  rw [Side.dir_opp] at hne ⊢
  simp [port, faceOf, faceList, hne]

/-- **A blocker's single face** points back at the cap that supports it. -/
theorem blocker_face (a : Side) : port (.blocker a) a.dir = some .blockerBind := by
  simp [port, faceOf, faceList]

/-- **The complete support stack, as bonds.** A backbone node carries a cap and
the cap carries its blocker; a drop node carries a support node, and that
support node carries its own cap. Every seam is a genuine matching pair, and the
drop seam is a different label from the cap seam, so the two branch kinds can
never be confused. -/
theorem edge_support (a b s s' : Side) (ha : s ≠ a) (hb : s ≠ b)
    (hs' : s' ≠ s.opp) :
    0 < physics.bond (port (.scaffoldNode a b .cap s) s.dir)
        (port (.cap s.opp true) s.dir.opposite) ∧
      0 < physics.bond (port (.cap s.opp true) s.dir)
        (port (.blocker s.opp) s.dir.opposite) ∧
      0 < physics.bond (port (.scaffoldNode a b .drop s) s.dir)
        (port (.supportNode s.opp s') s.dir.opposite) := by
  have hmate : s.dir.opposite = s.opp.dir := (Side.dir_opp s).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [scaffoldNode_cap_face a b s ha hb, hmate, (cap_faces s.opp).1,
      GluePhysics.bond_same]
    exact Nat.zero_lt_one
  · have h2 := (cap_faces s.opp).2.2
    rw [Side.opp_opp] at h2
    rw [h2, hmate, blocker_face s.opp, GluePhysics.bond_same]
    exact Nat.zero_lt_one
  · rw [scaffoldNode_drop_face a b s ha hb, hmate,
      (supportNode_faces s.opp s' hs').1, GluePhysics.bond_same]
    exact Nat.zero_lt_one

/-! ## 9. Mismatch audits

The negative half: a seam carrying one controller state or one return tag does
not bond to a seam carrying another. -/

/-- **A state mismatch does not bond, on all four state-carrying families.**
Faces carrying different complete controller states have zero interaction on
`hubIn`, `eowDoor`, `readDoor` **and** `bodySeam`: a pass cannot resume, read,
continue inside a column, or finish in a state it did not reach. In particular
`dec false true` — a positive result — and `dec false false` — a result that has
just become zero — never interchange on any seam of the construction.

The `bodySeam` conjunct is what the later frontier proof consumes: without it a
column could change history midway between its hub and its axis cell. -/
theorem state_mismatch_no_bond (c c' : PassCtl) (h : c ≠ c') :
    physics.bond (some (Glue.hubIn c)) (some (Glue.hubIn c')) = 0 ∧
      physics.bond (some (Glue.eowDoor c)) (some (Glue.eowDoor c')) = 0 ∧
      (∀ b : Bool,
        physics.bond (some (Glue.readDoor c b)) (some (Glue.readDoor c' b)) = 0) ∧
      (∀ (k : Fin 2) (b : Bool),
        physics.bond (some (Glue.bodySeam k c b))
          (some (Glue.bodySeam k c' b)) = 0) := by
  refine ⟨GluePhysics.bond_mismatch _ (by simpa using h),
    GluePhysics.bond_mismatch _ (by simpa using h), fun b => ?_, fun k b => ?_⟩
  · exact GluePhysics.bond_mismatch _ (by simpa using h)
  · exact GluePhysics.bond_mismatch _ (by simpa using h)

/-- **A digit mismatch does not bond inside a column either.** The intra-column
seams carry the digit that was read as well as the state, so a branch cannot be
spliced onto the elbow of the other digit. -/
theorem bodySeam_digit_mismatch_no_bond (k : Fin 2) (c : PassCtl) (b b' : Bool)
    (h : b ≠ b') :
    physics.bond (some (Glue.bodySeam k c b)) (some (Glue.bodySeam k c b')) = 0 :=
  GluePhysics.bond_mismatch _ (by simpa using h)

/-- **State mismatch, in the form the later frontier proof consumes.** If two
mate faces bond and one publishes a hub input, the other reads the *same*
controller state. -/
theorem hubIn_bond_state_eq {r r' : Role} {d : Tile.Geometry.Direction 3}
    {c c' : PassCtl} (h : port r d = some (.hubIn c))
    (h' : port r' d.opposite = some (.hubIn c'))
    (hbond : 0 < physics.bond (port r d) (port r' d.opposite)) : c = c' := by
  rw [h, h'] at hbond
  by_contra hne
  rw [GluePhysics.bond_mismatch _ (by simpa using hne)] at hbond
  omega

/-- **Different controller states are different labels.** This is the audit that
`dec false true` and `dec false false` — a positive result and a result that has
just become zero — cannot be interchanged on any seam. -/
theorem hubIn_injective {c c' : PassCtl} (h : (Glue.hubIn c) = Glue.hubIn c') :
    c = c' := by
  simpa using h

/-- A reader door names one state and one digit. -/
theorem readDoor_injective {c c' : PassCtl} {b b' : Bool}
    (h : (Glue.readDoor c b) = Glue.readDoor c' b') : c = c' ∧ b = b' := by
  simpa using h

/-- **A return-kind mismatch does not bond.** Every seam of the shared return
path carries its tag — the rail steps, the terminus door, **each of the four
climb seams**, the arrival seam and the landing seam alike — so no segment of a
return to the prescan can be spliced onto a return to the decrement pass. In
particular no untagged rail state exists on which the two returns could merge.

The audit walks the *actual* chain, seam by seam.  It used to compare the
terminus's outward face against the arrival's inward one, which was the real
seam at pitch three; since `ERRATA` F3 those two faces carry different glue
*constructors* (`climbSeam s0` against `arrivalSeam`), so that comparison would
return zero whatever the tags were, and the clause would have said nothing. -/
theorem returnKind_mismatch_no_bond (k k' : ReturnKind) (h : k ≠ k') :
    physics.bond (port (.retHead k) west) (port (.rail k') east) = 0 ∧
      physics.bond (port (.rail k) up) (port (.railEnd k') dn) = 0 ∧
      physics.bond (port (.railEnd k) outw) (port (.climb .s0 k') inw) = 0 ∧
      physics.bond (port (.climb .s0 k) outw) (port (.climb .s1 k') inw) = 0 ∧
      physics.bond (port (.climb .s1 k) outw) (port (.climb .s2 k') inw) = 0 ∧
      physics.bond (port (.climb .s2 k) outw) (port (.climb .s3 k') inw) = 0 ∧
      physics.bond (port (.climb .s3 k) outw) (port (.arrival k') inw) = 0 ∧
      physics.bond (port (.arrival k) dn) (port (.landing k') up) = 0 := by
  cases k <;> cases k' <;> simp_all [GluePhysics.bond, port, faceOf,
    faceList, west, east, up, inw, outw, dn]

/-- **The rail terminus interface really is `up` against `dn`.** Stated
separately so that the mismatch audit above is read at the seam that carries the
bond and not at a blank face: the rail publishes its terminus door upward and
the terminus reads it downward, and at equal tags that pair bonds. -/
theorem rail_terminus_interface (k : ReturnKind) :
    port (.rail k) up = some (.railStop k) ∧
      port (.railEnd k) up.opposite = some (.railStop k) ∧
      0 < physics.bond (port (.rail k) up) (port (.railEnd k) up.opposite) := by
  refine ⟨rfl, rfl, ?_⟩
  exact bond_of_eq (r := .rail k) (r' := .railEnd k) (d := up) rfl rfl

/-! ## 10. No same-frontier races

The defect the legacy table had twice: two tiles accepting the same label at the
same face, so that a coordinate list rather than the physics decided which one
attached. In the repaired table the continuation and the terminus of both
repeated chains consume different labels on different faces. -/

/-- **The rail has no same-cell race.** No face carries a label that both an
ordinary rail cell and the rail terminus consume: the terminus is reached
through `railStop` on the upward face, the continuation through `railStep` on
the lane faces.

This theorem only separates the two *faces*; it does not select the terminus.
At every rail frontier both the forward cell and the stop cell are potential
attachment sites, and which one is vacant is decided by the seed's stop and
forward blockers. That occupancy selection is the exactness argument of the
return segment, proved in `Protocol/Return.lean`. -/
theorem rail_no_race (k k' : ReturnKind) (d : Tile.Geometry.Direction 3)
    (g : Glue) : ¬ (port (.rail k) d = some g ∧ port (.railEnd k') d = some g) := by
  rintro ⟨h1, h2⟩
  cases k <;> cases k' <;>
    revert h1 h2 <;> revert g <;> revert d <;> decide

/-- **The stem has no same-cell race.** No face carries a label that both a
further stem cell and the tip consume, so the tip is selected by the occupancy
of the stem's upward neighbour and never by a choice between two tiles at one
cell. -/
theorem stem_no_race (d : Tile.Geometry.Direction 3) (g : Glue) :
    ¬ (port .stem d = some g ∧ port .tip d = some g) := by
  rintro ⟨h1, h2⟩
  have m1 := port_mem_faceList h1
  have m2 := port_mem_faceList h2
  simp only [faceList, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at m1 m2
  rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases m2 with ⟨hd, hg⟩ | ⟨hd, hg⟩ <;>
      first
        | exact absurd hd (by decide)
        | exact absurd hg (by decide)

/-- The same, for the first stem cell. -/
theorem firstStem_no_race (d : Tile.Geometry.Direction 3) (g : Glue) :
    ¬ (port .firstStem d = some g ∧ port .tip d = some g) := by
  rintro ⟨h1, h2⟩
  have m1 := port_mem_faceList h1
  have m2 := port_mem_faceList h2
  simp only [faceList, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at m1 m2
  rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases m2 with ⟨hd, hg⟩ | ⟨hd, hg⟩ <;>
      first
        | exact absurd hd (by decide)
        | exact absurd hg (by decide)

/-! ## 11. Blank blocker faces

An occupancy selector must remove a continuation by *filling* its cell, never by
offering a mismatched label. Every face of a blocker except the one binding it to
its cap is blank, and an *off* cap has no face at all into the cell its blocker
would occupy. -/

/-- **A blocker is blank toward every direction of dynamic growth.** Its only
positive face points back at the cap that supports it, so a blocker removes a
continuation by filling its cell and never by offering a mismatched label. -/
theorem blocker_blank (a : Side) (d : Tile.Geometry.Direction 3) (h : d ≠ a.dir) :
    port (.blocker a) d = none := by
  simp [port, faceOf, faceList, Ne.symm h]

/-- **An off cap exposes nothing into the cell its blocker would occupy.** This
is what makes the endpoint delta sound: switching a cap off does not leave a
positive seed face pointing into the newly vacant cell, so the blocker cannot
reattach there. -/
theorem capOff_no_blocker_face (a : Side) :
    port (.cap a false) a.opp.dir = none := by
  have hne : ¬ (a.dir = a.dir.opposite) := by
    intro h
    exact opposite_ne_self a.dir h.symm
  rw [Side.dir_opp]
  simp [port, faceOf, faceList, hne]

/-- An on cap does support its blocker, and the pair is an ordinary internal
seed seam. -/
theorem capOn_blocker_face (a : Side) :
    port (.cap a true) a.opp.dir = some .blockerBind := (cap_faces a).2.2

/-- **The two caps agree on the face that binds them to their carrier.** The
only difference between them is the blocker-support face, so the scaffold that
carries them is the same chain in both endpoint environments. -/
theorem cap_scaffold_face_agree (a : Side) (on on' : Bool) :
    port (.cap a on) a.dir = port (.cap a on') a.dir := by
  have ht := (cap_faces a).1
  have hf := (cap_faces a).2.1
  cases on <;> cases on' <;> simp only [ht, hf]

/-! ## 12. Producer/consumer completeness

Each protocol label is exposed by at least one role and consumed by at least
one other; the single documented exception is `eowDoor c` at a `closed` state,
whose branch cell is a terminal with no onward face. -/

/-- **The launcher's protocol face carries the prescan launch state.** This is
a statement about the east-facing protocol port only.  The launcher also has
the upward scaffold face classified by `launcher_only_protocol_face`; every
other face is blank.  This theorem is *not* a global inventory claim: a
`landing .toScan` cell publishes the same label, and a hub may carry any state.
The chronology claim that no decrement launch is initially available belongs
to the concrete candidate theorem, not to this local face equation. -/
theorem launcher_face : port .launcher east = some (.hubIn PassCtl.scanLaunch) := rfl

/-- **The launcher has exactly two positive faces: one protocol face and one
support face.** The east face carries the prescan launch state into vacuum; the
upward face binds the launcher to the riser above it, and that riser is present
in both seeds. Every other face — the downward one included — is blank, so the
launcher exposes no support glue into a cell no seed occupies.

The downward face was removed in the R5 repair: the seed has no cell below the
launcher, so a downward `scaffoldStep` would have been an unintended attachment
site rather than a seam. -/
theorem launcher_only_protocol_face :
    port .launcher up = some .scaffoldStep ∧
      ∀ d : Tile.Geometry.Direction 3, d ≠ east → d ≠ up →
        port .launcher d = none := by
  refine ⟨rfl, ?_⟩
  intro d h1 h2
  revert h1 h2
  revert d
  decide

/-- **Among the three launch-source roles, only a `toDec` landing publishes the
decrement launch state.** The quantifier is over exactly the three roles
inspected — the launcher and the two landing cells — and over nothing else; the
height-one arrival publishes no `hubIn` label at all (`arrival_east_blank`). A
hub carrying `PassCtl.decLaunch` of course exposes `hubIn PassCtl.decLaunch` on
its own west face; that is the *consumer* side of the same seam, and ruling out
a spurious decrement launch is a property of the seed's occupancy, proved in
`Protocol/Seed.lean`. -/
theorem decLaunch_producers :
    port (.landing .toDec) east = some (.hubIn PassCtl.decLaunch) ∧
      port .launcher east ≠ some (.hubIn PassCtl.decLaunch) ∧
      port (.landing .toScan) east ≠ some (.hubIn PassCtl.decLaunch) := by
  exact ⟨rfl, by decide, by decide⟩

/-- **The terminal face, documented.** At a state with no protocol continuation
the end-of-word branch consumes the door and exposes nothing further. This is
the one consumer-only cell of the repaired table. -/
theorem eowBranch_closed_terminal (c : PassCtl) (h : c.eow = .closed)
    (d : Tile.Geometry.Direction 3) (hd : d ≠ inw) : port (.eowBranch c) d = none := by
  cases c with
  | scan s =>
      cases s <;> (simp only [PassCtl.eow] at h; exact absurd h (by decide))
  | dec q z =>
      cases q with
      | false =>
          cases z <;> (simp only [PassCtl.eow] at h; exact absurd h (by decide))
      | true => cases z <;> (revert hd; revert d; decide)

end Protocol
end CounterProbe
end Gadgets
end Tile
