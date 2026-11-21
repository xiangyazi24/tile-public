/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PrivateBondTable
public import Tile.ATAM.RegionForcedPrefix

@[expose] public section


/-!
# Cross-block safety: a block's forced prefix survives the other blocks

Every physical pass of Round 3 is proved as a `ForcedPrefix` of the pass run
alone (`Tile.Construction.Passes.Driver.Driver.pass_forced`, carried to the union stock by
`StockExtension.forcedPrefix_extendStock`).  In the whole-plane assembly many
blocks grow at once, in an arbitrary interleaving.  A `ForcedPrefix` is a
global statement ("the only attachment anywhere"), so it is false in the joint
system as soon as a second block has a move.  What survives is the *local*
statement: inside the block's window the only attachment is the forced one, and
along every joint run the window content walks through the prefix states.
This file proves that, generically (no tables), in three layers.

## 1. Locality (§1)

At any temperature `EnabledAt` at `p` reads only `p` and its `2d` neighbours
(`enabledAt_congr_of_agree`), so `CanAttach` does too
(`canAttach_congr_of_agree`).

## 2. The window lift under a rely condition (§2)

A window `W` is a set of cells.  `BorderInert U W X`: no tile of `X` outside
`W` bonds (with positive strength, to any stock tile) into a vacant cell of `W`.
At temperature one, when `X` agrees on `W` with a state `y` supported in `W`
and `X` is border-inert, the attachments of `X` inside `W` are exactly those
of `y` (`canAttach_iff_of_window`).  A `WindowRun` is a chronology whose every
non-final state has exactly one attachment *inside `W`* (outside `W` it may have
others; a `ForcedPrefix` is the special case `WindowRun.ofForcedPrefix`).
`forced_in_window` transfers that uniqueness to the joint state, and
`windowRun_joint` carries it along an arbitrary joint run by induction on
`FiniteProduces`: if every state of the run is border-inert for `W`, the window
content of every reachable joint state is one of the run states, and at a
non-final run state the only attachment in the window is the recorded one.  No
schedule is enumerated: the interleaving is an arbitrary
`Relation.ReflTransGen U.OneStep`.  Global uniqueness is never claimed for the
joint system (it is false as soon as two blocks are live).

## 3. Discharging the rely: blocks and the joint invariant (§3)

A `Block` carries its owned cells `own`, its input cells `input` (cells owned
by other blocks that it reads: the handoff ports), its declared exit faces
`exits`, a port alphabet, and a set `reach` of window contents (its producible
states, restricted to its view `own ∪ input`).  `Block.Sound U B` is a list of
obligations local to the block, all about the block's `reach` alone and the
stock:

* `supp`: reachable contents live in the view;
* `grow`: an attachment enabled in a reachable content at an owned cell stays
  reachable (the block's own dynamics is closed);
* `contain`: a tile on an owned cell bonds into a vacant cell outside `own`
  only across a declared exit face;
* `arrive`: a port tile arriving on a vacant input cell keeps the content
  reachable;
* `port_own`: every tile the block holds on an owned cell is in its port set.

A family of blocks is `Compatible` when owned sets are pairwise disjoint, every
declared exit face lands on a cell owned by a block that has the source cell as
an input, and port sets match along inputs.  `JointInv` of a joint raw assembly
says occupied cells are owned and every block's view shows a reachable content.
`jointInv_place` / `jointInv_of_finiteProduces`: the joint invariant is
preserved by every joint attachment (temperature one), hence by every joint
run.  `borderInert_of_jointInv`: under the joint invariant, a block whose input
cells are occupied is border-inert on its view.  Together with §2 this gives the
headline `windowRun_blocks` (and its special case `forcedPrefix_blocks`),
with no rely hypothesis.

Geometric footprint separation (non-adjacent footprints except at declared
handoff pairs) is one way to establish `contain`; the proof does not need
non-adjacency, only that a block never offers a positive bond into a cell it
does not own except across a declared exit (`contain`), which is the
stock-level form of "the block's producible states stay inside its footprint".

## 4. Equivariance (§4)

`Block.translate v` and `Block.Sound.translate`: a sound block translated by a
lattice vector is sound (same system: the obligations read only `EnabledAt`
and bonds, which are translation invariant).  So a block proved once is sound at
every lattice image; only the family conditions (`Compatible`) depend on the
placement.

## 5. Window-run blocks (§5)

`Block.ofWindowRun`: the block whose reachable contents are the states of a
window run, whose inputs are occupied at entry and whose exits are exactly the
faces its states offer outside `own`.  `Block.ofWindowRun_sound` proves it sound
from the run and a quiet-end condition.
`Block.ofWaitingRun` / `Block.ofWaitingRun_sound`: the same for a block that is
idle until one handoff tile arrives on its single input cell.  The non-vacuity
instance of all premises is `CrossBlockExample` (two live blocks at the seed,
one waiting block started by a handoff).

## 6. Footprint contacts (§6) and the bridge to `RegionForced` (§7)

`ContactsDeclared` is the static P12 certificate on owned footprints (T1
disjointness, T2 every cross-block face contact declared); `far_of_not_contact`
(T3), `foreign_step_preserves_canAttach` (T4) and `new_enable_is_contact` (T5)
are its one-step consequences through `canAttach_attachState_of_far` and
`canAttach_attachState_iff`.  `rimClean_of_jointInv` turns the joint
invariant into the `RimClean` premise of `RegionForced`.

## What is not here

* Rotation equivariance of blocks (the stock must be rotation-closed; the
  prefix-level statement is `Tile.Construction.Native.RotationEquivariance.rotateForcedPrefix`).
* A waiting block with several input cells (`Block.ofWaitingRun` handles one
  input cell and one handoff tile).
* The R5 instantiation: footprints, exits and ports for the R5 blocks are table
  facts; see the worktree `LW-STATUS.md`.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.CrossBlock

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## 1. Locality of attachment -/

/-- **Locality of the threshold test.**  Two raw assemblies that agree at `p`
and at its `2d` neighbours enable the same tiles at `p`, at every temperature.
The attachment strength is a sum over the directions of the neighbour
contributions, and the vacancy test reads only `p`. -/
theorem enabledAt_congr_of_agree {PortState : Type*} {τ : ℕ}
    {law : Model.InteractionLaw PortState} {X Y : RawAssembly d PortState}
    {p : Position d} {t : TileType d PortState} (hp : X p = Y p)
    (hn : ∀ e : Direction d, X (Position.translate e.step p) = Y (Position.translate e.step p)) :
    EnabledAt τ law X p t ↔ EnabledAt τ law Y p t := by
  have hs : attachmentStrength law X p t = attachmentStrength law Y p t := by
    unfold attachmentStrength
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold contribution
    rw [hn e]
  unfold EnabledAt Configuration.Vacant
  rw [hp, hs]

/-- **Locality of `CanAttach`.**  The system-level form of
`enabledAt_congr_of_agree`: the attachments at `p` of two states of the same
system agreeing on `p` and its neighbours coincide. -/
theorem canAttach_congr_of_agree (U : System d Label) {x y : U.State} {p : Position d}
    {t : TileType d (GluePort Label)} (hp : x.1 p = y.1 p)
    (hn : ∀ e : Direction d,
      x.1 (Position.translate e.step p) = y.1 (Position.translate e.step p)) :
    U.CanAttach x p t ↔ U.CanAttach y p t :=
  and_congr Iff.rfl (enabledAt_congr_of_agree hp hn)

/-! ## 2. The window lift under a rely condition -/

/-- **A border-inert window.**  No tile of `X` sitting outside `W` bonds, with
positive strength, to any stock tile placed at a vacant cell of `W` (the tile
`a` at `p + f`, the candidate `t` at `p`).  This is the rely condition of the
window lift; §3 derives it from the joint invariant. -/
def BorderInert (U : System d Label) (W : Set (Position d))
    (X : RawAssembly d (GluePort Label)) : Prop :=
  ∀ p ∈ W, X p = none → ∀ (f : Direction d) (a : TileType d (GluePort Label)),
    Position.translate f.step p ∉ W → X (Position.translate f.step p) = some a →
      ∀ t ∈ U.tileSet, bondStrength U.glue.interactionLaw t a f = 0

section Window

variable {U : System d Label}

/-- **The window lemma** (temperature one).  If the joint state `x` agrees on
the window `W` with a state `y` supported in `W`, and `x` is border-inert for
`W`, then at every cell of `W` the attachments of `x` are exactly those of `y`.
Neighbours inside `W` agree; neighbours outside `W` are vacant in `y` and do
not bond in `x`. -/
theorem canAttach_iff_of_window (hτ : U.temperature = 1) {W : Set (Position d)}
    {x y : U.State} (hagree : ∀ q ∈ W, x.1 q = y.1 q) (hsupp : ∀ q, q ∉ W → y.1 q = none)
    (hinert : BorderInert U W x.1) {p : Position d} (hp : p ∈ W)
    (t : TileType d (GluePort Label)) :
    U.CanAttach x p t ↔ U.CanAttach y p t := by
  unfold System.CanAttach
  refine and_congr_right fun ht => ?_
  rw [hτ, PrivateBondTable.enabledAt_one_iff_exists_positive_neighbor,
    PrivateBondTable.enabledAt_one_iff_exists_positive_neighbor]
  unfold Configuration.Vacant
  rw [hagree p hp]
  refine and_congr_right fun hvac => ?_
  constructor
  · rintro ⟨f, a, hx, hpos⟩
    by_cases hq : Position.translate f.step p ∈ W
    · exact ⟨f, a, (hagree _ hq).symm.trans hx, hpos⟩
    · have h0 := hinert p hp ((hagree p hp).trans hvac) f a hq hx t ht
      omega
  · rintro ⟨f, a, hy, hpos⟩
    by_cases hq : Position.translate f.step p ∈ W
    · exact ⟨f, a, (hagree _ hq).trans hy, hpos⟩
    · rw [hsupp _ hq] at hy
      cases hy

variable {N : ℕ}

/-- **A window run**: a chronology of `N + 1` states joined by `N` legal
placements such that, at each non-final state, the only attachment *inside the
window `W`* is the recorded one.  Outside `W` nothing is claimed.  A
`ForcedPrefix` gives a window run for every window (`WindowRun.ofForcedPrefix`);
a window run also covers a block whose entry context enables moves outside its
window, e.g. an input port tile whose other faces feed the upstream block. -/
structure WindowRun (U : System d Label) (W : Set (Position d)) (N : ℕ) where
  /-- The states of the run. -/
  state : Fin (N + 1) → U.State
  /-- Where the `j`-th placement happens. -/
  pos : Fin N → Position d
  /-- What the `j`-th placement puts there. -/
  tile : Fin N → TileType d (GluePort Label)
  /-- Each placement is legal at its source state. -/
  legal : ∀ j, U.CanAttach (state j.castSucc) (pos j) (tile j)
  /-- And produces the next state. -/
  next_raw : ∀ j, (state j.succ).1 = (state j.castSucc).1.place (pos j) (tile j)
  /-- **Forced inside the window.** -/
  unique : ∀ j, ∀ p ∈ W, ∀ t,
    U.CanAttach (state j.castSucc) p t ↔ (p = pos j ∧ t = tile j)

namespace WindowRun

/-- A forced prefix is a window run for any window. -/
def ofForcedPrefix (P : ForcedPrefix U N) (W : Set (Position d)) : WindowRun U W N where
  state := P.state
  pos := P.pos
  tile := P.tile
  legal := P.legal
  next_raw := P.state_succ_raw
  unique j p _ t := P.unique j p t

/-- States of a window run only grow. -/
theorem isSubconfiguration_zero {W : Set (Position d)} (R : WindowRun U W N)
    (i : Fin (N + 1)) : Configuration.IsSubconfiguration (R.state 0).1 (R.state i).1 := by
  induction i using Fin.induction with
  | zero => exact Configuration.isSubconfiguration_refl _
  | succ j ih =>
      rw [R.next_raw j]
      exact ih.trans (Configuration.isSubconfiguration_place (R.legal j).2.1)

/-- A window run whose states are supported in `W` places every tile in `W`. -/
theorem pos_mem {W : Set (Position d)} (R : WindowRun U W N)
    (hsupp : ∀ i q, q ∉ W → (R.state i).1 q = none) (j : Fin N) : R.pos j ∈ W := by
  by_contra h
  have := hsupp j.succ (R.pos j) h
  rw [R.next_raw, Configuration.place_same] at this
  cases this

end WindowRun

/-- **Forcing inside the window.**  A joint state whose `W`-content is the
source state of the `j`-th placement of a window run with states supported in
`W`, and which is border-inert for `W`, has exactly one attachment inside `W`:
the recorded one. -/
theorem forced_in_window (hτ : U.temperature = 1) {W : Set (Position d)}
    (R : WindowRun U W N) (hsupp : ∀ i q, q ∉ W → (R.state i).1 q = none) (j : Fin N)
    {x : U.State} (hagree : ∀ q ∈ W, x.1 q = (R.state j.castSucc).1 q)
    (hinert : BorderInert U W x.1) {p : Position d} (hp : p ∈ W)
    (t : TileType d (GluePort Label)) :
    U.CanAttach x p t ↔ (p = R.pos j ∧ t = R.tile j) :=
  (canAttach_iff_of_window hτ hagree (hsupp _) hinert hp t).trans (R.unique j p hp t)

/-- **One joint step.**  From a joint state whose window content is a state of
the run, any joint attachment (inside or outside `W`) leads to a joint state
whose window content is again a state of the run: outside `W` nothing in the
window changes; inside `W` the attachment is the forced one (or, at the last
state, there is none, by `hquiet`). -/
theorem follows_step (hτ : U.temperature = 1) {W : Set (Position d)}
    (R : WindowRun U W N) (hsupp : ∀ i q, q ∉ W → (R.state i).1 q = none)
    (hquiet : ∀ p ∈ W, ∀ t, ¬ U.CanAttach (R.state (Fin.last N)) p t)
    {x : U.State} {i : Fin (N + 1)} (hf : ∀ q ∈ W, x.1 q = (R.state i).1 q)
    (hinert : BorderInert U W x.1) {p : Position d} {t : TileType d (GluePort Label)}
    (h : U.CanAttach x p t) :
    ∃ i' : Fin (N + 1), ∀ q ∈ W, (x.1.place p t) q = (R.state i').1 q := by
  by_cases hp : p ∈ W
  · cases i using Fin.lastCases with
    | last =>
        exact absurd ((canAttach_iff_of_window hτ hf (hsupp _) hinert hp t).1 h)
          (hquiet p hp t)
    | cast j =>
        obtain ⟨rfl, rfl⟩ := (forced_in_window hτ R hsupp j hf hinert hp t).1 h
        refine ⟨j.succ, fun q hq => ?_⟩
        rw [R.next_raw]
        by_cases hqp : q = R.pos j
        · subst hqp
          rw [Configuration.place_same, Configuration.place_same]
        · rw [Configuration.place_of_ne _ _ hqp, Configuration.place_of_ne _ _ hqp]
          exact hf q hq
  · refine ⟨i, fun q hq => ?_⟩
    have hqp : q ≠ p := fun h => hp (h ▸ hq)
    rw [Configuration.place_of_ne _ _ hqp]
    exact hf q hq

/-- **The window lift along every joint run** (rely form).  Let `R` be a window
run for `W`, with states supported in `W` and no attachment inside `W` at its
last state.  Start the joint system at any `x₀` whose `W`-content is the
initial run state.  If every state reachable from `x₀` is border-inert for `W`
(the rely condition), then every reachable joint state `x` has as `W`-content
some run state `R.state i`, and when `i` is the source of the `j`-th placement,
the only attachment of `x` inside `W` is the `j`-th recorded one (which is
therefore available).  The joint run is an arbitrary interleaving
(`U.FiniteProduces x₀ x`); the proof is an invariant, not a schedule
enumeration. -/
theorem windowRun_joint (hτ : U.temperature = 1) {W : Set (Position d)}
    (R : WindowRun U W N) (hsupp : ∀ i q, q ∉ W → (R.state i).1 q = none)
    (hquiet : ∀ p ∈ W, ∀ t, ¬ U.CanAttach (R.state (Fin.last N)) p t)
    {x₀ : U.State} (h₀ : ∀ q ∈ W, x₀.1 q = (R.state 0).1 q)
    (hrely : ∀ y, U.FiniteProduces x₀ y → BorderInert U W y.1) :
    ∀ x, U.FiniteProduces x₀ x → ∃ i : Fin (N + 1),
      (∀ q ∈ W, x.1 q = (R.state i).1 q) ∧
      ∀ j : Fin N, i = j.castSucc → ∀ p ∈ W, ∀ t,
        U.CanAttach x p t ↔ (p = R.pos j ∧ t = R.tile j) := by
  have key : ∀ x, U.FiniteProduces x₀ x →
      ∃ i : Fin (N + 1), ∀ q ∈ W, x.1 q = (R.state i).1 q := by
    intro x hx
    change Relation.ReflTransGen U.OneStep x₀ x at hx
    induction hx with
    | refl => exact ⟨0, h₀⟩
    | @tail y z hxy hyz ih =>
        obtain ⟨i, hi⟩ := ih
        obtain ⟨p, t, hcan, rfl⟩ := (U.oneStep_iff_exists_canAttach y z).1 hyz
        obtain ⟨i', hi'⟩ := follows_step hτ R hsupp hquiet hi (hrely y hxy) hcan
        refine ⟨i', fun q hq => ?_⟩
        rw [U.attachState_val]
        exact hi' q hq
  intro x hx
  obtain ⟨i, hi⟩ := key x hx
  refine ⟨i, hi, fun j hj p hp t => ?_⟩
  subst hj
  exact forced_in_window hτ R hsupp j hi (hrely x hx) hp t

end Window

/-! ## 3. Blocks, the joint invariant, and the discharge of the rely -/

/-- **A block of the whole-plane assembly.**

* `own`: the cells the block owns (only this block ever places there);
* `input`: cells owned by other blocks that this block reads (handoff ports);
* `exits`: the declared exit faces `(p, f)`: the block's tile at `p + f` may
  bond into the foreign cell `p`;
* `port s`: the tiles this block may hold at an owned cell `s`, and the tiles it
  accepts at an input cell `s`;
* `reach`: the block's reachable contents, raw assemblies on its view;
* `arrivalRel y s t`: the block's rely on its environment: the arrivals of `t`
  on the input cell `s` it accepts from the local content `y` (the source analysis (a)).
  Default: every arrival (the legacy uncorrelated closure). -/
structure Block (d : ℕ) (Label : Type*) where
  /-- Owned cells. -/
  own : Set (Position d)
  /-- Input cells (owned by other blocks, read by this one). -/
  input : Set (Position d)
  /-- Declared exit faces: `(p, f)` with the source tile at `p + f`. -/
  exits : Set (Position d × Direction d)
  /-- Port alphabet per cell. -/
  port : Position d → Set (TileType d (GluePort Label))
  /-- Reachable contents of the view. -/
  reach : Set (RawAssembly d (GluePort Label))
  /-- The arrivals on input cells the block relies on (default: all). -/
  arrivalRel : RawAssembly d (GluePort Label) → Position d → TileType d (GluePort Label) → Prop :=
    fun _ _ _ => True

namespace Block

/-- The view of a block: its owned cells and its input cells. -/
def view (B : Block d Label) : Set (Position d) := {q | q ∈ B.own ∨ q ∈ B.input}

omit [DecidableEq Label] in
theorem mem_view {B : Block d Label} {q : Position d} :
    q ∈ B.view ↔ q ∈ B.own ∨ q ∈ B.input := Iff.rfl

/-- **Soundness of a block** in the system `U` at temperature one.  Every field
is a statement about the block's own reachable contents and the stock; none
mentions another block. -/
structure Sound (U : System d Label) (B : Block d Label) : Prop where
  /-- Reachable contents live in the view. -/
  supp : ∀ y ∈ B.reach, ∀ q, q ∉ B.view → y q = none
  /-- The block's own growth is closed in `reach`. -/
  grow : ∀ y ∈ B.reach, ∀ p ∈ B.own, ∀ t ∈ U.tileSet,
    EnabledAt 1 U.glue.interactionLaw y p t → y.place p t ∈ B.reach
  /-- A tile on an owned cell bonds into a vacant non-owned cell only across a
  declared exit face. -/
  contain : ∀ y ∈ B.reach, ∀ (p : Position d) (f : Direction d)
    (a t : TileType d (GluePort Label)),
    Position.translate f.step p ∈ B.own → y (Position.translate f.step p) = some a →
    y p = none → p ∉ B.own → t ∈ U.tileSet →
    0 < bondStrength U.glue.interactionLaw t a f → (p, f) ∈ B.exits
  /-- A port tile arriving on a vacant input cell, as the block's rely
  `arrivalRel` allows, keeps the content reachable. -/
  arrive : ∀ y ∈ B.reach, ∀ s ∈ B.input, y s = none → ∀ t ∈ B.port s,
    B.arrivalRel y s t → y.place s t ∈ B.reach
  /-- Tiles held on owned cells are port tiles. -/
  port_own : ∀ y ∈ B.reach, ∀ s ∈ B.own, ∀ t, y s = some t → t ∈ B.port s

omit [DecidableEq Label] in
/-- **An output step of a block** (its guarantee): from a reachable content,
a placement on a vacant owned cell that stays reachable. -/
def OutputStep (B : Block d Label) (y : RawAssembly d (GluePort Label)) (p : Position d)
    (t : TileType d (GluePort Label)) : Prop :=
  y ∈ B.reach ∧ p ∈ B.own ∧ y p = none ∧ y.place p t ∈ B.reach

end Block

open Block

omit [DecidableEq Label] in
/-- Two local contents agree on the cells both blocks see. -/
def AgreeViews (A B : Block d Label) (yA yB : RawAssembly d (GluePort Label)) : Prop :=
  ∀ q, q ∈ A.view → q ∈ B.view → yA q = yB q

omit [DecidableEq Label] in
/-- **Arrival compatibility** (the source analysis (a)): every output step of an owner,
paired with a reachable content of a reader agreeing with it on the shared
cells, is an arrival the reader relies on. -/
def ArrivalCompatible {ι : Type*} (blk : ι → Block d Label) : Prop :=
  ∀ a b ya yb p t, yb ∈ (blk b).reach → AgreeViews (blk a) (blk b) ya yb →
    (blk a).OutputStep ya p t → p ∈ (blk b).input → (blk b).arrivalRel yb p t

omit [DecidableEq Label] in
/-- A family relying on every arrival is arrival compatible. -/
theorem arrivalCompatible_of_forall {ι : Type*} {blk : ι → Block d Label}
    (h : ∀ c y p t, (blk c).arrivalRel y p t) : ArrivalCompatible blk :=
  fun _ b _ yb p t _ _ _ _ => h b yb p t

/-- **Compatibility of a family of blocks.**  Owned sets are pairwise disjoint;
every declared exit face lands on a cell owned by a block that reads the source
cell as an input; a block reading an input cell accepts every tile the owner
may hold there (`port_ok`, the alphabet); and every output step of an owner is
an arrival every reader relies on (`arrivals`, the protocol; kept apart from
`port_ok` so an alphabet error and a timing error are told apart). -/
structure Compatible {ι : Type*} (blk : ι → Block d Label) : Prop where
  /-- Owned sets are pairwise disjoint. -/
  disjoint : ∀ b c, b ≠ c → ∀ p ∈ (blk b).own, p ∉ (blk c).own
  /-- Exit faces are declared handoffs. -/
  exits_ok : ∀ c p f, (p, f) ∈ (blk c).exits →
    ∃ b, p ∈ (blk b).own ∧ Position.translate f.step p ∈ (blk b).input
  /-- Port alphabets match along inputs. -/
  port_ok : ∀ b c s, s ∈ (blk b).own → s ∈ (blk c).input → (blk b).port s ⊆ (blk c).port s
  /-- Every owner's guarantee meets every reader's rely (`ArrivalCompatible`). -/
  arrivals : ArrivalCompatible blk

/-- **The joint invariant** of a joint raw assembly: every occupied cell is
owned by some block, and every block's view shows one of its reachable
contents. -/
def JointInv {ι : Type*} (blk : ι → Block d Label) (X : RawAssembly d (GluePort Label)) :
    Prop :=
  (∀ q a, X q = some a → ∃ c, q ∈ (blk c).own) ∧
    ∀ c, ∃ y ∈ (blk c).reach, ∀ q ∈ (blk c).view, X q = y q

section Joint

variable {U : System d Label} {ι : Type*} {blk : ι → Block d Label}

/-- **Who a bond belongs to.**  Under the joint invariant, a positive bond from
the tile at `p + f` into the vacant cell `p` is inside one block: some block
owns `p` and sees `p + f` (owns it, or reads it as an input).  If the owner of
`p + f` does not own `p`, the bond crosses a declared exit face (`contain`),
and `exits_ok` names the receiving block. -/
theorem owner_of_bond (hsound : ∀ c, (blk c).Sound U) (hfam : Compatible blk)
    {X : RawAssembly d (GluePort Label)} (hJ : JointInv blk X) {p : Position d}
    {f : Direction d} {a t : TileType d (GluePort Label)} (hvac : X p = none)
    (hq : X (Position.translate f.step p) = some a) (ht : t ∈ U.tileSet)
    (hpos : 0 < bondStrength U.glue.interactionLaw t a f) :
    ∃ b, p ∈ (blk b).own ∧ Position.translate f.step p ∈ (blk b).view := by
  obtain ⟨c, hqc⟩ := hJ.1 _ a hq
  by_cases hpc : p ∈ (blk c).own
  · exact ⟨c, hpc, mem_view.mpr (Or.inl hqc)⟩
  · obtain ⟨y, hy, hagree⟩ := hJ.2 c
    have hyp : y p = none := by
      by_cases hv : p ∈ (blk c).view
      · rw [← hagree p hv]; exact hvac
      · exact (hsound c).supp y hy p hv
    have hyq : y (Position.translate f.step p) = some a := by
      rw [← hagree _ (mem_view.mpr (Or.inl hqc))]; exact hq
    obtain ⟨b, hpb, hqb⟩ := hfam.exits_ok c p f
      ((hsound c).contain y hy p f a t hqc hyq hyp hpc ht hpos)
    exact ⟨b, hpb, mem_view.mpr (Or.inr hqb)⟩

/-- A reachable content that agrees with the joint assembly on the view enables
the same bonded tile at an owned vacant cell. -/
theorem enabled_of_view {B : Block d Label} {X y : RawAssembly d (GluePort Label)}
    (hagree : ∀ q ∈ B.view, X q = y q) {p : Position d} {f : Direction d}
    {a t : TileType d (GluePort Label)} (hp : p ∈ B.view) (hvac : X p = none)
    (hqv : Position.translate f.step p ∈ B.view)
    (hq : X (Position.translate f.step p) = some a)
    (hpos : 0 < bondStrength U.glue.interactionLaw t a f) :
    EnabledAt 1 U.glue.interactionLaw y p t :=
  (PrivateBondTable.enabledAt_one_iff_exists_positive_neighbor _ y p t).2
    ⟨(hagree p hp).symm.trans hvac, f, a, (hagree _ hqv).symm.trans hq, hpos⟩

omit [DecidableEq Label] in
theorem place_agree {B : Block d Label} {X y : RawAssembly d (GluePort Label)}
    (hagree : ∀ q ∈ B.view, X q = y q) (p : Position d) (t : TileType d (GluePort Label)) :
    ∀ q ∈ B.view, (X.place p t) q = (y.place p t) q := by
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    rw [Configuration.place_same, Configuration.place_same]
  · rw [Configuration.place_of_ne _ _ hqp, Configuration.place_of_ne _ _ hqp]
    exact hagree q hq

/-- **The joint invariant is preserved by one bonded placement** (temperature
one).  The placed cell `p` is owned by the block `b` of `owner_of_bond`; `b`
takes the step by `grow`; a block reading `p` as an input takes it by `arrive`
(the tile is a port tile of `b` by `port_own`, accepted by `port_ok`); every
other block's view is unchanged. -/
theorem jointInv_place (hsound : ∀ c, (blk c).Sound U) (hfam : Compatible blk)
    {X : RawAssembly d (GluePort Label)} (hJ : JointInv blk X) {p : Position d}
    {f : Direction d} {a t : TileType d (GluePort Label)} (hvac : X p = none)
    (hq : X (Position.translate f.step p) = some a) (ht : t ∈ U.tileSet)
    (hpos : 0 < bondStrength U.glue.interactionLaw t a f) :
    JointInv blk (X.place p t) := by
  obtain ⟨b, hpb, hqb⟩ := owner_of_bond hsound hfam hJ hvac hq ht hpos
  obtain ⟨yb, hyb, hagreeb⟩ := hJ.2 b
  have hgrowb : yb.place p t ∈ (blk b).reach :=
    (hsound b).grow yb hyb p hpb t ht
      (enabled_of_view hagreeb (mem_view.mpr (Or.inl hpb)) hvac hqb hq hpos)
  refine ⟨fun q a' hq' => ?_, fun c => ?_⟩
  · by_cases hqp : q = p
    · exact ⟨b, by rw [hqp]; exact hpb⟩
    · rw [Configuration.place_of_ne _ _ hqp] at hq'
      exact hJ.1 q a' hq'
  · by_cases hpc : p ∈ (blk c).own
    · have hcb : c = b := by
        by_contra hne
        exact hfam.disjoint c b hne p hpc hpb
      subst hcb
      exact ⟨yb.place p t, hgrowb, place_agree hagreeb p t⟩
    · obtain ⟨y, hy, hagree⟩ := hJ.2 c
      by_cases hpi : p ∈ (blk c).input
      · have hport : t ∈ (blk b).port p :=
          (hsound b).port_own _ hgrowb p hpb t (Configuration.place_same _ _ _)
        have hvacb : yb p = none :=
          (hagreeb p (mem_view.mpr (Or.inl hpb))).symm.trans hvac
        have hrel : (blk c).arrivalRel y p t :=
          hfam.arrivals b c yb y p t hy
            (fun q hqb hqc => (hagreeb q hqb).symm.trans (hagree q hqc))
            ⟨hyb, hpb, hvacb, hgrowb⟩ hpi
        refine ⟨y.place p t, (hsound c).arrive y hy p hpi
          ((hagree p (mem_view.mpr (Or.inr hpi))).symm.trans hvac) t
          (hfam.port_ok b c p hpb hpi hport) hrel, place_agree hagree p t⟩
      · refine ⟨y, hy, fun q hq' => ?_⟩
        have hqp : q ≠ p := by
          rintro rfl
          rcases mem_view.mp hq' with h | h
          · exact hpc h
          · exact hpi h
        rw [Configuration.place_of_ne _ _ hqp]
        exact hagree q hq'

/-- **The joint invariant is preserved by every joint attachment.** -/
theorem jointInv_attach (hτ : U.temperature = 1) (hsound : ∀ c, (blk c).Sound U)
    (hfam : Compatible blk) {x : U.State} (hJ : JointInv blk x.1) {p : Position d}
    {t : TileType d (GluePort Label)} (h : U.CanAttach x p t) :
    JointInv blk (x.1.place p t) := by
  obtain ⟨ht, hen⟩ := h
  rw [hτ] at hen
  obtain ⟨hvac, f, a, hq, hpos⟩ :=
    (PrivateBondTable.enabledAt_one_iff_exists_positive_neighbor _ _ p t).1 hen
  exact jointInv_place hsound hfam hJ hvac hq ht hpos

/-- **The joint invariant holds along every joint run**, whatever the
interleaving of the blocks' moves. -/
theorem jointInv_of_finiteProduces (hτ : U.temperature = 1)
    (hsound : ∀ c, (blk c).Sound U) (hfam : Compatible blk) {x₀ x : U.State}
    (hJ₀ : JointInv blk x₀.1) (hx : U.FiniteProduces x₀ x) : JointInv blk x.1 := by
  change Relation.ReflTransGen U.OneStep x₀ x at hx
  induction hx with
  | refl => exact hJ₀
  | @tail y z _ hyz ih =>
      obtain ⟨p, t, hcan, rfl⟩ := (U.oneStep_iff_exists_canAttach y z).1 hyz
      rw [U.attachState_val]
      exact jointInv_attach hτ hsound hfam ih hcan

/-- **The rely condition, discharged.**  Under the joint invariant, a block
whose input cells are all occupied is border-inert on its view: a positive bond
into a vacant cell of the view comes from a cell the owner of that cell sees
(`owner_of_bond`), and the owner is the block itself (disjointness). -/
theorem borderInert_of_jointInv (hsound : ∀ c, (blk c).Sound U) (hfam : Compatible blk)
    {X : RawAssembly d (GluePort Label)} (hJ : JointInv blk X) (B : ι)
    (hin : ∀ s ∈ (blk B).input, X s ≠ none) : BorderInert U (blk B).view X := by
  intro p hp hvac f a hq hqa t ht
  by_contra hne
  have hpB : p ∈ (blk B).own := by
    rcases mem_view.mp hp with h | h
    · exact h
    · exact absurd hvac (hin p h)
  obtain ⟨b, hpb, hqb⟩ :=
    owner_of_bond hsound hfam hJ hvac hqa ht (Nat.pos_of_ne_zero hne)
  have hbB : b = B := by
    by_contra hbne
    exact hfam.disjoint b B hbne p hpb hpB
  subst hbB
  exact hq hqb

/-- Occupied cells stay occupied along a joint run. -/
theorem isSubconfiguration_of_finiteProduces {x₀ x : U.State}
    (hx : U.FiniteProduces x₀ x) : Configuration.IsSubconfiguration x₀.1 x.1 := by
  change Relation.ReflTransGen U.OneStep x₀ x at hx
  induction hx with
  | refl => exact Configuration.isSubconfiguration_refl _
  | tail _ hyz ih => exact ih.trans (hyz.isSubconfiguration U)

/-- **Cross-block safety of a window run** (headline).  In the joint system
`U` at temperature one, let `blk` be a compatible family of sound blocks and
`R` a window run on the view of the block `B`, with states supported in the
view, input cells occupied at entry, and no attachment in the view at its last
state.  Start from any joint state `x₀` satisfying the joint invariant whose
`B`-view is the initial run state.  Then along every joint run, in any
interleaving of all blocks' moves: the joint invariant holds, the `B`-view is a
run state, and at a non-final run state the only attachment in the `B`-view is
the recorded one.  No hypothesis about the other blocks' runs remains: it is
discharged by the joint invariant. -/
theorem windowRun_blocks {N : ℕ} (hτ : U.temperature = 1)
    (hsound : ∀ c, (blk c).Sound U) (hfam : Compatible blk) (B : ι)
    (R : WindowRun U (blk B).view N)
    (hsupp : ∀ i q, q ∉ (blk B).view → (R.state i).1 q = none)
    (hin : ∀ s ∈ (blk B).input, (R.state 0).1 s ≠ none)
    (hquiet : ∀ p ∈ (blk B).view, ∀ t, ¬ U.CanAttach (R.state (Fin.last N)) p t)
    {x₀ : U.State} (hJ₀ : JointInv blk x₀.1)
    (h₀ : ∀ q ∈ (blk B).view, x₀.1 q = (R.state 0).1 q) :
    ∀ x, U.FiniteProduces x₀ x → JointInv blk x.1 ∧ ∃ i : Fin (N + 1),
      (∀ q ∈ (blk B).view, x.1 q = (R.state i).1 q) ∧
      ∀ j : Fin N, i = j.castSucc → ∀ p ∈ (blk B).view, ∀ t,
        U.CanAttach x p t ↔ (p = R.pos j ∧ t = R.tile j) := by
  have hrely : ∀ y, U.FiniteProduces x₀ y → BorderInert U (blk B).view y.1 := by
    intro y hy
    refine borderInert_of_jointInv hsound hfam (jointInv_of_finiteProduces hτ hsound hfam hJ₀ hy)
      B fun s hs hnone => ?_
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hin s hs)
    have h0 : x₀.1 s = some a := (h₀ s (mem_view.mpr (Or.inr hs))).trans ha
    rw [isSubconfiguration_of_finiteProduces hy s a h0] at hnone
    cases hnone
  intro x hx
  exact ⟨jointInv_of_finiteProduces hτ hsound hfam hJ₀ hx,
    windowRun_joint hτ R hsupp hquiet h₀ hrely x hx⟩

/-- **Cross-block safety of a forced prefix.**  The special case of
`windowRun_blocks` for a forced prefix of the block run alone
(`WindowRun.ofForcedPrefix`). -/
theorem forcedPrefix_blocks {N : ℕ} (hτ : U.temperature = 1)
    (hsound : ∀ c, (blk c).Sound U) (hfam : Compatible blk) (B : ι)
    (P : ForcedPrefix U N) (hsupp : ∀ i q, q ∉ (blk B).view → (P.state i).1 q = none)
    (hin : ∀ s ∈ (blk B).input, (P.state 0).1 s ≠ none)
    (hquiet : ∀ p ∈ (blk B).view, ∀ t, ¬ U.CanAttach (P.state (Fin.last N)) p t)
    {x₀ : U.State} (hJ₀ : JointInv blk x₀.1)
    (h₀ : ∀ q ∈ (blk B).view, x₀.1 q = (P.state 0).1 q) :
    ∀ x, U.FiniteProduces x₀ x → JointInv blk x.1 ∧ ∃ i : Fin (N + 1),
      (∀ q ∈ (blk B).view, x.1 q = (P.state i).1 q) ∧
      ∀ j : Fin N, i = j.castSucc → ∀ p ∈ (blk B).view, ∀ t,
        U.CanAttach x p t ↔ (p = P.pos j ∧ t = P.tile j) :=
  windowRun_blocks hτ hsound hfam B (WindowRun.ofForcedPrefix P _) hsupp hin hquiet hJ₀ h₀

end Joint

/-! ## 4. Translation equivariance of blocks -/

namespace Block

omit [DecidableEq Label] in
/-- Translating a placement commutes with translating the configuration. -/
theorem translate_place (c : RawAssembly d (GluePort Label)) (w p : Position d)
    (t : TileType d (GluePort Label)) :
    (c.place p t).translate w = (c.translate w).place (Position.translate w p) t := by
  funext q
  by_cases hq : q = Position.translate w p
  · subst hq
    rw [Configuration.place_same, Configuration.translate_apply, Configuration.place_same]
  · rw [Configuration.place_of_ne _ _ hq]
    change c.place p t (q - w) = c (q - w)
    refine Configuration.place_of_ne _ _ fun h => hq ?_
    rw [← h]
    ext i
    simp [Position.translate]

/-- **The image of a block under the lattice translation by `v`.**  Owned and
input cells, exit faces and port alphabets move by `v`; reachable contents are
the translated ones. -/
def translate (B : Block d Label) (v : Position d) : Block d Label where
  own := {q | Position.translate (-v) q ∈ B.own}
  input := {q | Position.translate (-v) q ∈ B.input}
  exits := {e | (Position.translate (-v) e.1, e.2) ∈ B.exits}
  port q := B.port (Position.translate (-v) q)
  reach := {y | y.translate (-v) ∈ B.reach}
  arrivalRel y s t := B.arrivalRel (y.translate (-v)) (Position.translate (-v) s) t

/-- **Soundness is translation invariant.**  The obligations read only
`EnabledAt` and bond strengths, which do not see the translation. -/
theorem Sound.translate {U : System d Label} {B : Block d Label} (h : B.Sound U)
    (v : Position d) : (B.translate v).Sound U where
  supp y hy q hq := by
    have := h.supp _ hy (Position.translate (-v) q) hq
    rwa [Configuration.translate_apply] at this
  grow y hy p hp t ht hen := by
    change (y.place p t).translate (-v) ∈ B.reach
    rw [translate_place]
    exact h.grow _ hy _ hp t ht ((enabledAt_translate_iff 1 _ y (-v) p t).2 hen)
  contain y hy p f a t hqown hq hvac hpown ht hpos := by
    change (Position.translate (-v) p, f) ∈ B.exits
    have hcomm : Position.translate (-v) (Position.translate f.step p) =
        Position.translate f.step (Position.translate (-v) p) :=
      Position.translate_commute _ _ _
    have hqown' : Position.translate f.step (Position.translate (-v) p) ∈ B.own := by
      rw [← hcomm]; exact hqown
    refine h.contain _ hy (Position.translate (-v) p) f a t hqown' ?_ ?_ hpown ht hpos
    · rw [← hcomm, Configuration.translate_apply]
      exact hq
    · rw [Configuration.translate_apply]
      exact hvac
  arrive y hy s hs hvac t ht hrel := by
    change (y.place s t).translate (-v) ∈ B.reach
    rw [translate_place]
    refine h.arrive _ hy _ hs ?_ t ht hrel
    rw [Configuration.translate_apply]
    exact hvac
  port_own y hy s hs t hst := by
    refine h.port_own _ hy _ hs t ?_
    rw [Configuration.translate_apply]
    exact hst

end Block

/-! ## 5. Blocks from window runs -/

namespace Block

variable {U : System d Label} {N : ℕ}

/-- **The exit faces offered by an assembly**: the vacant cells `p` outside
`own` into which a tile at an owned cell `p + f` bonds with positive strength
to some stock tile. -/
def offeredExits (U : System d Label) (own : Set (Position d))
    (X : RawAssembly d (GluePort Label)) : Set (Position d × Direction d) :=
  {e | ∃ a t, Position.translate e.2.step e.1 ∈ own ∧
    X (Position.translate e.2.step e.1) = some a ∧ X e.1 = none ∧ e.1 ∉ own ∧
    t ∈ U.tileSet ∧ 0 < bondStrength U.glue.interactionLaw t a e.2}

/-- **The block of a window run.**  Reachable contents are the run states; the
exits are all faces some run state offers outside `own` (for a run whose own
tiles only bond inward before its end this is the final state's frontier); the
port alphabet at a cell is the set of tiles some run state holds there. -/
def ofWindowRun {W : Set (Position d)} (R : WindowRun U W N) (own input : Set (Position d)) :
    Block d Label where
  own := own
  input := input
  exits := {e | ∃ i, e ∈ offeredExits U own (R.state i).1}
  port s := {t | ∃ i, (R.state i).1 s = some t}
  reach := {y | ∃ i, y = (R.state i).1}

/-- **A window run is a sound block** (temperature one) when its states live in
`own ∪ input`, its window contains `own`, its input cells are occupied at entry,
and at its last state nothing attaches in `own`.  `grow` is the window
uniqueness of the run; `contain` is the definition of the exits; `arrive` is
vacuous because inputs are occupied from the start; `port_own` is the
definition of the port alphabet. -/
theorem ofWindowRun_sound (hτ : U.temperature = 1) {W : Set (Position d)}
    (R : WindowRun U W N) (own input : Set (Position d))
    (hsupp : ∀ i q, q ∉ own → q ∉ input → (R.state i).1 q = none)
    (hownW : ∀ p ∈ own, p ∈ W) (hin : ∀ s ∈ input, (R.state 0).1 s ≠ none)
    (hquiet : ∀ p ∈ own, ∀ t, ¬ U.CanAttach (R.state (Fin.last N)) p t) :
    (ofWindowRun R own input).Sound U where
  supp := by
    rintro y ⟨i, rfl⟩ q hq
    exact hsupp i q (fun h => hq (mem_view.mpr (Or.inl h)))
      (fun h => hq (mem_view.mpr (Or.inr h)))
  grow := by
    rintro y ⟨i, rfl⟩ p hp t ht hen
    have hcan : U.CanAttach (R.state i) p t := ⟨ht, by rw [hτ]; exact hen⟩
    cases i using Fin.lastCases with
    | last => exact absurd hcan (hquiet p hp t)
    | cast j =>
        obtain ⟨rfl, rfl⟩ := (R.unique j p (hownW p hp) t).1 hcan
        exact ⟨j.succ, (R.next_raw j).symm⟩
  contain := by
    rintro y ⟨i, rfl⟩ p f a t hqown hq hvac hpown ht hbond
    exact ⟨i, a, t, hqown, hq, hvac, hpown, ht, hbond⟩
  arrive := by
    rintro y ⟨i, rfl⟩ s hs hvac t - -
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hin s hs)
    have := R.isSubconfiguration_zero i s a ha
    rw [hvac] at this
    cases this
  port_own := by
    rintro y ⟨i, rfl⟩ s - t hst
    exact ⟨i, hst⟩

/-! ### Waiting blocks

A downstream block is idle until the upstream block places the handoff tile on
its input cell.  Its reachable contents are the *waiting content* (the entry
state with the input cell vacated) together with the run states. -/

omit [DecidableEq Label] in
/-- The entry assembly with the input cell `s₀` vacated. -/
def waitContent (X : RawAssembly d (GluePort Label)) (s₀ : Position d) :
    RawAssembly d (GluePort Label) :=
  fun q => if q = s₀ then none else X q

/-- **The block of a run that waits for one handoff tile.**  Input `{s₀}`, which
accepts only `t₀`; reachable contents: the waiting content and the run states;
exits: the faces offered by any of them. -/
def ofWaitingRun {W : Set (Position d)} (R : WindowRun U W N) (own : Set (Position d))
    (s₀ : Position d) (t₀ : TileType d (GluePort Label)) : Block d Label where
  own := own
  input := {s₀}
  exits := {e | e ∈ offeredExits U own (waitContent (R.state 0).1 s₀) ∨
    ∃ i, e ∈ offeredExits U own (R.state i).1}
  port s := if s = s₀ then {t₀} else {t | ∃ i, (R.state i).1 s = some t}
  reach := {y | y = waitContent (R.state 0).1 s₀ ∨ ∃ i, y = (R.state i).1}

/-- **A waiting run is a sound block** (temperature one).  Besides the premises of
`ofWindowRun_sound` (with the single input `s₀`, holding `t₀` at entry), the
waiting content must enable nothing on the owned cells: before the handoff tile
arrives the block does not move.  `arrive` at the waiting content is the handoff
itself: placing `t₀` on `s₀` gives the entry state. -/
theorem ofWaitingRun_sound (hτ : U.temperature = 1) {W : Set (Position d)}
    (R : WindowRun U W N) (own : Set (Position d)) (s₀ : Position d)
    (t₀ : TileType d (GluePort Label))
    (hsupp : ∀ i q, q ∉ own → q ≠ s₀ → (R.state i).1 q = none)
    (hownW : ∀ p ∈ own, p ∈ W) (hs₀ : s₀ ∉ own) (hin : (R.state 0).1 s₀ = some t₀)
    (hquiet : ∀ p ∈ own, ∀ t, ¬ U.CanAttach (R.state (Fin.last N)) p t)
    (hwait : ∀ p ∈ own, ∀ t ∈ U.tileSet,
      ¬ EnabledAt 1 U.glue.interactionLaw (waitContent (R.state 0).1 s₀) p t) :
    (ofWaitingRun R own s₀ t₀).Sound U where
  supp := by
    rintro y (rfl | ⟨i, rfl⟩) q hq
    · have h1 : q ∉ own := fun h => hq (mem_view.mpr (Or.inl h))
      have h2 : q ≠ s₀ := fun h => hq (mem_view.mpr (Or.inr h))
      simp only [waitContent, h2, if_false]
      exact hsupp 0 q h1 h2
    · exact hsupp i q (fun h => hq (mem_view.mpr (Or.inl h)))
        (fun h => hq (mem_view.mpr (Or.inr h)))
  grow := by
    rintro y (rfl | ⟨i, rfl⟩) p hp t ht hen
    · exact absurd hen (hwait p hp t ht)
    · have hcan : U.CanAttach (R.state i) p t := ⟨ht, by rw [hτ]; exact hen⟩
      cases i using Fin.lastCases with
      | last => exact absurd hcan (hquiet p hp t)
      | cast j =>
          obtain ⟨rfl, rfl⟩ := (R.unique j p (hownW p hp) t).1 hcan
          exact Or.inr ⟨j.succ, (R.next_raw j).symm⟩
  contain := by
    rintro y (rfl | ⟨i, rfl⟩) p f a t hqown hq hvac hpown ht hbond
    · exact Or.inl ⟨a, t, hqown, hq, hvac, hpown, ht, hbond⟩
    · exact Or.inr ⟨i, a, t, hqown, hq, hvac, hpown, ht, hbond⟩
  arrive := by
    rintro y (rfl | ⟨i, rfl⟩) s hs hvac t ht -
    · have hs' : s = s₀ := hs
      subst hs'
      have ht' : t = t₀ := by
        have : t ∈ (if s = s then ({t₀} : Set (TileType d (GluePort Label))) else _) := ht
        rw [if_pos rfl] at this
        exact this
      subst ht'
      refine Or.inr ⟨0, ?_⟩
      funext q
      by_cases hq : q = s
      · subst hq
        rw [Configuration.place_same, hin]
      · rw [Configuration.place_of_ne _ _ hq]
        simp only [waitContent, hq, if_false]
    · have hs' : s = s₀ := hs
      subst hs'
      have := R.isSubconfiguration_zero i s t₀ hin
      rw [hvac] at this
      cases this
  port_own := by
    rintro y (rfl | ⟨i, rfl⟩) s hs t hst
    · have hne : s ≠ s₀ := fun h => hs₀ (h ▸ hs)
      change t ∈ (if s = s₀ then _ else _)
      rw [if_neg hne]
      refine ⟨0, ?_⟩
      simpa only [waitContent, hne, if_false] using hst
    · have hne : s ≠ s₀ := fun h => hs₀ (h ▸ hs)
      change t ∈ (if s = s₀ then _ else _)
      rw [if_neg hne]
      exact ⟨i, hst⟩

end Block

/-! ## 6. Footprint contacts (T1–T5 of the P12 plan)

The static certificate of the platform is stated on owned footprints
`R : ι → Set (Position d)` and a declared-contact relation `H b b' p e` ("the
face `e` of cell `p` of block `b` touches block `b'`, and this contact is a
declared handoff").  `ContactsDeclared R H` is T1 (disjoint footprints) and T2
(every cross-block face contact is declared).  From it: T3 (`far_of_not_contact`,
an undeclared foreign cell is neither the cell nor a face neighbour), T4
(`foreign_step_preserves_canAttach`, a foreign placement off the declared
contacts does not change what attaches at a protected cell, by
`canAttach_attachState_of_far`), and T5 (`new_enable_is_contact`, a
foreign placement that newly enables a cell does so across a declared contact,
by the exact one-step effect `canAttach_attachState_iff`).

These are the geometry-side facts.  The dynamics-side facts (T11/T12: the joint
invariant along every interleaving) are `jointInv_attach` and
`jointInv_of_finiteProduces` of §3; T2 enters them through the `contain`
obligation of each block (a bond out of the block's footprint into a foreign
footprint crosses a declared contact, which the family declares as an exit). -/

section Contacts

variable {ι : Type*}

/-- **T1 + T2.**  Owned footprints are pairwise disjoint, and every face contact
between two distinct footprints is declared: if `p` is in `R b` and its
neighbour across `e` is in `R b'`, then `H b b' p e`. -/
structure ContactsDeclared (R : ι → Set (Position d))
    (H : ι → ι → Position d → Direction d → Prop) : Prop where
  /-- T1: distinct blocks own disjoint cells. -/
  disjoint : ∀ b b', b ≠ b' → ∀ p ∈ R b, p ∉ R b'
  /-- T2: every cross-block face contact is a declared one. -/
  contact : ∀ b b', b ≠ b' → ∀ p ∈ R b, ∀ e : Direction d, nbr p e ∈ R b' → H b b' p e

variable {R : ι → Set (Position d)} {H : ι → ι → Position d → Direction d → Prop}

/-- **T3: an undeclared foreign cell is far.**  A cell `q` of another block that
is not across a declared contact from `p` is neither `p` nor a face neighbour
of `p`: the exact premise of `canAttach_attachState_of_far`. -/
theorem far_of_not_contact (hC : ContactsDeclared R H) {b b' : ι} (hbb : b ≠ b')
    {p q : Position d} (hp : p ∈ R b) (hq : q ∈ R b')
    (hnot : ∀ e : Direction d, nbr p e = q → ¬ H b b' p e) :
    p ≠ q ∧ ∀ e : Direction d, nbr p e ≠ q := by
  refine ⟨fun h => hC.disjoint b b' hbb p hp (h ▸ hq), fun e he => ?_⟩
  exact hnot e he (hC.contact b b' hbb p hp e (he ▸ hq))

/-- **T4: a foreign placement off the declared contacts changes nothing at a
protected cell** (temperature one). -/
theorem foreign_step_preserves_canAttach {U : System d Label} (hτ : U.temperature = 1)
    (hC : ContactsDeclared R H) {b b' : ι} (hbb : b ≠ b') {p q : Position d}
    (hp : p ∈ R b) (hq : q ∈ R b') (hnot : ∀ e : Direction d, nbr p e = q → ¬ H b b' p e)
    {st : U.State} {u : TileType d (GluePort Label)} (hu : U.CanAttach st q u)
    (t : TileType d (GluePort Label)) :
    U.CanAttach (U.attachState st q u hu) p t ↔ U.CanAttach st p t :=
  let hfar := far_of_not_contact hC hbb hp hq hnot
  canAttach_attachState_of_far U hτ st hu hfar.1 hfar.2 t

/-- **T5: a new cross-block enablement is a declared handoff** (temperature
one).  If placing `u` at the cell `q` of block `b` makes `t` attachable at the
cell `p` of another block `b'` where it was not attachable before, then `q` is
the neighbour of `p` across some face `e` and that contact is declared.  The
proof reads the exact one-step effect: the new attachment must be supported by
the placed tile. -/
theorem new_enable_is_contact {U : System d Label} (hτ : U.temperature = 1)
    (hC : ContactsDeclared R H) {b b' : ι} (hbb : b ≠ b') {p q : Position d}
    (hq : q ∈ R b) (hp : p ∈ R b') {st : U.State} {u t : TileType d (GluePort Label)}
    (hu : U.CanAttach st q u) (hbefore : ¬ U.CanAttach st p t)
    (hafter : U.CanAttach (U.attachState st q u hu) p t) :
    ∃ e : Direction d, nbr p e = q ∧ H b' b p e := by
  rw [canAttach_attachState_iff U hτ st hu p t] at hafter
  obtain ⟨-, hold | ⟨-, -, e, he, -⟩⟩ := hafter
  · exact absurd hold hbefore
  · exact ⟨e, he, hC.contact b' b (Ne.symm hbb) p hp e (he ▸ hq)⟩

end Contacts

/-! ## 7. Bridge to `RegionForced`

`RegionForced` (`Tile.ATAM.RegionForcedPrefix`) consumes the environment as
`RimClean S region entry st`.  For a block whose view is its region plus one
entry cell, border-inertness of the view is rim cleanliness, so under the joint
invariant of §3 every block with an occupied entry is rim-clean. -/

/-- **Border-inert view ⇒ clean rim.** -/
theorem rimClean_of_borderInert {S : System d Label} {region : Finset (Position d)}
    {entry : Position d} {st : S.State}
    (h : BorderInert S {q | q ∈ region ∨ q = entry} st.1) :
    RimClean S region entry st := by
  intro p hp hvac e hout hentry t ht
  unfold contribution
  cases hq : st.1 (Position.translate e.step p) with
  | none => rfl
  | some a =>
      refine h p (by rw [Set.mem_setOf_eq]; exact Or.inl hp) hvac e a (fun hm => ?_) hq t ht
      rw [Set.mem_setOf_eq] at hm
      exact hm.elim hout hentry

/-- **Rim cleanliness from the joint invariant.**  In a compatible family of
sound blocks, a block whose owned cells are the finite region `region` and
whose only input is `entry`, at a joint state satisfying the joint invariant
with `entry` occupied, is rim-clean in the sense of `RegionForced`. -/
theorem rimClean_of_jointInv {U : System d Label} {ι : Type*} {blk : ι → Block d Label}
    (hsound : ∀ c, (blk c).Sound U) (hfam : Compatible blk) {st : U.State}
    (hJ : JointInv blk st.1) (B : ι) {region : Finset (Position d)} {entry : Position d}
    (hown : (blk B).own = ↑region) (hinput : (blk B).input = {entry})
    (hentry : st.1 entry ≠ none) : RimClean U region entry st := by
  apply rimClean_of_borderInert
  have hview : (blk B).view = {q | q ∈ region ∨ q = entry} := by
    ext q
    simp [Block.view, hown, hinput]
  rw [← hview]
  refine borderInert_of_jointInv hsound hfam hJ B fun s hs => ?_
  rw [hinput] at hs
  rw [Set.mem_singleton_iff.mp hs]
  exact hentry

#print axioms canAttach_iff_of_window
#print axioms windowRun_joint
#print axioms windowRun_blocks
#print axioms jointInv_of_finiteProduces
#print axioms jointInv_place
#print axioms arrivalCompatible_of_forall
#print axioms borderInert_of_jointInv
#print axioms forcedPrefix_blocks
#print axioms Block.Sound.translate
#print axioms Block.ofWindowRun_sound
#print axioms Block.ofWaitingRun_sound
#print axioms new_enable_is_contact
#print axioms foreign_step_preserves_canAttach
#print axioms rimClean_of_jointInv

end Tile.Construction.Probe.CrossBlock
