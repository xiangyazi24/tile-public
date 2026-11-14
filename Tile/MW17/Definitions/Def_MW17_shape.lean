/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_defs
import Mathlib.Computability.TuringMachine.PostTuringMachine
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# MW17 Theorem 1.2: shape interface, bounded Turing machines, Section 7 reduction (definitions only)

Frozen (the frozen statement list) from reading C (the source analysis) section 5; statements of the theorems are in
`Thm_MW17_shape.lean` and `Thm_MW17_thm12.lean`.  Deviations from reading C are listed in
`notes/THM12-FREEZE-613.md`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

abbrev TTy (Label : Type*) :=
  TileType 2 (GluePort Label)

abbrev Raw (Label : Type*) :=
  RawAssembly 2 (GluePort Label)

/-- MW17 Definition 2.1, source side: supports represented from producible
terminal source states. No target legality, target producibility, label equality,
or dynamics clause is included. -/
def RepresentedTerminalShapes
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N))) :
    Set (Set Pos) :=
  {D | ∃ a : S.State,
    S.Producible a ∧ S.Terminal a ∧
      (R.represented (SliceEmbedding.sameDimension 2) a.1).support = D}

/-- MW17 Definition 2.1, target side. -/
def TargetTerminalShapes (N : ℕ) : Set (Set Pos) :=
  {D | ∃ b : (FlippedL.system.{u} N).State,
    (FlippedL.system.{u} N).Producible b ∧
    (FlippedL.system.{u} N).Terminal b ∧ b.1.support = D}

/-- MW17 Definition 2.1: equality only of terminal supports. -/
def EquivalentTerminalShapes
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N))) : Prop :=
  RepresentedTerminalShapes S N m R = TargetTerminalShapes.{u} N

/-- The separate represented-seed support equality displayed in printed
Theorem 6.1. -/
def SeedShapeMatches
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N))) : Prop :=
  (R.represented (SliceEmbedding.sameDimension 2) S.seed).support =
    (FlippedL.seed.{u} N).support

/-- Reading A's sufficient no-erasure specialization. This is not general
representation validity and is stronger than the preferred main theorem. -/
def NonemptyDecodes
    {simulatorTile targetTile : Type*} {m : ℕ+}
    (R : Representation 2 2 m simulatorTile targetTile) : Prop :=
  ∀ c, c.support.Nonempty → ∃ t, R.decode c = some t

/-- The exact three facts consumed by the Theorem 6.1 proof after refactoring away from
`EquivalentProductions` (this is the structure `MW17.ShapeHyp` of the frozen statement list, renamed).

Z: every producible source tile is in the simulation zone.
Seed: every seed tile lies in the cage `[-m, 2m) × [-m, 2m)`.  (FREEZE NOTE: Reading C stated only
`p 1 < 2m`; the proof consumes the full cage, which both repaired hypotheses supply, see
`notes/THM12-FREEZE-613.md`.)
T: every producible terminal source assembly occupies target block (N+1,10). -/
structure ShapeFacts
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+) : Prop where
  zone : ∀ a : S.State, S.Producible a →
    a.1.support ⊆ simulationZone m N
  seedCage : ∀ p ∈ S.seed.support,
    -(m : ℤ) ≤ p 0 ∧ p 0 < 2 * (m : ℤ) ∧ -(m : ℤ) ≤ p 1 ∧ p 1 < 2 * (m : ℤ)
  terminalTop : ∀ a : S.State, S.Producible a → S.Terminal a →
    (extract m a.1 (![((N : ℤ) + 1), 10] : Pos)).support.Nonempty

namespace BoundedTM

open Turing

/-- Blank plus the binary input alphabet. -/
inductive Symbol
  | blank
  | zero
  | one
  deriving DecidableEq

instance : Inhabited Symbol := ⟨.blank⟩

abbrev Input := List Bool

/-- Binary input encoded on the TM0 tape. -/
def encodeInput (x : Input) : List Symbol :=
  x.map fun b => if b then .one else .zero

/-- Finite-control deterministic one-tape machine based on Mathlib TM0.
`Supports` is the trusted finite-control condition; `accepting` labels are a
subset of the supported labels. -/
structure Machine (Q : Type*) [Inhabited Q] [DecidableEq Q] where
  transition : Turing.TM0.Machine Symbol Q
  states : Finset Q
  supports : Turing.TM0.Supports transition (↑states : Set Q)
  accepting : Finset Q
  accepting_subset : accepting ⊆ states

/-- TM0 configurations are head-relative, so an absolute head coordinate is
carried separately for a standard tape-space measure. -/
structure LocatedCfg (Q : Type*) [Inhabited Q] where
  core : Turing.TM0.Cfg Symbol Q
  head : ℤ

variable {Q : Type*} [Inhabited Q] [DecidableEq Q]

/-- Initial TM0 configuration with the first input symbol under the head. -/
def initial (x : Input) : LocatedCfg Q :=
  ⟨Turing.TM0.init (encodeInput x), 0⟩

/-- One TM0 step, instrumented only with the absolute head coordinate. -/
def Machine.step (M : Machine Q) (c : LocatedCfg Q) :
    Option (LocatedCfg Q) :=
  match M.transition c.core.q c.core.Tape.1 with
  | none => none
  | some (q', action) =>
      let tape' :=
        match action with
        | .move d => c.core.Tape.move d
        | .write a => c.core.Tape.write a
      let head' :=
        match action with
        | .move .left => c.head - 1
        | .move .right => c.head + 1
        | .write _ => c.head
      some ⟨⟨q', tape'⟩, head'⟩

/-- Exact bounded execution. It stutters at the first halted configuration. -/
def Machine.runFor (M : Machine Q) (x : Input) : ℕ → LocatedCfg Q
  | 0 => initial x
  | k + 1 =>
      match M.step (M.runFor x k) with
      | none => M.runFor x k
      | some c => c

/-- The configuration after `k` transitions is halted. Because `runFor` stutters,
this is also the usual “halted by time k” predicate. -/
def Machine.HaltedBy (M : Machine Q) (x : Input) (k : ℕ) : Prop :=
  M.step (M.runFor x k) = none

/-- Exact first halting time. -/
def Machine.FirstHaltsAt (M : Machine Q) (x : Input) (k : ℕ) : Prop :=
  M.HaltedBy x k ∧ ∀ j, j < k → ¬M.HaltedBy x j

/-- Acceptance means halting in a designated accepting control label. -/
def Machine.Accepts (M : Machine Q) (x : Input) : Prop :=
  ∃ k, M.HaltedBy x k ∧ (M.runFor x k).core.q ∈ M.accepting

/-- During the first `k` transitions, all visited head positions and all initial
input positions fit in one interval of at most `bound` tape cells. -/
def Machine.UsesSpaceThrough
    (M : Machine Q) (x : Input) (k bound : ℕ) : Prop :=
  ∃ lo hi : ℤ,
    lo ≤ hi ∧ hi - lo + 1 ≤ (bound : ℤ) ∧
    (∀ j, j ≤ k → lo ≤ (M.runFor x j).head ∧ (M.runFor x j).head ≤ hi) ∧
    (∀ i, i < x.length → lo ≤ (i : ℤ) ∧ (i : ℤ) ≤ hi)

/-- “Halts on every input within t(n) steps using s(n) cells.” Time and space
are upper bounds, as in standard complexity terminology. -/
def Machine.HaltsWithinTimeSpace
    (M : Machine Q) (t s : ℕ → ℕ) : Prop :=
  ∀ x : Input, ∃ k,
    k ≤ t x.length ∧ M.HaltedBy x k ∧
      M.UsesSpaceThrough x k (s x.length)

/-- Exact largeness property used by the Section 7 contradiction: accepted
inputs occur at arbitrarily large values of the prescribed geometric time bound. -/
def Machine.AcceptingTimeUnbounded
    (M : Machine Q) (t : ℕ → ℕ) : Prop :=
  ∀ K, ∃ x : Input, M.Accepts x ∧ K ≤ t x.length

/-- Two-state accept-all scanner used by the existential repaired theorem. -/
inductive ScanState
  | scan
  | accept
  deriving DecidableEq

instance : Inhabited ScanState := ⟨.scan⟩

/-- Scan right over binary symbols; on the first blank, perform one write step
into the accepting state, which then halts. -/
def scanTransition : Turing.TM0.Machine Symbol ScanState
  | .scan, .blank => some (.accept, .write .blank)
  | .scan, .zero => some (.scan, .move .right)
  | .scan, .one => some (.scan, .move .right)
  | .accept, _ => none

/-- The finite-supported TM0 wrapper for `scanTransition`. -/
def scanRightMachine : Machine ScanState where
  transition := scanTransition
  states := {ScanState.scan, ScanState.accept}
  supports := by
    constructor
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    · intro q a q' s h hq
      cases q' <;> simp
  accepting := {ScanState.accept}
  accepting_subset := by
    intro q hq
    simp at hq
    simp [hq]

end BoundedTM

/-- One fixed glue physics and one fixed tile inventory; only the finite seed
may depend on the input. -/
structure SimulatorFamily (Label : Type*) [DecidableEq Label] where
  glue : GluePhysics Label
  tileSet : Finset (TTy Label)
  system : BoundedTM.Input → System 2 Label
  same_glue : ∀ x, (system x).glue = glue
  same_tileSet : ∀ x, (system x).tileSet = tileSet
  temperatureOne : ∀ x, (system x).TemperatureOne

/-- Integer-coordinate half-open rectangle `[0,width) × [0,height)`. -/
def rectangle (width height : ℕ) : Set Pos :=
  {p | 0 ≤ p 0 ∧ p 0 < (width : ℤ) ∧
       0 ≤ p 1 ∧ p 1 < (height : ℤ)}

/-- Literal final window of Theorem 1.2. The subtraction `t(n)-1` is natural
(truncated), exactly as in the printed natural-number formula. -/
def finalWindow (t B : ℕ → ℕ) (n : ℕ) : Set Pos :=
  let b := B n * (t n - 1)
  {p | (b : ℤ) + 1 ≤ p 0 ∧ p 0 < ((b + B n : ℕ) : ℤ) ∧
       0 ≤ p 1 ∧ p 1 < (B n : ℤ)}

/-- At least one `H` occurs, and every occurrence of `H` is on the globally
rightmost occupied column. This is the literal positive side of the printed
biconditional; rejection is not strengthened to “no H anywhere.” -/
def HasAnswerOnRightmostColumn
    {Label : Type*} [DecidableEq Label]
    (a : Raw Label) (H : TTy Label) : Prop :=
  (∃ p, a p = some H) ∧
    ∀ p, a p = some H → ∀ q ∈ a.support, q 0 ≤ p 0

/-- Literal conditions 1–2 of printed Theorem 1.2, including `B(n) ≥ s(n)`,
one common inventory/glue physics, all producible terminal outcomes, the exact
last-slab window, and the complete rightmost-H predicate iff acceptance. -/
def BoundedSimulation
    {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t s B : ℕ → ℕ)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label) : Prop :=
  (∀ n, s n ≤ B n) ∧
  H ∈ F.tileSet ∧
  ∀ x : BoundedTM.Input,
    (F.system x).seed.support ⊆ rectangle (B x.length) (B x.length) ∧
    ∀ a : (F.system x).State,
      (F.system x).Producible a → (F.system x).Terminal a →
        a.1.support ⊆ rectangle (t x.length * B x.length) (B x.length) ∧
        (a.1.support ∩ finalWindow t B x.length).Nonempty ∧
        (HasAnswerOnRightmostColumn a.1 H ↔ M.Accepts x)

/-- Two fresh labels: horizontal `H→t₁` and vertical `t₁/t₂`. -/
abbrev Section7Label (Label : Type*) := Sum Label (Fin 2)

/-- Old glue strengths are retained; each fresh glue has strength one. -/
def section7Physics {Label : Type*} (G : GluePhysics Label) :
    GluePhysics (Section7Label Label) :=
  match G with
  | ⟨strength⟩ =>
      ⟨fun tag =>
        match tag with
        | .inl old => strength old
        | .inr _ => 1⟩

/-- Retag old labels. The distinguished tile `H` alone receives the fresh
horizontal glue on its east face. -/
noncomputable def retagTile
    {Label : Type*} [DecidableEq Label]
    (H tile : TTy Label) : TTy (Section7Label Label) :=
  fun d =>
    if tile = H ∧ d = east then some (Sum.inr 0)
    else (tile d).map Sum.inl

/-- Fresh starter `t₁`: west horizontal glue and north vertical glue. -/
def rayStart (Label : Type*) : TTy (Section7Label Label) :=
  mkTile (some (Sum.inr 1)) none none (some (Sum.inr 0))

/-- Fresh vertical repeater `t₂`. -/
def rayUp (Label : Type*) : TTy (Section7Label Label) :=
  mkTile (some (Sum.inr 1)) none (some (Sum.inr 1)) none

/-- Uniform augmented inventory; cardinality is at most `|V|+2`. -/
noncomputable def section7Inventory
    {Label : Type*} [DecidableEq Label]
    (V : Finset (TTy Label)) (H : TTy Label) :
    Finset (TTy (Section7Label Label)) :=
  (V.image (retagTile H)) ∪ {rayStart Label, rayUp Label}

/-- Alignment repair: shift east by `B` exactly for even prescribed time. -/
def parityShift (time B : ℕ) : Pos :=
  ![if time % 2 = 0 then (B : ℤ) else 0, 0]

/-- Recode any occurrence of `H` already present in the seed. -/
noncomputable def retagAssembly
    {Label : Type*} [DecidableEq Label]
    (H : TTy Label) (a : Raw Label) : Raw (Section7Label Label) :=
  fun p => (a p).map (retagTile H)

/-- Recode and parity-translate the input seed. -/
noncomputable def section7Seed
    {Label : Type*} [DecidableEq Label]
    (H : TTy Label) (time B : ℕ) (a : Raw Label) :
    Raw (Section7Label Label) :=
  (retagAssembly H a).translate (parityShift time B)

/-- Construction identity for one uniform Section 7 augmented family. No shape
or terminal conclusion is stored in this predicate. -/
def IsSection7Augmentation
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label)
    (t B : ℕ → ℕ)
    (F' : SimulatorFamily (Section7Label Label)) : Prop :=
  F'.glue = section7Physics F.glue ∧
  F'.tileSet = section7Inventory F.tileSet H ∧
  ∀ x, (F'.system x).seed =
    section7Seed H (t x.length) (B x.length) (F.system x).seed

/-- Section 7's footnote-35 decoder: empty is undefined and every nonempty
content maps to one fixed target tile. -/
def ConstantOccupancyDecoder
    {A B : Type*} {m : ℕ+}
    (R : Representation 2 2 m A B) (target : B) : Prop :=
  R.EmptyUndefined ∧
    ∀ c, c.support.Nonempty → R.decode c = some target

end MW17
