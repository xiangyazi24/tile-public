/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.CanonicalSimulation

@[expose] public section


/-!
# Terminal soundness is a liveness statement

Definition 2.1(2) of MPSTWW14 (Meunier et al., arXiv v2 p. 11, long version) asks for an equality of terminal
images:

```
{ R*(a') | a' in A_2[S] } = A_2[T].
```

Only one direction of that equality is an obligation here.  The other is
already derived: `CanonicalSimulationCertificate.terminal_complete` takes a
canonical representative of a terminal target assembly, extends it to a
terminal simulator state by the maximal-chain theorem, and pushes it back
through `follows`, with no extra hypothesis.  So the certificate's
`terminal_sound` field carries the whole residual weight of clause (2).

This file says what that weight is.  Terminal soundness is not a statement
about decoding at all; contrapositively it is pure liveness:

> if the decoded assembly still admits a legal target attachment, the simulator
> still admits a legal attachment somewhere.

`OpenFrontierIsLive` states exactly that, and `terminal_sound_of_openFrontier`
derives the field from it together with image soundness -- which the same
certificate already supplies, so no new global input is introduced.

The paper does not prove this for its Section 4 construction.  Section 4 ends
at the representation function and the acknowledgements; there is no
clause-by-clause verification of Definition 2.1 of MPSTWW14, no terminal-assembly argument,
and no deadlock-freedom lemma.  Worse, the tempting shortcut is unavailable: a
decoded supertile need *not* be finished, because Section 4.2.5 fixes the
represented tile as soon as the selection row completes, while the output-side
computation continues afterwards.  So "represented neighbour" does not give
"neighbour has built its output supersides", and the frontier has to be
serviced by naming who is responsible for it.

`FrontierOwnership` is that naming, and it is deliberately parameterized by an
arbitrary owner type.  The construction chooses what an owner is -- an output
trunk, a launch branch, an input probe, a centre winner, a selection row -- and
owes two independent facts: every open target frontier has one, and an owner
always has something to do.  Retirement cases (an all-`n` output side, a loser
probe blocked at the centre, an output launch blocked by the h overlap) are not
exceptions to be enumerated: they are discharged by handing ownership to
whoever is still live, inside the proof of `owns_frontier`.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-! ## 1. The liveness statement -/

/-- **An open target frontier keeps the simulator alive.**

Whenever a producible simulator state decodes to a target state that still
admits a legal attachment, the simulator itself still admits one -- anywhere,
by any tile.  The target attachment already carries vacancy at its own cell, so
no separate "still undecoded" hypothesis is needed. -/
def OpenFrontierIsLive
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ (source : simulator.State), simulator.Producible source →
    ∀ (alpha : target.State), target.Producible alpha →
      alpha.1 = R.represented slice source.1 →
      ∀ (y : Geometry.Position targetDim)
        (t : TileType targetDim (GluePort TargetLabel)),
        target.CanAttach alpha y t →
          ∃ (cell : Geometry.Position simulatorDim)
            (tile : TileType simulatorDim (GluePort SimulatorLabel)),
            simulator.CanAttach source cell tile

/-- **Terminal soundness from liveness.**  The only other input is image
soundness, which the certificate already carries. -/
theorem terminal_sound_of_openFrontier
    (himage : ∀ source : simulator.State, simulator.Producible source →
      target.RawProducible (R.represented slice source.1))
    (hlive : OpenFrontierIsLive R slice simulator target)
    (source : simulator.State) (hsource : simulator.Producible source)
    (hterminal : simulator.Terminal source) :
    target.RawTerminal (R.represented slice source.1) := by
  obtain ⟨alpha, halpha, hdecode⟩ := himage source hsource
  refine ⟨alpha, halpha, ?_, hdecode⟩
  rw [System.terminal_iff_no_canAttach]
  intro y t hattach
  obtain ⟨cell, tile, hsim⟩ := hlive source hsource alpha halpha hdecode y t hattach
  exact (System.terminal_iff_no_canAttach simulator source).mp hterminal cell tile hsim

/-! ## 2. Who is responsible for a frontier -/

/-- The compositional form: every open target frontier has an owner, and an
owner always has a move.

`Owner` is whatever the construction wants it to be.  The point of the split is
that neither field mentions the other's subject: `owns_frontier` is a statement
about the decoded image and the causal structure that produced it, and
`owner_enabled` is a statement about tiles and glues. -/
structure FrontierOwnership
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) (Owner : Type*) where
  /-- Some causal process is responsible for a target cell, in a given state. -/
  Owns : simulator.State → Geometry.Position targetDim → Owner → Prop
  /-- **Every open target frontier is owned.**  Retired branches -- an all-`n`
  output side, a loser probe blocked at the centre, a launch blocked by the h
  overlap -- are handled here by handing the cell to whoever is still live. -/
  owns_frontier :
    ∀ (source : simulator.State), simulator.Producible source →
      ∀ (alpha : target.State), alpha.1 = R.represented slice source.1 →
        ∀ (y : Geometry.Position targetDim)
          (t : TileType targetDim (GluePort TargetLabel)),
          target.CanAttach alpha y t → ∃ o : Owner, Owns source y o
  /-- **An owner always has a move.** -/
  owner_enabled :
    ∀ (source : simulator.State), simulator.Producible source →
      ∀ (y : Geometry.Position targetDim) (o : Owner), Owns source y o →
        ∃ (cell : Geometry.Position simulatorDim)
          (tile : TileType simulatorDim (GluePort SimulatorLabel)),
          simulator.CanAttach source cell tile

namespace FrontierOwnership

variable {Owner : Type*}

/-- The two fields compose into liveness. -/
theorem openFrontierIsLive (F : FrontierOwnership R slice simulator target Owner) :
    OpenFrontierIsLive R slice simulator target := by
  intro source hsource alpha _halpha hdecode y t hattach
  obtain ⟨o, ho⟩ := F.owns_frontier source hsource alpha hdecode y t hattach
  exact F.owner_enabled source hsource y o ho

/-- Hence terminal soundness. -/
theorem terminal_sound (F : FrontierOwnership R slice simulator target Owner)
    (himage : ∀ source : simulator.State, simulator.Producible source →
      target.RawProducible (R.represented slice source.1))
    (source : simulator.State) (hsource : simulator.Producible source)
    (hterminal : simulator.Terminal source) :
    target.RawTerminal (R.represented slice source.1) :=
  terminal_sound_of_openFrontier himage F.openFrontierIsLive source hsource hterminal

end FrontierOwnership

/-! ## 3. Owners that pass the buck

`owner_enabled` asks an owner for a move outright.  That is too much to ask of
the construction's own vocabulary: some branches are *meant* to stop.  An
output side whose code is all one symbol has nothing left to write; a losing
probe is blocked at a centre another probe claimed; a launch can be blocked by a
neighbouring supertile that already exists.  None of those owners has a move,
and none of them is a defect.

What is true of them is that responsibility has moved on.  A blocked owner is
blocked *by something present*, and that something belongs to an owner further
along.  So the usable shape is a three-way step -- a move, or discharge, or a
hand-off to a strictly later owner -- and a rank that makes the hand-offs
terminate.

The rank is doing the only real work here, and it is worth being plain about
what it has to be: a quantity of the *owner*, not of the state, so that the
hand-off cannot circle back.  With a constant rank the third branch is
unusable, and the step degenerates to `owner_enabled` itself. -/

/-- **A move, after finitely many hand-offs.**  If every owner either has a
move, or hands the cell to a strictly lower-ranked owner, then every owner has
a move. -/
theorem owner_enabled_of_transfer {Owner : Type*}
    (Owns : simulator.State → Geometry.Position targetDim → Owner → Prop)
    (rank : Owner → ℕ)
    (step : ∀ (source : simulator.State), simulator.Producible source →
      ∀ (y : Geometry.Position targetDim) (o : Owner), Owns source y o →
        (∃ (cell : Geometry.Position simulatorDim)
          (tile : TileType simulatorDim (GluePort SimulatorLabel)),
          simulator.CanAttach source cell tile) ∨
        (∃ o' : Owner, Owns source y o' ∧ rank o' < rank o))
    (source : simulator.State) (hsource : simulator.Producible source)
    (y : Geometry.Position targetDim) (o : Owner) (ho : Owns source y o) :
    ∃ (cell : Geometry.Position simulatorDim)
      (tile : TileType simulatorDim (GluePort SimulatorLabel)),
      simulator.CanAttach source cell tile := by
  suffices h : ∀ n : ℕ, ∀ w : Owner, rank w ≤ n → Owns source y w →
      ∃ (cell : Geometry.Position simulatorDim)
        (tile : TileType simulatorDim (GluePort SimulatorLabel)),
        simulator.CanAttach source cell tile from
    h (rank o) o le_rfl ho
  intro n
  induction n with
  | zero =>
      intro w hle hw
      rcases step source hsource y w hw with hmove | ⟨w', _, hlt⟩
      · exact hmove
      · exact absurd hlt (by omega)
  | succ n ih =>
      intro w hle hw
      rcases step source hsource y w hw with hmove | ⟨w', hw', hlt⟩
      · exact hmove
      · exact ih w' (by omega) hw'

/-- The ownership bundle assembled from a ranked hand-off step. -/
def FrontierOwnership.ofTransfer {Owner : Type*}
    (Owns : simulator.State → Geometry.Position targetDim → Owner → Prop)
    (owns_frontier :
      ∀ (source : simulator.State), simulator.Producible source →
        ∀ (alpha : target.State), alpha.1 = R.represented slice source.1 →
          ∀ (y : Geometry.Position targetDim)
            (t : TileType targetDim (GluePort TargetLabel)),
            target.CanAttach alpha y t → ∃ o : Owner, Owns source y o)
    (rank : Owner → ℕ)
    (step : ∀ (source : simulator.State), simulator.Producible source →
      ∀ (y : Geometry.Position targetDim) (o : Owner), Owns source y o →
        (∃ (cell : Geometry.Position simulatorDim)
          (tile : TileType simulatorDim (GluePort SimulatorLabel)),
          simulator.CanAttach source cell tile) ∨
        (∃ o' : Owner, Owns source y o' ∧ rank o' < rank o)) :
    FrontierOwnership R slice simulator target Owner where
  Owns := Owns
  owns_frontier := owns_frontier
  owner_enabled := fun source hsource y o ho =>
    owner_enabled_of_transfer Owns rank step source hsource y o ho

/-- **The degenerate reading.**  A constant rank makes the hand-off branch
unreachable, so the ranked step is exactly `owner_enabled` again and buys
nothing.  Recorded so the refinement is not mistaken for one. -/
theorem transfer_constant_rank {Owner : Type*} (c : ℕ)
    {o o' : Owner} (h : (fun _ : Owner => c) o' < (fun _ : Owner => c) o) :
    False :=
  absurd h (by simp)

end Simulation
end Tile

namespace Tile.Simulation
#check OpenFrontierIsLive
#check terminal_sound_of_openFrontier
#check FrontierOwnership.terminal_sound

#print axioms terminal_sound_of_openFrontier
#print axioms FrontierOwnership.openFrontierIsLive
#print axioms FrontierOwnership.terminal_sound
#print axioms owner_enabled_of_transfer
#print axioms FrontierOwnership.ofTransfer
end Tile.Simulation
