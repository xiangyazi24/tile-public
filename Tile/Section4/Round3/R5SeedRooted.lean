/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ServiceInstallLayout
public import Tile.Section4.Round3.Tdn12Q6serJoin
public import Tile.ATAM.FiniteWindow
public import Tile.Section4.Round3.R5ServiceGate

@[expose] public section


/-!
# SeedRooted: the Q6SER first LU sits on the TDN_12 gate (BOARD P13/P15, I2)

`R5CommitLegal.SeedRooted` (a seed-classified tile at a decoder centre is the seed's own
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
   `Tdn12Q6serJoin.initialGate = (-1,1,0)`, the first station's parent;
   `launch_parent_occupied`: whenever the writer entry cut holds, that cell is occupied
   (from `entryOcc_eq`), and every enabled move of the scoped window is the LU launch
   (`launch_only`).
2. **Coordinates, installed R5 frame** (`reader_below_eq_gate`): the receiver's first
   Q6SER reader cell `readerCell n b s` has `−z` neighbour exactly the sender's chain-0
   final gate `gateCell n b s` (both are cube offsets `rotSide s (gX, gY, z)` of the
   destination block, `z = 1` and `z = 0`; this is `c0_gate_reader_in_box`'s
   `U = G + (0,0,1)`).
3. **The gate transaction** (`gate_below_reader_after_gate`): in the state after the
   gate move of `R5ServiceGate.gate_transaction`, the reader's `−z` neighbour is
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
`R5Witness`; it is not restated here.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SeedRooted

open Tile.ATAM Tile.Geometry

/-- The downward face, `−z`. -/
def zDown : Direction 3 := ⟨2, .negative⟩

/-- The cell directly below `p`. -/
def below (p : Position 3) : Position 3 := Position.translate zDown.step p

/-! ## 1. Native Q6SER frame -/

section Native

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverQ6ser
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.ProbeRowsAllCuts
open Tile.Section4.Round3.P5DiagnosticInitialMaterial
open Tile.Section4.Round3.Q6serRetFrame
open Tile.Section4.Round3.RetCutProducerJoin
open Tile.Section4.Round3.Q6serChainJoin
open Tile.Section4.Round3.Q6serChainMaterial
open Tile.Section4.Round3.Tdn12Q6serJoin

/-- The `−z` neighbour of the launch cell `(-1,1,1)` is the launch parent
`initialGate = (-1,1,0)`. -/
theorem launch_below_eq (C M : ℕ) (I : DeliveredInput C M) :
    below (entryMove C M I).1 = initialGate := by
  rw [entryMove_eq]
  funext k
  fin_cases k <;>
    simp [below, zDown, Position.translate, Direction.step, AxisSign.coefficient,
      initialGate, pos]

end Native

/-! ## 2. Installed R5 frame: the reader sits on the gate -/

section Installed

open Tile.ATAM.R5Service (Macro Side)
open Tile.Section4.Round3.R5ServiceInstallLayout

/-- **The `−z` neighbour of the receiver's first Q6SER reader is the sender's chain-0
final gate** (`U = G + (0,0,1)`). -/
theorem reader_below_eq_gate (n : ℕ) (b : Macro) (s : Side) :
    below (readerCell n b s) = gateCell n b s := by
  rw [readerCell_eq_at, gateCell_eq_at]
  funext k
  fin_cases k <;> fin_cases s <;>
    simp [below, zDown, Position.translate, Direction.step, AxisSign.coefficient,
      RetentionR5Commit.at_, RetentionR5Home.vec, rotSide]

/-- **After the gate move, the reader's `−z` neighbour holds the gate tile**, and it
keeps it in every larger assembly (tiles are never removed). -/
theorem gate_below_reader_after_gate {SL : Type} [DecidableEq SL] (S : System 3 SL)
    (n : ℕ) (b : Macro) (s : Side) (st : S.State) (τ : TileType 3 (GluePort SL))
    (hcan : S.CanAttach st (gateCell n b s) τ) (st' : S.State)
    (hsub : Configuration.IsSubconfiguration (S.attachState st _ _ hcan).1 st'.1) :
    st'.1 (below (readerCell n b s)) = some τ := by
  apply hsub
  rw [reader_below_eq_gate, S.attachState_val, Configuration.place_same]

end Installed

/-! ## 3. Persistence over all producible states -/

section Persist

variable {SL : Type} [DecidableEq SL]

/-- **The runtime premise (BOARD I2)**: every enabled placement of a `K` tile at a
producible state finds its `−z` cell occupied. For `K` = the Q6SER first `R1_LU`
types this is the dispatch forward direction at the reader cell (see the module
docstring). -/
def LaunchOnGate (S : System 3 SL) (K : TileType 3 (GluePort SL) → Prop) : Prop :=
  ∀ x : S.State, S.Producible x → ∀ (p : Position 3) (t : TileType 3 (GluePort SL)),
    K t → S.CanAttach x p t → x.1 (below p) ≠ none

/-- The seed carries no `K` tile without its `−z` cell. -/
def SeedOnGate (S : System 3 SL) (K : TileType 3 (GluePort SL) → Prop) : Prop :=
  ∀ (p : Position 3) (τ : TileType 3 (GluePort SL)),
    S.seedState.1 p = some τ → K τ → S.seedState.1 (below p) ≠ none

omit [DecidableEq SL] in
theorem place_ne_none {c : Configuration (Position 3) (TileType 3 (GluePort SL))}
    (q : Position 3) (t : TileType 3 (GluePort SL)) {r : Position 3} (hr : c r ≠ none) :
    c.place q t r ≠ none := by
  by_cases hrq : r = q
  · subst hrq
    rw [Configuration.place_same]
    exact Option.some_ne_none t
  · rw [Configuration.place_of_ne _ _ hrq]
    exact hr

/-- **Persistence**: under `SeedOnGate` and `LaunchOnGate`, in every producible state
(finite or limit) a `K` tile at `p` has `p − z` occupied. -/
theorem below_occupied_of_launch (S : System 3 SL) (K : TileType 3 (GluePort SL) → Prop)
    (hseed : SeedOnGate S K) (hmove : LaunchOnGate S K)
    {st : S.State} (hst : S.Producible st) (p : Position 3)
    (τ : TileType 3 (GluePort SL)) (hp : st.1 p = some τ) (hK : K τ) :
    st.1 (below p) ≠ none := by
  have key : ∀ y : S.State, S.FiniteProduces S.seedState y →
      ∀ (q : Position 3) (σ : TileType 3 (GluePort SL)),
        y.1 q = some σ → K σ → y.1 (below q) ≠ none := by
    intro y hy
    change Relation.ReflTransGen S.OneStep S.seedState y at hy
    induction hy with
    | refl => exact hseed
    | @tail a c ha hac ih =>
        obtain ⟨r, t, hcan, rfl⟩ := (S.oneStep_iff_exists_canAttach a c).1 hac
        intro q σ hq hσ
        rw [S.attachState_val] at hq ⊢
        by_cases hqr : q = r
        · subst hqr
          rw [Configuration.place_same] at hq
          cases hq
          exact place_ne_none _ _
            (hmove a (System.FiniteProduces.toProduces S ha) q _ hσ hcan)
        · rw [Configuration.place_of_ne _ _ hqr] at hq
          exact place_ne_none _ _ (ih q σ hq hσ)
  obtain ⟨fin, hfin, -, hagree⟩ := S.finite_window {p, below p} hst
  have hpf : fin.1 p = some τ := by
    rw [hagree p (by simp)]
    exact hp
  have hb := key fin hfin p τ hpf hK
  rw [hagree (below p) (by simp)] at hb
  exact hb

end Persist

end Tile.Section4.Round3.R5SeedRooted

#print axioms Tile.Section4.Round3.R5SeedRooted.launch_below_eq
#print axioms Tile.Section4.Round3.R5SeedRooted.reader_below_eq_gate
#print axioms Tile.Section4.Round3.R5SeedRooted.gate_below_reader_after_gate
#print axioms Tile.Section4.Round3.R5SeedRooted.below_occupied_of_launch
