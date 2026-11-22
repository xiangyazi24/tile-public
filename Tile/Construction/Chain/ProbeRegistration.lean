/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Chain.Registration
import Tile.Construction.Family.FProbeSource
import Tile.Construction.Chain.ProbeTailProbeWorldConnector
import Tile.Construction.Head.NewExclusion
import Tile.Construction.Intake.Parents

/-!
# SourceRegistration: births whose raw parent is the last CHAIN role (CHAIN → PROBE)

The last CHAIN move is the final retained seal head.  Its only output is the PROBE launch wire;
the frame-zero CHAIN route certificate continues from it to the PROBE exit tile
`exitTileT = sourceLu false .head false` (the even HEAD PROBE LU).

**Whole-U* launch receiver** (`star_launch_receiver`).  A U* tile carrying the framed launch
label `launchS = labelSpell (.north (.lo false .head 3))` on the image of `zm` is the framed
exit tile:

* N (new DELAY deposit tiles) never carries it (`N_no_launch`: entry reset and final handoff by
  the DELAY query separation of a PROBE label, fresh interior labels are not old labels);
* in U5 the platform fibre of a closed P5 class label is the installation image of the Z10B
  and structural Q6E source fibres (`Tile.Construction.Probe.TailOwnPlatform.platform_fibre`, all
  other families absent: `Tile.Construction.Family.ProbeTailOwnForeign.foreign_absent`,
  `Tile.Construction.Family.FProbe.probe_absent`), and both source fibres are the decoded PROBE
  receiver of the label, the LU
  (`Tile.Construction.FrameZero.ProbeTailProbeMappedFibre.base_decoded_fibre`, `q6e_decoded_fibre`).

**Receiver contact of the last CHAIN role** (`chain_probe_contact`).  Input and non-exit faces
are blocked as in `Tile.Construction.Chain.Registration.chain_contact`; on the route's exit face the
typed receiver must be the exit node, so the wire is the launch and the face is `zp`, and the child
is the framed exit tile at the exit cell, i.e. the first move of PROBE row 0
(`Tile.Construction.Intake.ForwardBoundaries.probe_zero_head`).  The registration is the
`chainProbe` edge.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Select.InteriorLift Tile.Construction.Tower.PredCell
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Chain.Registration
open Tile.Construction.Chain.ProbeTailRouteChain (Ann walkA walkMovesT exitT exitA chainBlockers)
open Tile.Construction.Prefix.ProbeTailRouteChainReceiver
    (Node nodeTile nodeInF nodeInW recv chainExitStock exitTileT)
open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)
open Tile.Construction.Family.OwnedFrame (turnJ)
open Tile.Construction.Chain.Render (zmD zpD)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-! ## 1. N carries no launch label -/

section NewTiles

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositRepairInternal
open Tile.Construction.Passes.Delay.DepositPrefixForeign

/-- The PROBE launch label. -/
abbrev launchLabel : Tile.Construction.Prefix.ProbeReader.Label := .north (.lo false .head 3)

theorem launch_eq : launchS = Tile.Construction.Prefix.ProbeReader.labelSpell launchLabel := rfl

theorem launch_ne_query (turn : Fin 4) (μ : Mode) (p : Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label turn launchS ≠
        Tile.Construction.Family.F0DelayTagged.render (g, j) :=
  ((probe_label_head launchLabel).frame turn).ne_query (foreign_query_rendered μ p g hg j)

theorem launch_ne_final (turn : Fin 4) (a : Params) (j : Fin 4)
    (d : Direction 3) (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d, l)) :
    Tile.Construction.Frames.Frozen.label turn launchS ≠
        Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j := by
  obtain ⟨ph, bit, first, final, hk⟩ := key_deposit a
  rw [hk] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl, Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    apply launch_ne_query turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl ⟨.deposit ph bit first false, by rfl, rfl⟩))
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl, Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    apply launch_ne_query turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- The framed exit LU is an installed U5 tile. -/
theorem exit_mem_U5 (turn : Fin 4) :
    Tile.Construction.Frames.Frozen.tile turn exitTileT ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨Tile.Construction.Probe.Lu.framed_sourceLu_mem_old_stock turn false .head false,
      Tile.Construction.Probe.Lu.framed_sourceLu_not_delete6 turn false .head false⟩)

theorem new_no_launch (turn : Fin 4) (a : Params) (j : Fin 4)
    (i : Fin (newPoints a).length) (e : Direction 3) :
    newTile a j i e ≠ some (Tile.Construction.Frames.Frozen.label turn launchS) := by
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_, _, hspell⟩ | ⟨n, hfresh⟩ | ⟨d, l, hf, _, hspell⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hspell
    exact launch_ne_query turn a.1 a.2.1 _
      (Or.inl ⟨key a, Tile.Construction.Passes.Delay.DepositRepairFibres.key_live a, rfl⟩) j hspell
  · have hold : Tile.Construction.Frames.Frozen.tile turn exitTileT ∈
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ (exit_mem_U5 turn)
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n)
        j
      (Tile.Construction.Frames.Frozen.tile turn exitTileT) hold Tile.Checker.TreeStock.zm
      (Tile.Construction.Frames.Frozen.label turn launchS)
      (Tile.Construction.Probe.Lu.framed_sourceLu_zm turn false .head false) hfresh.symm
  · exact launch_ne_final turn a j d l hf hspell

theorem N_no_launch (turn : Fin 4) (x : PhysicalTile 3 String) (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (Tile.Construction.Frames.Frozen.label turn launchS) := by
  obtain ⟨a, j, i, rfl⟩ := (mem_N_iff x).mp hx
  exact new_no_launch turn a j i e

end NewTiles

/-! ## 2. The U5 receivers of the launch label -/

/-- A system on the installed stock with the unit-strength R5 glue. -/
def platSystem : System 3 String where
  glue := Tile.Construction.Platform.TileNumbering.glue
  tileSet := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock
  seed := System.SingletonRoot.raw 0 (Tile.Construction.Frames.Frozen.tile 0 exitTileT)
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [System.SingletonRoot.raw_support]; exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p t ht
    by_cases hp : p = 0
    · subst p
      rw [System.SingletonRoot.raw_root] at ht
      exact Option.some.inj ht ▸ exit_mem_U5 0
    · rw [System.SingletonRoot.raw_of_ne _ hp] at ht
      cases ht
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ _ _)

theorem platSystem_on : Tile.Construction.Probe.TailOwnPlatform.OnPlatform platSystem where
  tileSet _ := Iff.rfl
  bond := Tile.Construction.Native.RotatedRef.pos_bond_iff
      Tile.Construction.Platform.TileNumbering.glue (fun _ => Nat.one_pos)

theorem own_turn_zp (j : Fin 4) : Tile.Construction.FrameZero.ProbeTailOwnFibre.turn j zpD =
    zpD := by
  fin_cases j <;> rfl

/-- The decoded PROBE receiver of the launch label: the even HEAD LU on `zm`. -/
theorem launch_recv :
    Tile.Construction.FrameZero.ProbeTailRouteProbeChain.Recv
        (Tile.Construction.Prefix.ProbeReader.rawTile false .head false .lu)
      zpD.opposite launchLabel :=
  ⟨rfl, rfl, rfl⟩

theorem lu_mem_TS :
    Tile.Construction.Prefix.ProbeReader.rawTile false .head false .lu ∈
        Tile.Construction.FrameZero.ProbeTailRouteProbeChain.TS :=
  Tile.Construction.Family.Family.mem_stock.mpr ⟨Tile.Construction.Probe.Lu.luIndex false .head
      false,
    Tile.Construction.Probe.Lu.stationTile_luIndex false .head false⟩

theorem lu_map :
    Tile.Construction.FrameZero.ProbeTailProbeMappedCore.mapTile
        (Tile.Construction.Prefix.ProbeReader.rawTile false .head false .lu) =
      exitTileT :=
  Tile.Construction.Probe.Lu.sourceLu_repair false .head false

/-- **The U5 receivers of the launch label.** -/
theorem U5_launch_receiver (turn : Fin 4) (u : PhysicalTile 3 String)
    (hu : u zpD = some launchS) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hface : x zmD = some (Tile.Construction.Frames.Frozen.label turn launchS)) :
    x = Tile.Construction.Probe.TailOwnPlatform.inst turn exitTileT := by
  have hinst : Tile.Construction.Probe.TailOwnPlatform.inst turn u
      (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn zpD) =
      some (Tile.Construction.Frames.Frozen.label turn launchS) :=
    Tile.Construction.FrameZero.ProbeTailOwnFibre.inst_face turn u zpD launchS
      (Tile.Construction.Chain.ProbeTailProbeWorldConnector.probe_closed launchLabel) hu
  have hmem : x ∈ incomingTiles platSystem (Tile.Construction.Probe.TailOwnPlatform.inst turn u)
      (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn zpD) := by
    rw [Tile.Construction.Probe.TailOwnPlatform.mem_incoming platSystem_on, hinst]
    refine ⟨hx, ?_, rfl⟩
    rw [own_turn_zp]
    exact hface
  have hclass := Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn launchLabel
  rw [Tile.Construction.Probe.TailOwnPlatform.platform_fibre platSystem_on turn u zpD launchS hu
    (Tile.Construction.Chain.ProbeTailProbeWorldConnector.probe_closed launchLabel) hclass
    (fun k hk => Tile.Construction.Family.ProbeTailOwnForeign.foreign_absent k hk _
      (Tile.Construction.FrameZero.ProbeTailOwnClass.p5Cls_append _ _ hclass))
    (fun j' => Tile.Construction.Family.FProbe.probe_absent j' turn launchLabel)] at hmem
  rw [launch_eq, Tile.Construction.FrameZero.ProbeTailProbeMappedFibre.base_decoded_fibre _ _ _
      launch_recv lu_mem_TS,
    Tile.Construction.FrameZero.ProbeTailProbeMappedFibre.q6e_decoded_fibre _ _ _ launch_recv
        lu_mem_TS,
    Finset.union_self, Finset.image_singleton, Finset.mem_singleton, lu_map] at hmem
  exact hmem

/-- **Whole-U* launch receiver.** Every U* tile carrying the framed launch label on the image of
`zm` is the framed PROBE exit LU. -/
theorem star_launch_receiver (turn : Fin 4) (u : PhysicalTile 3 String)
    (hu : u zpD = some launchS) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hface : x zmD = some (Tile.Construction.Frames.Frozen.label turn launchS)) :
    x = Tile.Construction.Frames.Frozen.tile turn exitTileT := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff x).mp hx with
      ⟨hold, _⟩ | hnew
  · rw [U5_launch_receiver turn u hu x hold hface]
    apply Tile.Construction.Chain.Render.fixed_of_zm
    change Tile.Construction.Probe.Lu.sourceLu false .head false zmD ≠ none
    rw [show zmD = Tile.Checker.TreeStock.zm from rfl, Tile.Construction.Probe.Lu.sourceLu_zm]
    simp
  · exact absurd hface (N_no_launch turn x hnew _)

/-! ## 3. The route step of the last walk occurrence -/

theorem zero_step_last (n m i : ℕ) (hi : i + 1 = (walkA n m).length) :
    ∃ (occ : Finset (Position 3)) (out : Direction 3),
      LocalStepOK zeroSystem (canonicalIndex zeroSystem.tileSet) occ
        ⟨((walkA n m)[i]'(by omega)).move, out, (exitA n m).move⟩ ∧
      ∀ p ∈ occ, p ∈ chainBlockers n m ∨ p ∈ ((walkA n m).take i).map Ann.pos := by
  have hroute := Tile.Construction.Chain.ProbeTailRouteChain.chain_routeOK_source_with_exit
      zeroSystem rfl
    zero_strength n m
  have hlen : (walkMovesT n m).length = (walkA n m).length := List.length_map _
  have hL : i + 1 < (walkMovesT n m ++ [exitT n m]).length := by
    rw [List.length_append, hlen]
    simp only [List.length_singleton]
    omega
  obtain ⟨occ, out, hstep, hocc⟩ := Tile.Construction.Return.RetRegistration.routeOK_step_occ _ _ i
      hL hroute
  have h1 : (walkMovesT n m ++ [exitT n m])[i]'(by omega) =
      ((walkA n m)[i]'(by omega)).move := by
    rw [List.getElem_append_left (by omega)]
    unfold walkMovesT
    rw [List.getElem_map]
  have h2 : (walkMovesT n m ++ [exitT n m])[i + 1] = (exitA n m).move := by
    rw [List.getElem_append_right (by omega)]
    simp only [hlen, ← hi, Nat.sub_self, List.getElem_cons_zero]
    rfl
  rw [h1, h2] at hstep
  refine ⟨occ, out, hstep, fun p hp => ?_⟩
  rcases hocc p hp with h | h
  · exact Or.inl h
  · right
    rw [List.take_append_of_le_length (by omega)] at h
    obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp h
    unfold walkMovesT at hmv
    rw [← List.map_take] at hmv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmv
    exact List.mem_map.mpr ⟨a, ha, rfl⟩

theorem zero_contact_last (n m i : ℕ) (hi : i + 1 = (walkA n m).length)
    (r : Tile.Construction.Passes.Lift.ChainStock.Role)
        (hr : ((walkA n m)[i]'(by omega)).node = .role r)
    (d : Direction 3) (w : W) (hprod : Tile.Construction.Passes.Lift.ChainStock.faces r d =
        some (spellW w))
    (q : Node) (hq : recv w = some q) (hqw : nodeInW q = w) (hqf : nodeInF q = d.opposite) :
    (nbr ((walkA n m)[i]'(by omega)).pos d ∈ chainBlockers n m ∨
      nbr ((walkA n m)[i]'(by omega)).pos d ∈ ((walkA n m).take i).map Ann.pos) ∨
    (nbr ((walkA n m)[i]'(by omega)).pos d = (exitA n m).pos ∧ nodeTile q = exitTileT) := by
  obtain ⟨occ, out, hstep, hocc⟩ := zero_step_last n m i hi
  have hinc := Tile.Construction.Prefix.ProbeTailRouteChainReceiver.indexedIncoming_eq_node
      zeroSystem rfl
    zero_strength hprod hq hqw hqf
  obtain ⟨hadj, -, hfwd, hlat⟩ := hstep
  have htile : (((walkA n m)[i]'(by omega)).move).2 =
      Tile.Construction.Passes.Lift.ChainStock.faces r := by
    change nodeTile ((walkA n m)[i]'(by omega)).node = _
    rw [hr]
    rfl
  rw [htile] at hfwd hlat
  by_cases hd : d = out
  · subst hd
    right
    refine ⟨hadj, ?_⟩
    rw [hinc] at hfwd
    exact Finset.singleton_inj.mp hfwd
  · left
    rcases hlat d hd with h | h
    · exact hocc _ h
    · rw [hinc] at h
      exact absurd h (Finset.singleton_ne_empty _)

/-! ## 4. Receiver contact of the last CHAIN role -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem probe_zero_pos (context : ReceiverContext code) :
    0 < (context.probeMoves hcode hseed (0 : Fin (context.height + 1))).length := by
  have h := Tile.Construction.Intake.ForwardBoundaries.probe_zero_head hcode hseed context
  cases hl : context.probeMoves hcode hseed (0 : Fin (context.height + 1)) with
  | nil =>
    rw [hl] at h
    cases h
  | cons a l => simp

theorem probe_zero_get (context : ReceiverContext code)
    (h0 : 0 < (context.probeMoves hcode hseed (0 : Fin (context.height + 1))).length) :
    (context.probeMoves hcode hseed (0 : Fin (context.height + 1)))[0] =
      Tile.Construction.Intake.ForwardBoundaries.p5Image context (exitT context.C context.M) := by
  have h := Tile.Construction.Intake.ForwardBoundaries.probe_zero_head hcode hseed context
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at h
  exact Option.some.inj h

/-- **Receiver contact of the last CHAIN role.** -/
theorem chain_probe_contact (context : ReceiverContext code) (i : Fin context.chainMoves.length)
    (hlast : i.val + 1 = context.chainMoves.length) :
    ReceiverContact (hcode := hcode) (hseed := hseed) context (.chain i) := by
  intro e x hx hpos
  have hwi : i.val + 1 = (walkA context.C context.M).length := by
    rw [← chain_length]; exact hlast
  obtain ⟨r, hr⟩ := walk_role context.C context.M i.val (by omega)
  have hparent : (ReceiverRole.chain i : ReceiverRole hcode hseed context).move =
      (context.place ((walkA context.C context.M)[i.val]'(by omega)).pos,
        Tile.Construction.Frames.Frozen.tile context.turn
            (Tile.Construction.Passes.Lift.ChainStock.faces r)) := by
    change context.chainMoves.get i = _
    rw [List.get_eq_getElem, chain_get context i.val i.isLt, hr, render_role]
  rw [hparent] at hpos ⊢
  dsimp only at hpos ⊢
  obtain ⟨d, rfl⟩ : ∃ d : Direction 3, e = turnJ context.turn d :=
    ⟨(turnJ context.turn).symm e, by simp⟩
  rw [place_nbr]
  obtain ⟨label, parentFace, childFace⟩ :=
    Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  rw [Tile.Construction.Family.OwnedFrame.tile_face] at parentFace
  obtain ⟨l0, hl0, hlab⟩ := Option.map_eq_some_iff.mp parentFace
  have hl0' := hl0
  rw [Tile.Construction.Prefix.ProbeTailRouteChainTyped.faces_eq] at hl0'
  change ((Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW r) d).map spellW = some l0 at hl0'
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hl0'
  rcases Tile.Construction.Prefix.ProbeTailRouteChainTyped.ioT_cases _ _ _ _ _ hw with
      ⟨hin, -⟩ | hout
  · -- the input face
    left
    have hentry := walk_entry context.C context.M i.val (by omega)
    rw [hr] at hentry
    change nbr _ (Tile.Construction.Prefix.ProbeTailRouteChainTyped.inF r) ∈ _ ∨
      nbr _ (Tile.Construction.Prefix.ProbeTailRouteChainTyped.inF r) ∈ _ at hentry
    rw [← hin] at hentry
    exact frame_blocked_mem_Blk context i _ hentry
  · obtain ⟨q, hq, hqw, hqf⟩ := Tile.Construction.Prefix.ProbeTailRouteChainReceiver.output_target
      hout
    rcases zero_contact_last context.C context.M i.val hwi r hr d w hl0 q hq hqw hqf with
      hblk | ⟨hposEq, htileEq⟩
    · left
      exact frame_blocked_mem_Blk context i _ hblk
    · right
      -- the receiver of the exit face is the exit node: the wire is the launch, the face `zp`
      have hqe : (Node.exit : Node) = q :=
        Tile.Construction.Prefix.ProbeTailRouteChainReceiver.node_eq_of_receiver_face hq (by
          change nodeTile Node.exit (nodeInF q) = _
          rw [show nodeTile Node.exit = nodeTile q from htileEq.symm,
            Tile.Construction.Prefix.ProbeTailRouteChainReceiver.node_input, hqw])
      subst hqe
      have hwl : w = .launch := hqw.symm
      subst hwl
      have hdz : d = zpD := by
        have h := congrArg Direction.opposite hqf
        rw [Direction.opposite_opposite] at h
        exact h.symm
      subst hdz
      have hchild : x zmD = some (Tile.Construction.Frames.Frozen.label context.turn launchS) := by
        have h := childFace
        rw [Tile.Construction.Chain.Render.turnJ_zp, ← hlab] at h
        exact h
      have hxt := star_launch_receiver context.turn _ hl0 x hx hchild
      have h0 := probe_zero_pos (hcode := hcode) (hseed := hseed) context
      refine ⟨.probe 0 ⟨0, h0⟩, ReceiverEdge.chainProbe i 0 ⟨0, h0⟩ hlast rfl rfl, ?_⟩
      change (context.probeMoves hcode hseed 0).get ⟨0, h0⟩ = _
      rw [List.get_eq_getElem, probe_zero_get context h0, hxt, hposEq]
      unfold Tile.Construction.Intake.ForwardBoundaries.p5Image
      congr 1
      exact Tile.Construction.Intake.ForwardBoundaries.exit_fixed context.side context.C context.M

/-! ## 5. The registration -/

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Last CHAIN parent.** A birth whose registered raw parent is the last CHAIN role of a
receiver context is admitted (as the first move of PROBE row 0). -/
theorem raw_chain_probe_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (context : ReceiverContext code) (i : Fin context.chainMoves.length)
    (hlast : i.val + 1 = context.chainMoves.length)
    (hs : (prevOf T c hc p hp).source = .receiver context (.chain i)) :
    Admitted raw c (prevOf T c hc) :=
  receiver_interior T c hc p hp hpar context (.chain i) hs (chain_probe_contact context i hlast)

/-- **Every CHAIN parent.** A birth whose registered raw parent is any CHAIN role is admitted. -/
theorem raw_chain_any_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (context : ReceiverContext code) (i : Fin context.chainMoves.length)
    (hs : (prevOf T c hc p hp).source = .receiver context (.chain i)) :
    Admitted raw c (prevOf T c hc) := by
  by_cases hnext : i.val + 1 < context.chainMoves.length
  · exact raw_chain_admitted raw T c hc p hp hpar context i hnext hs
  · exact raw_chain_probe_admitted raw T c hc p hp hpar context i (by omega) hs

end

end Tile.Construction.Chain.ProbeRegistration

#print axioms Tile.Construction.Chain.ProbeRegistration.N_no_launch
#print axioms Tile.Construction.Chain.ProbeRegistration.U5_launch_receiver
#print axioms Tile.Construction.Chain.ProbeRegistration.star_launch_receiver
#print axioms Tile.Construction.Chain.ProbeRegistration.zero_contact_last
#print axioms Tile.Construction.Chain.ProbeRegistration.chain_probe_contact
#print axioms Tile.Construction.Chain.ProbeRegistration.raw_chain_probe_admitted
#print axioms Tile.Construction.Chain.ProbeRegistration.raw_chain_any_admitted
