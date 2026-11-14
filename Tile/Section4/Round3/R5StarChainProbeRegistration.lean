/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarChainRegistration
import Tile.Section4.Round3.R5StarFProbeSource
import Tile.Section4.Round3.P5TProbeWorldConnector
import Tile.Section4.Round3.R5StarHeadNewExclusion
import Tile.Section4.Round3.R5StarIntakeParents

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
  and structural Q6E source fibres (`P5TOwnPlatform.platform_fibre`, all other families
  absent: `P5TOwnForeign.foreign_absent`, `R5StarFProbe.probe_absent`), and both source
  fibres are the decoded PROBE receiver of the label, the LU
  (`P5TProbeMappedFibre.base_decoded_fibre`, `q6e_decoded_fibre`).

**Receiver contact of the last CHAIN role** (`chain_probe_contact`).  Input and non-exit faces
are blocked as in `R5StarChainRegistration.chain_contact`; on the route's exit face the typed
receiver must be the exit node, so the wire is the launch and the face is `zp`, and the child is
the framed exit tile at the exit cell, i.e. the first move of PROBE row 0
(`R5StarIntakeForwardBoundaries.probe_zero_head`).  The registration is the `chainProbe` edge.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarChainProbeRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep R5StarSeamLifts
open R5StarInteriorLift R5StarPredCell R5StarAdm0 R5StarAdm0.SourceMaterial
open R5StarChainRegistration
open P5TRouteChain (Ann walkA walkMovesT exitT exitA chainBlockers)
open P5TRouteChainReceiver (Node nodeTile nodeInF nodeInW recv chainExitStock exitTileT)
open P5TRouteChainWire (W spellW launchS)
open OwnedFrame (turnJ)
open R5StarChainRender (zmD zpD)

noncomputable section

attribute [local irreducible] Inventory.stock Family.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
  DelayDepositRepairLabels.oldStock DelayDepositRepairLabels.oldStrings
  DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M

/-! ## 1. N carries no launch label -/

section NewTiles

open R5StarOutgoingSource.PaperStatic
open DelayStructuralControl DelayDepositRepairStock
open DelayDepositRepairInternal DelayDepositQ6Foreign

/-- The PROBE launch label. -/
abbrev launchLabel : Q6StructuralProbeReader.Label := .north (.lo false .head 3)

theorem launch_eq : launchS = Q6StructuralProbeReader.labelSpell launchLabel := rfl

theorem launch_ne_query (turn : Fin 4) (μ : Mode) (p : Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    FrozenFrames.label turn launchS ≠ FamilyF0DelayTagged.render (g, j) :=
  ((probe_label_head launchLabel).frame turn).ne_query (foreign_query_rendered μ p g hg j)

theorem launch_ne_final (turn : Fin 4) (a : Params) (j : Fin 4)
    (d : Direction 3) (l : DelayStructuralCore.Label)
    (hf : DelayStructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) = some (d, l)) :
    FrozenFrames.label turn launchS ≠ DelayDepositRepairLabels.boundaryRendered l j := by
  obtain ⟨ph, bit, first, final, hk⟩ := key_deposit a
  rw [hk] at hf
  cases final with
  | false =>
    simp only [DelayStructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl, DelayDepositBoundaryEncoding.boundary_tail]
    apply launch_ne_query turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl ⟨.deposit ph bit first false, by rfl, rfl⟩))
  | true =>
    simp only [DelayStructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl, DelayDepositRepairLabels.boundary_gate]
    apply launch_ne_query turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- The framed exit LU is an installed U5 tile. -/
theorem exit_mem_U5 (turn : Fin 4) :
    FrozenFrames.tile turn exitTileT ∈ P5SeamRepair.r5InventorySeam.stock :=
  (P5SeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨ProbeLu.framed_sourceLu_mem_old_stock turn false .head false,
      ProbeLu.framed_sourceLu_not_delete6 turn false .head false⟩)

theorem new_no_launch (turn : Fin 4) (a : Params) (j : Fin 4)
    (i : Fin (newPoints a).length) (e : Direction 3) :
    newTile a j i e ≠ some (FrozenFrames.label turn launchS) := by
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_, _, hspell⟩ | ⟨n, hfresh⟩ | ⟨d, l, hf, _, hspell⟩
  · rw [DelayDepositBoundaryEncoding.boundary_reset] at hspell
    exact launch_ne_query turn a.1 a.2.1 _
      (Or.inl ⟨key a, DelayDepositRepairFibres.key_live a, rfl⟩) j hspell
  · have hold : FrozenFrames.tile turn exitTileT ∈ DelayDepositRepairLabels.oldStock := by
      rw [DelayDepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ (exit_mem_U5 turn)
    exact DelayDepositRepairLabels.freshRendered_ne_old_face (fields a n) j
      (FrozenFrames.tile turn exitTileT) hold Tile.Checker.TreeStock.zm
      (FrozenFrames.label turn launchS)
      (ProbeLu.framed_sourceLu_zm turn false .head false) hfresh.symm
  · exact launch_ne_final turn a j d l hf hspell

theorem N_no_launch (turn : Fin 4) (x : PhysicalTile 3 String) (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (FrozenFrames.label turn launchS) := by
  obtain ⟨a, j, i, rfl⟩ := (mem_N_iff x).mp hx
  exact new_no_launch turn a j i e

end NewTiles

/-! ## 2. The U5 receivers of the launch label -/

/-- A system on the installed stock with the unit-strength R5 glue. -/
def platSystem : System 3 String where
  glue := R5Platform.glue
  tileSet := P5SeamRepair.r5InventorySeam.stock
  seed := System.SingletonRoot.raw 0 (FrozenFrames.tile 0 exitTileT)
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

theorem platSystem_on : P5TOwnPlatform.OnPlatform platSystem where
  tileSet _ := Iff.rfl
  bond := R5RotatedRef.pos_bond_iff R5Platform.glue (fun _ => Nat.one_pos)

theorem own_turn_zp (j : Fin 4) : P5TOwnFibre.turn j zpD = zpD := by
  fin_cases j <;> rfl

/-- The decoded PROBE receiver of the launch label: the even HEAD LU on `zm`. -/
theorem launch_recv :
    P5TRouteProbeChain.Recv (Q6StructuralProbeReader.rawTile false .head false .lu)
      zpD.opposite launchLabel :=
  ⟨rfl, rfl, rfl⟩

theorem lu_mem_TS :
    Q6StructuralProbeReader.rawTile false .head false .lu ∈ P5TRouteProbeChain.TS :=
  Family.mem_stock.mpr ⟨ProbeLu.luIndex false .head false,
    ProbeLu.stationTile_luIndex false .head false⟩

theorem lu_map :
    P5TProbeMappedCore.mapTile (Q6StructuralProbeReader.rawTile false .head false .lu) =
      exitTileT :=
  ProbeLu.sourceLu_repair false .head false

/-- **The U5 receivers of the launch label.** -/
theorem U5_launch_receiver (turn : Fin 4) (u : PhysicalTile 3 String)
    (hu : u zpD = some launchS) (x : PhysicalTile 3 String)
    (hx : x ∈ P5SeamRepair.r5InventorySeam.stock)
    (hface : x zmD = some (FrozenFrames.label turn launchS)) :
    x = P5TOwnPlatform.inst turn exitTileT := by
  have hinst : P5TOwnPlatform.inst turn u (P5TOwnFibre.turn turn zpD) =
      some (FrozenFrames.label turn launchS) :=
    P5TOwnFibre.inst_face turn u zpD launchS
      (P5TProbeWorldConnector.probe_closed launchLabel) hu
  have hmem : x ∈ incomingTiles platSystem (P5TOwnPlatform.inst turn u)
      (P5TOwnFibre.turn turn zpD) := by
    rw [P5TOwnPlatform.mem_incoming platSystem_on, hinst]
    refine ⟨hx, ?_, rfl⟩
    rw [own_turn_zp]
    exact hface
  have hclass := P5TOwnClass.probe_headIn launchLabel
  rw [P5TOwnPlatform.platform_fibre platSystem_on turn u zpD launchS hu
    (P5TProbeWorldConnector.probe_closed launchLabel) hclass
    (fun k hk => P5TOwnForeign.foreign_absent k hk _
      (P5TOwnClass.p5Cls_append _ _ hclass))
    (fun j' => R5StarFProbe.probe_absent j' turn launchLabel)] at hmem
  rw [launch_eq, P5TProbeMappedFibre.base_decoded_fibre _ _ _ launch_recv lu_mem_TS,
    P5TProbeMappedFibre.q6e_decoded_fibre _ _ _ launch_recv lu_mem_TS,
    Finset.union_self, Finset.image_singleton, Finset.mem_singleton, lu_map] at hmem
  exact hmem

/-- **Whole-U* launch receiver.** Every U* tile carrying the framed launch label on the image of
`zm` is the framed PROBE exit LU. -/
theorem star_launch_receiver (turn : Fin 4) (u : PhysicalTile 3 String)
    (hu : u zpD = some launchS) (x : PhysicalTile 3 String)
    (hx : x ∈ DelayDepositRepairStock.starInventory.stock)
    (hface : x zmD = some (FrozenFrames.label turn launchS)) :
    x = FrozenFrames.tile turn exitTileT := by
  rcases (DelayDepositRepairStock.mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
  · rw [U5_launch_receiver turn u hu x hold hface]
    apply R5StarChainRender.fixed_of_zm
    change ProbeLu.sourceLu false .head false zmD ≠ none
    rw [show zmD = Tile.Checker.TreeStock.zm from rfl, ProbeLu.sourceLu_zm]
    simp
  · exact absurd hface (N_no_launch turn x hnew _)

/-! ## 3. The route step of the last walk occurrence -/

theorem zero_step_last (n m i : ℕ) (hi : i + 1 = (walkA n m).length) :
    ∃ (occ : Finset (Position 3)) (out : Direction 3),
      LocalStepOK zeroSystem (canonicalIndex zeroSystem.tileSet) occ
        ⟨((walkA n m)[i]'(by omega)).move, out, (exitA n m).move⟩ ∧
      ∀ p ∈ occ, p ∈ chainBlockers n m ∨ p ∈ ((walkA n m).take i).map Ann.pos := by
  have hroute := P5TRouteChain.chain_routeOK_source_with_exit zeroSystem rfl
    zero_strength n m
  have hlen : (walkMovesT n m).length = (walkA n m).length := List.length_map _
  have hL : i + 1 < (walkMovesT n m ++ [exitT n m]).length := by
    rw [List.length_append, hlen]
    simp only [List.length_singleton]
    omega
  obtain ⟨occ, out, hstep, hocc⟩ := R5StarRetRegistration.routeOK_step_occ _ _ i hL hroute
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
    (r : G1P5ChainStock.Role) (hr : ((walkA n m)[i]'(by omega)).node = .role r)
    (d : Direction 3) (w : W) (hprod : G1P5ChainStock.faces r d = some (spellW w))
    (q : Node) (hq : recv w = some q) (hqw : nodeInW q = w) (hqf : nodeInF q = d.opposite) :
    (nbr ((walkA n m)[i]'(by omega)).pos d ∈ chainBlockers n m ∨
      nbr ((walkA n m)[i]'(by omega)).pos d ∈ ((walkA n m).take i).map Ann.pos) ∨
    (nbr ((walkA n m)[i]'(by omega)).pos d = (exitA n m).pos ∧ nodeTile q = exitTileT) := by
  obtain ⟨occ, out, hstep, hocc⟩ := zero_step_last n m i hi
  have hinc := P5TRouteChainReceiver.indexedIncoming_eq_node zeroSystem rfl
    zero_strength hprod hq hqw hqf
  obtain ⟨hadj, -, hfwd, hlat⟩ := hstep
  have htile : (((walkA n m)[i]'(by omega)).move).2 = G1P5ChainStock.faces r := by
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
  have h := R5StarIntakeForwardBoundaries.probe_zero_head hcode hseed context
  cases hl : context.probeMoves hcode hseed (0 : Fin (context.height + 1)) with
  | nil =>
    rw [hl] at h
    cases h
  | cons a l => simp

theorem probe_zero_get (context : ReceiverContext code)
    (h0 : 0 < (context.probeMoves hcode hseed (0 : Fin (context.height + 1))).length) :
    (context.probeMoves hcode hseed (0 : Fin (context.height + 1)))[0] =
      R5StarIntakeForwardBoundaries.p5Image context (exitT context.C context.M) := by
  have h := R5StarIntakeForwardBoundaries.probe_zero_head hcode hseed context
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
        FrozenFrames.tile context.turn (G1P5ChainStock.faces r)) := by
    change context.chainMoves.get i = _
    rw [List.get_eq_getElem, chain_get context i.val i.isLt, hr, render_role]
  rw [hparent] at hpos ⊢
  dsimp only at hpos ⊢
  obtain ⟨d, rfl⟩ : ∃ d : Direction 3, e = turnJ context.turn d :=
    ⟨(turnJ context.turn).symm e, by simp⟩
  rw [place_nbr]
  obtain ⟨label, parentFace, childFace⟩ :=
    R5StarOrientationProjection.positive_faces _ _ _ hpos
  rw [OwnedFrame.tile_face] at parentFace
  obtain ⟨l0, hl0, hlab⟩ := Option.map_eq_some_iff.mp parentFace
  have hl0' := hl0
  rw [P5TRouteChainTyped.faces_eq] at hl0'
  change ((P5TRouteChainTyped.TW r) d).map spellW = some l0 at hl0'
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hl0'
  rcases P5TRouteChainTyped.ioT_cases _ _ _ _ _ hw with ⟨hin, -⟩ | hout
  · -- the input face
    left
    have hentry := walk_entry context.C context.M i.val (by omega)
    rw [hr] at hentry
    change nbr _ (P5TRouteChainTyped.inF r) ∈ _ ∨
      nbr _ (P5TRouteChainTyped.inF r) ∈ _ at hentry
    rw [← hin] at hentry
    exact frame_blocked_mem_Blk context i _ hentry
  · obtain ⟨q, hq, hqw, hqf⟩ := P5TRouteChainReceiver.output_target hout
    rcases zero_contact_last context.C context.M i.val hwi r hr d w hl0 q hq hqw hqf with
      hblk | ⟨hposEq, htileEq⟩
    · left
      exact frame_blocked_mem_Blk context i _ hblk
    · right
      -- the receiver of the exit face is the exit node: the wire is the launch, the face `zp`
      have hqe : (Node.exit : Node) = q :=
        P5TRouteChainReceiver.node_eq_of_receiver_face hq (by
          change nodeTile Node.exit (nodeInF q) = _
          rw [show nodeTile Node.exit = nodeTile q from htileEq.symm,
            P5TRouteChainReceiver.node_input, hqw])
      subst hqe
      have hwl : w = .launch := hqw.symm
      subst hwl
      have hdz : d = zpD := by
        have h := congrArg Direction.opposite hqf
        rw [Direction.opposite_opposite] at h
        exact h.symm
      subst hdz
      have hchild : x zmD = some (FrozenFrames.label context.turn launchS) := by
        have h := childFace
        rw [R5StarChainRender.turnJ_zp, ← hlab] at h
        exact h
      have hxt := star_launch_receiver context.turn _ hl0 x hx hchild
      have h0 := probe_zero_pos (hcode := hcode) (hseed := hseed) context
      refine ⟨.probe 0 ⟨0, h0⟩, ReceiverEdge.chainProbe i 0 ⟨0, h0⟩ hlast rfl rfl, ?_⟩
      change (context.probeMoves hcode hseed 0).get ⟨0, h0⟩ = _
      rw [List.get_eq_getElem, probe_zero_get context h0, hxt, hposEq]
      unfold R5StarIntakeForwardBoundaries.p5Image
      congr 1
      exact R5StarIntakeForwardBoundaries.exit_fixed context.side context.C context.M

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

end Tile.Section4.Round3.R5StarChainProbeRegistration

#print axioms Tile.Section4.Round3.R5StarChainProbeRegistration.N_no_launch
#print axioms Tile.Section4.Round3.R5StarChainProbeRegistration.U5_launch_receiver
#print axioms Tile.Section4.Round3.R5StarChainProbeRegistration.star_launch_receiver
#print axioms Tile.Section4.Round3.R5StarChainProbeRegistration.zero_contact_last
#print axioms Tile.Section4.Round3.R5StarChainProbeRegistration.chain_probe_contact
#print axioms Tile.Section4.Round3.R5StarChainProbeRegistration.raw_chain_probe_admitted
#print axioms Tile.Section4.Round3.R5StarChainProbeRegistration.raw_chain_any_admitted
