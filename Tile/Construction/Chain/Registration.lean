/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Chain.ReceiverRefinement
import Tile.Construction.Chain.ForkGeometry
import Tile.Construction.Return.RetRegistration
import Tile.Construction.Select.InteriorLift

/-!
# SourceRegistration: births whose raw parent is a non-terminal CHAIN role

The receiver CHAIN list is the lane image of the intrinsic annotated CHAIN walk
`Tile.Construction.Chain.ProbeTailRouteChain.walkA C M` (`chain_moves_walk`): every move is
`(context.place a.pos, renderS side (nodeTile a.node))` for an annotated occurrence `a` whose
node is a CHAIN role `r` (`routeA_role`), and the seam repair fixes the framed role tile
(`Tile.Construction.Chain.Render.role_fixed`), so the installed tile is
`Tile.Construction.Frames.Frozen.tile turn (faces r)`.

The frame-zero walk with its PROBE exit is route-certified in a unit-strength system over the
CHAIN stock relative to the real CHAIN blockers
(`Tile.Construction.Chain.ProbeTailRouteChain.chain_routeOK_source_with_exit`).  Its step at index
`i` gives the exit face, whose only stock receiver is the next walk tile, and puts every other face
either at a CHAIN blocker or an earlier walk cell, or at a face without any stock receiver
(`zero_step`).  The input face of every walk occurrence looks at a CHAIN blocker or an earlier
walk cell (`walk_entry`, the same induction as
`Tile.Construction.Chain.ProbeTailRouteChain.lift_route`).

**Receiver contact** (`chain_contact`).  A positive whole-U* contact of the installed role on
the image of face `d` is

* on the input face: the neighbour is a CHAIN need or a source-earlier CHAIN move;
* on an output face `(d, w)`: the typed receiver `q` of `w` is the only stock receiver of that
  face (`Tile.Construction.Prefix.ProbeTailRouteChainReceiver.indexedIncoming_eq_node`); the route
  step makes the face blocked, or the exit face whose receiver is the next walk tile.  In the latter
  case the whole-U* receiver is the framed `q`
  (`Tile.Construction.Chain.ReceiverRefinement.private_output_receiver`; the reset entry is never an
  output and the PROBE launch would make the next walk tile the exit tile, impossible for a CHAIN
  role).

Hence every positive contact of a non-terminal CHAIN role is a CHAIN need, a source-earlier
CHAIN move, or the next CHAIN move with its full tile.  The fork geometry (losing fork branches
at guides, DRP, marks, BW or earlier readers/stops) is part of the checked route certificate
and is not re-enumerated here.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Gadgets.Competition Tile.Gadgets.CertifiedRouteFromRouteOK
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Select.InteriorLift Tile.Construction.Tower.PredCell
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Chain.ProbeTailRouteChain (Ann walkA walkMovesT exitT exitA WalkRel NodeRel
    EntryBlocked
  chainBlockers lift_local routeA pmA)
open Tile.Construction.Prefix.ProbeTailRouteChainReceiver
    (Node nodeTile nodeInF nodeInW recv chainExitStock exitTileT)
open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW)
open Tile.Construction.Family.OwnedFrame (turnJ)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-! ## 1. The frame-zero source system and the route step -/

/-- Unit-strength source system over the CHAIN stock with its PROBE exit tile; it is used only
to read the static receiver facts out of the CHAIN route certificate. -/
def zeroSystem : System 3 String where
  glue := ⟨fun _ => 1⟩
  tileSet := chainExitStock
  seed := System.SingletonRoot.raw 0 exitTileT
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [System.SingletonRoot.raw_support]; exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p t ht
    by_cases hp : p = 0
    · subst p
      rw [System.SingletonRoot.raw_root] at ht
      exact Option.some.inj ht ▸ Finset.mem_insert_self _ _
    · rw [System.SingletonRoot.raw_of_ne exitTileT hp] at ht
      cases ht
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ _ _)

theorem zero_strength (l : String) : 0 < zeroSystem.glue.strength l := Nat.one_pos

/-- Every annotated CHAIN occurrence is a CHAIN role. -/
theorem routeA_role :
    ∀ (xs : List (Tile.Construction.Prefix.Q6serGen.CKind × ℤ)) (a : Ann), a ∈ routeA xs →
      ∃ r : Tile.Construction.Passes.Lift.ChainStock.Role, a.node = .role r
  | [], a, h => by simp [routeA] at h
  | y :: ys, a, h => by
    rw [routeA, List.mem_append] at h
    rcases h with h | h
    · unfold pmA at h
      obtain ⟨_, r, rfl⟩ := Tile.Construction.Chain.Render.mem_zipWith_ex _ _ _ _ h
      exact ⟨r, rfl⟩
    · exact routeA_role ys a h

theorem walk_role (n m : ℕ) (k : ℕ) (hk : k < (walkA n m).length) :
    ∃ r : Tile.Construction.Passes.Lift.ChainStock.Role, ((walkA n m)[k]).node = .role r :=
  routeA_role _ _ (List.getElem_mem hk)

/-- **Every walk occurrence receives from a blocked cell.** The input face of the `k`-th
annotated occurrence looks at a CHAIN blocker or at an earlier walk cell. -/
theorem entry_prefix (S : System 3 String) (hstock : S.tileSet = chainExitStock)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (exitN : PhysicalMove 3 Tile.Construction.Prefix.Q6serGen.Label) (exitA' : Ann)
        (hexit : NodeRel exitN exitA') :
    ∀ (nums : List (PhysicalMove 3 Tile.Construction.Prefix.Q6serGen.Label)) (anns : List Ann)
      (occ : Finset (Position 3)),
      List.Forall₂ WalkRel nums anns →
      RouteOK Tile.Construction.Native.ProbeTailLawU.refP5 Tile.Construction.Chain.Chain.idx occ
          (nums ++ [exitN]) →
      EntryBlocked occ anns →
      ∀ (k : ℕ) (hk : k < anns.length),
        nbr (anns[k]).pos (nodeInF (anns[k]).node) ∈ occ ∨
          nbr (anns[k]).pos (nodeInF (anns[k]).node) ∈ (anns.take k).map Ann.pos
  | [], [], _, _, _, _, k, hk => absurd hk (by simp)
  | [], _ :: _, _, h, _, _, _, _ => by cases h
  | _ :: _, [], _, h, _, _, _, _ => by cases h
  | _ :: _, _ :: _, _, _, _, hentry, 0, _ => Or.inl hentry
  | curN :: restN, curA :: restA, occ, hrel, hroute, hentry, k + 1, hk => by
      cases restN with
      | nil =>
          cases restA with
          | nil => exact absurd hk (by simp)
          | cons a as =>
              obtain ⟨-, htail⟩ := List.forall₂_cons.mp hrel
              cases htail
      | cons nextN tailN =>
          cases restA with
          | nil =>
              obtain ⟨-, htail⟩ := List.forall₂_cons.mp hrel
              cases htail
          | cons nextA tailA =>
              obtain ⟨hcur, htail⟩ := List.forall₂_cons.mp hrel
              obtain ⟨hnext, -⟩ := List.forall₂_cons.mp htail
              obtain ⟨⟨out, hlocalN⟩, hrouteTail⟩ := hroute
              have hinput : nbr curA.pos (nodeInF curA.node) ∈ occ := hentry
              obtain ⟨hlocalS, hnextFace⟩ :=
                lift_local S hstock hstrength hcur hnext.nodeRel hinput hlocalN
              have hpos : curA.pos = curN.1 := hcur.nodeRel.1
              rw [← hpos] at hrouteTail
              have hentry' : EntryBlocked (insert curA.pos occ) (nextA :: tailA) := by
                change nbr nextA.pos (nodeInF nextA.node) ∈ insert curA.pos occ
                have hforwardS : nbr curA.pos out = nextA.pos := hlocalS.1
                rw [hnextFace, ← hforwardS, nbr_nbr_opposite]
                exact Finset.mem_insert_self _ _
              have ih := entry_prefix S hstock hstrength exitN exitA' hexit
                (nextN :: tailN) (nextA :: tailA) (insert curA.pos occ) htail hrouteTail
                hentry' k (by simpa using hk)
              have hget : (curA :: nextA :: tailA)[k + 1] = (nextA :: tailA)[k]'(by
                  simpa using hk) := rfl
              rw [hget, List.take_succ_cons, List.map_cons]
              rcases ih with h | h
              · rcases Finset.mem_insert.mp h with h | h
                · exact Or.inr (h ▸ List.mem_cons_self)
                · exact Or.inl h
              · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The input face of every actual walk occurrence is blocked. -/
theorem walk_entry (n m : ℕ) (k : ℕ) (hk : k < (walkA n m).length) :
    nbr ((walkA n m)[k]).pos (nodeInF ((walkA n m)[k]).node) ∈ chainBlockers n m ∨
      nbr ((walkA n m)[k]).pos (nodeInF ((walkA n m)[k]).node) ∈
        ((walkA n m).take k).map Ann.pos := by
  have hnum := Tile.Construction.Chain.Chain.chain_routeOK
      Tile.Construction.Native.ProbeTailLawU.refP5 Tile.Construction.Native.ProbeTailLawU.refP5_glue
      n m
  rw [Tile.Construction.Chain.Chain.route_full] at hnum
  exact entry_prefix zeroSystem rfl zero_strength (Tile.Construction.Chain.Chain.exitMove n m)
      (exitA n m)
    (Tile.Construction.Chain.ProbeTailRouteChain.exit_rel n m)
        (Tile.Construction.Chain.Chain.walkMoves n m) (walkA n m)
    (chainBlockers n m) (Tile.Construction.Chain.ProbeTailRouteChain.walk_alignment n m) hnum
    (Tile.Construction.Chain.ProbeTailRouteChain.walk_entry_blocked n m) k hk

/-- **The route step of a non-terminal walk occurrence.** -/
theorem zero_step (n m i : ℕ) (hi : i + 1 < (walkA n m).length) :
    ∃ (occ : Finset (Position 3)) (out : Direction 3),
      LocalStepOK zeroSystem (canonicalIndex zeroSystem.tileSet) occ
        ⟨((walkA n m)[i]'(by omega)).move, out, ((walkA n m)[i + 1]'hi).move⟩ ∧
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
  have h2 : (walkMovesT n m ++ [exitT n m])[i + 1] = ((walkA n m)[i + 1]'hi).move := by
    rw [List.getElem_append_left (by omega)]
    unfold walkMovesT
    rw [List.getElem_map]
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

/-- **Frame-zero contact of a non-terminal walk role on an output face.** The output face is
blocked, or it is the step's exit face: the next walk cell, whose tile is the typed receiver. -/
theorem zero_contact (n m i : ℕ) (hi : i + 1 < (walkA n m).length)
    (r : Tile.Construction.Passes.Lift.ChainStock.Role)
        (hr : ((walkA n m)[i]'(by omega)).node = .role r)
    (d : Direction 3) (w : W) (hprod : Tile.Construction.Passes.Lift.ChainStock.faces r d =
        some (spellW w))
    (q : Node) (hq : recv w = some q) (hqw : nodeInW q = w) (hqf : nodeInF q = d.opposite) :
    (nbr ((walkA n m)[i]'(by omega)).pos d ∈ chainBlockers n m ∨
      nbr ((walkA n m)[i]'(by omega)).pos d ∈ ((walkA n m).take i).map Ann.pos) ∨
    (nbr ((walkA n m)[i]'(by omega)).pos d = ((walkA n m)[i + 1]'hi).pos ∧
      nodeTile q = nodeTile ((walkA n m)[i + 1]'hi).node) := by
  obtain ⟨occ, out, hstep, hocc⟩ := zero_step n m i hi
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

/-! ## 2. The installed CHAIN list as the lane image of the walk -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem chain_moves_walk (context : ReceiverContext code) :
    context.chainMoves = (walkA context.C context.M).map
      (fun a => (context.place a.pos, Tile.Construction.Prefix.ProbeTailDrivers.renderS context.side
                  (nodeTile a.node))) := by
  rw [Tile.Construction.Chain.Render.chainMoves_eq]
  unfold walkMovesT
  rw [List.map_map]
  rfl

theorem chain_length (context : ReceiverContext code) :
    context.chainMoves.length = (walkA context.C context.M).length := by
  rw [chain_moves_walk, List.length_map]

theorem chain_get (context : ReceiverContext code) (k : ℕ)
    (hk : k < context.chainMoves.length) :
    context.chainMoves[k] =
      (context.place ((walkA context.C context.M)[k]'(by rw [← chain_length]; exact hk)).pos,
        Tile.Construction.Prefix.ProbeTailDrivers.renderS context.side
          (nodeTile ((walkA context.C context.M)[k]'(by rw [← chain_length]; exact hk)).node)) := by
  have hw : k < (walkA context.C context.M).length := by rw [← chain_length]; exact hk
  have h := congrArg (fun l => l[k]?) (chain_moves_walk context)
  rw [List.getElem?_map, List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hk] at h
  exact Option.some.inj h

/-- The installed tile of a CHAIN role is its framed role tile. -/
theorem render_role (context : ReceiverContext code)
    (r : Tile.Construction.Passes.Lift.ChainStock.Role) :
    Tile.Construction.Prefix.ProbeTailDrivers.renderS context.side (nodeTile (.role r)) =
      Tile.Construction.Frames.Frozen.tile context.turn
          (Tile.Construction.Passes.Lift.ChainStock.faces r) :=
  Tile.Construction.Chain.Render.role_fixed (context.side + 2) r

theorem place_nbr (context : ReceiverContext code) (p : Position 3) (d : Direction 3) :
    nbr (context.place p) (turnJ context.turn d) = context.place (nbr p d) :=
  (Tile.Construction.Intake.Chain.place_step context p d).symm

/-! ## 3. Blocked cells of a CHAIN role -/

/-- A CHAIN blocker, placed, is a receiver need of every CHAIN role. -/
theorem blocker_mem_Blk (context : ReceiverContext code) (i : Fin context.chainMoves.length)
    (p : Position 3) (hp : p ∈ Tile.Construction.Chain.Chain.blockerSet context.C context.M) :
    context.place p ∈
      (AuthSource.receiver context (.chain i) : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  change _ ∈ (needs hcode hseed (.receiver context .chain)).map Need.position
  unfold needs
  have need : (⟨.cut, context.place p⟩ : Need) ∈
      receiverNeeds hcode hseed context .chain := by
    unfold receiverNeeds
    exact List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩
  exact List.mem_map.mpr ⟨_, need, rfl⟩

/-- A placed earlier walk cell is a source-earlier CHAIN move. -/
theorem walk_prior_mem_Blk (context : ReceiverContext code) (i : Fin context.chainMoves.length)
    (p : Position 3) (hp : p ∈ ((walkA context.C context.M).take i.val).map Ann.pos) :
    context.place p ∈
      (AuthSource.receiver context (.chain i) : AuthSource code hcode hseed).Blk := by
  apply Tile.Construction.Chain.ForkGeometry.prior_mem_Blk context i
  have key : ∀ k : ℕ, p ∈ ((walkA context.C context.M).take k).map Ann.pos →
      context.place p ∈ (context.chainMoves.take k).map Prod.fst := by
    intro k hk
    rw [chain_moves_walk, ← List.map_take, List.map_map]
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  exact key i.val hp

theorem frame_blocked_mem_Blk (context : ReceiverContext code)
    (i : Fin context.chainMoves.length) (p : Position 3)
    (hp : p ∈ chainBlockers context.C context.M ∨
      p ∈ ((walkA context.C context.M).take i.val).map Ann.pos) :
    context.place p ∈
      (AuthSource.receiver context (.chain i) : AuthSource code hcode hseed).Blk := by
  rcases hp with hp | hp
  · exact blocker_mem_Blk context i p hp
  · exact walk_prior_mem_Blk context i p hp

/-! ## 4. Receiver contact of every non-terminal CHAIN role -/

/-- **Receiver contact of every non-terminal CHAIN role.** -/
theorem chain_contact (context : ReceiverContext code) (i : Fin context.chainMoves.length)
    (hnext : i.val + 1 < context.chainMoves.length) :
    ReceiverContact (hcode := hcode) (hseed := hseed) context (.chain i) := by
  intro e x hx hpos
  have hwi : i.val + 1 < (walkA context.C context.M).length := by
    rw [← chain_length]; exact hnext
  obtain ⟨r, hr⟩ := walk_role context.C context.M i.val (by omega)
  obtain ⟨r', hr'⟩ := walk_role context.C context.M (i.val + 1) hwi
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
  obtain ⟨label, parentFace, _⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _
      hpos
  rw [Tile.Construction.Family.OwnedFrame.tile_face] at parentFace
  obtain ⟨l0, hl0, -⟩ := Option.map_eq_some_iff.mp parentFace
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
    rcases zero_contact context.C context.M i.val hwi r hr d w hl0 q hq hqw hqf with
      hblk | ⟨hposEq, htileEq⟩
    · left
      exact frame_blocked_mem_Blk context i _ hblk
    · rcases Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_classification w with priv | reset | launch
      · right
        obtain ⟨target, htarget, -, -, hxt⟩ :=
          Tile.Construction.Chain.ReceiverRefinement.private_output_receiver context.turn r d w priv
              hl0
            hout x hx hpos
        have hqt : q = target := Option.some.inj (hq.symm.trans htarget)
        refine ⟨.chain ⟨i.val + 1, hnext⟩, ReceiverEdge.chain i ⟨i.val + 1, hnext⟩ rfl, ?_⟩
        change context.chainMoves.get ⟨i.val + 1, hnext⟩ = _
        rw [List.get_eq_getElem, chain_get context (i.val + 1) hnext]
        rw [hxt, ← hqt, htileEq, ← hposEq]
        rw [hr']
        exact congrArg _ (render_role context r')
      · exact absurd reset (Tile.Construction.Chain.ReceiverRefinement.output_ne_reset r d w hout)
      · exfalso
        subst launch
        have hqe : q = .exit := Option.some.inj (hq.symm.trans rfl)
        subst hqe
        rw [hr'] at htileEq
        have hface : nodeTile (.role r') (nodeInF .exit) = some (spellW .launch) := by
          rw [← htileEq]
          rfl
        exact absurd (Tile.Construction.Prefix.ProbeTailRouteChainReceiver.node_eq_of_receiver_face
          (q := .exit) rfl hface) (by simp)

/-! ## 5. The registration -/

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Non-terminal CHAIN parent.** A birth whose registered raw parent is a non-terminal CHAIN
role of a receiver context is admitted (as the next CHAIN move). -/
theorem raw_chain_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (context : ReceiverContext code) (i : Fin context.chainMoves.length)
    (hnext : i.val + 1 < context.chainMoves.length)
    (hs : (prevOf T c hc p hp).source = .receiver context (.chain i)) :
    Admitted raw c (prevOf T c hc) :=
  receiver_interior T c hc p hp hpar context (.chain i) hs (chain_contact context i hnext)

end

end Tile.Construction.Chain.Registration

#print axioms Tile.Construction.Chain.Registration.entry_prefix
#print axioms Tile.Construction.Chain.Registration.walk_entry
#print axioms Tile.Construction.Chain.Registration.zero_step
#print axioms Tile.Construction.Chain.Registration.zero_contact
#print axioms Tile.Construction.Chain.Registration.chain_contact
#print axioms Tile.Construction.Chain.Registration.raw_chain_admitted
