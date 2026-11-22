/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.Chain
import Tile.Construction.Chain.ProbeTailRouteChain
import Tile.Construction.Probe.SeamRepairTransport
import Tile.Gadgets.CertifiedRouteFromRouteOK
import Tile.ATAM.SingletonRoot

/-! # M4 §2.2: the receiver CHAIN is a positive chain

`docs/r5-m4-proof.md` §2.2 (CP3 §§3–7). The receiver CHAIN script
`ReceiverContext.chainMoves` is the structural CHAIN walk `walkMovesS side C M`
in the lane, whose tiles are `renderS side u = seamRepairAll (Tile.Construction.Frames.Frozen.tile
(side+2) u)` of the frame-zero CHAIN role tiles `u = Tile.Construction.Passes.Lift.ChainStock.faces
r`.

* Frame zero: the intrinsic CHAIN route `walkMovesT ++ [exitT]` is route-certified
  (`Tile.Construction.Chain.ProbeTailRouteChain.chain_routeOK_source_with_exit`) in a unit-strength
  source system over its stock, so consecutive moves share a label on facing faces
  (`chain_parent_chain`, via `routeOK_positiveChain`).
* `walkMovesS side = (walkMovesT).map (renderMove side)` (`walkMovesS_eq`).
* The seam repair fixes every framed CHAIN role (`role_fixed`): an old fork has no
  `zm` port, a `zp` port and three ports (`oldFork_zm`, `oldFork_zp`,
  `oldFork_three`); every CHAIN fork has a `zm` port, the first retained seal cap
  has no `zp` port, every other CHAIN role has at most two ports.
* A frame-zero shared label is a positive bond of the lane images (`render_link`).

Hence `chain_chain : IsChain Link c.chainMoves`, and the frame-zero exit link
`chain_exit_link` for the PROBE seam. -/
set_option autoImplicit false
namespace Tile.Construction.Chain.Render
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Gadgets.Competition Tile.Gadgets.CertifiedRouteFromRouteOK
open Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain
open Tile.Construction.Chain.ProbeTailRouteChain (walkMovesT exitT walkA chainPieces pmA routeA Ann)
noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. Frame-zero shared labels -/

/-- The preceding move is adjacent and shares a label with its child; the
direction points from the child to the parent. -/
def SParent (parent child : PhysicalMove 3 String) : Prop :=
  ∃ e : Direction 3, Position.translate e.step child.1 = parent.1 ∧
    ∃ l : String, child.2 e = some l ∧ parent.2 e.opposite = some l

private def rootTile : PhysicalTile 3 String :=
    Tile.Construction.Prefix.ProbeTailRouteChainReceiver.exitTileT

private theorem root_mem : rootTile ∈
    Tile.Construction.Prefix.ProbeTailRouteChainReceiver.chainExitStock :=
  Finset.mem_insert_self _ _

/-- Unit-strength source system over the CHAIN stock, used only to read the
static label facts out of the CHAIN route certificate. -/
private noncomputable def sourceSystem : System 3 String where
  glue := ⟨fun _ => 1⟩
  tileSet := Tile.Construction.Prefix.ProbeTailRouteChainReceiver.chainExitStock
  seed := System.SingletonRoot.raw 0 rootTile
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [System.SingletonRoot.raw_support]; exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p t ht
    by_cases hp : p = 0
    · subst p
      rw [System.SingletonRoot.raw_root] at ht
      exact Option.some.inj ht ▸ root_mem
    · rw [System.SingletonRoot.raw_of_ne rootTile hp] at ht
      cases ht
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ _ _)

/-- **The frame-zero CHAIN route with its exit shares labels move by move.** -/
theorem chain_parent_chain (n m : ℕ) :
    List.IsChain SParent (walkMovesT n m ++ [exitT n m]) := by
  have hr := Tile.Construction.Chain.ProbeTailRouteChain.chain_routeOK_source_with_exit sourceSystem
      rfl
    (fun _ => Nat.one_pos) n m
  have hc := routeOK_positiveChain sourceSystem (canonicalIndex sourceSystem.tileSet)
    (canonicalIndex_checkB _) _ _ hr
  have hc' := (List.isChain_map _).mp hc
  apply hc'.imp
  intro a c h
  obtain ⟨e, hp, hb⟩ := h
  obtain ⟨l, hl, hr, _⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hb
  exact ⟨e, hp, l, hl, hr⟩

/-! ## 2. The structural walk is the rendered frame-zero walk -/

theorem pmS_eq (s : Fin 4) (x : Tile.Construction.Prefix.Q6serGen.CKind × ℤ) :
    Tile.Construction.Prefix.ProbeTailDrivers.pmS s x =
        (pmA x).map (fun a => Tile.Construction.Prefix.ProbeTailDrivers.renderMove s a.move) := by
  unfold Tile.Construction.Prefix.ProbeTailDrivers.pmS pmA
  rw [List.map_zipWith]
  rfl

theorem routeS_eq (s : Fin 4) :
    ∀ xs, Tile.Construction.Prefix.ProbeTailDrivers.routeS s xs =
      (routeA xs).map (fun a => Tile.Construction.Prefix.ProbeTailDrivers.renderMove s a.move)
  | [] => rfl
  | x :: xs => by
    rw [Tile.Construction.Prefix.ProbeTailDrivers.routeS, routeA, List.map_append, pmS_eq,
        routeS_eq s xs]

theorem walkMovesS_eq (s : Fin 4) (n m : ℕ) :
    Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS s n m =
        (walkMovesT n m).map (Tile.Construction.Prefix.ProbeTailDrivers.renderMove s) := by
  unfold Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS walkMovesT walkA chainPieces
  rw [routeS_eq, List.map_map]
  rfl

/-! ## 3. The seam repair fixes the framed CHAIN roles -/

def zmD : Direction 3 := ⟨2, .negative⟩
def zpD : Direction 3 := ⟨2, .positive⟩

theorem turnJ_zm (j : Fin 4) : Tile.Construction.Family.OwnedFrame.turnJ j zmD = zmD := by
  fin_cases j <;> rfl

theorem turnJ_zp (j : Fin 4) : Tile.Construction.Family.OwnedFrame.turnJ j zpD = zpD := by
  fin_cases j <;> rfl

theorem frame_zm (j : Fin 4) (u : PhysicalTile 3 String) :
    Tile.Construction.Frames.Frozen.tile j u zmD = (u zmD).map
        (Tile.Construction.Frames.Frozen.label j) := by
  conv_lhs => rw [← turnJ_zm j]
  exact Tile.Construction.Family.OwnedFrame.tile_face j u zmD

theorem frame_zp (j : Fin 4) (u : PhysicalTile 3 String) :
    Tile.Construction.Frames.Frozen.tile j u zpD = (u zpD).map
        (Tile.Construction.Frames.Frozen.label j) := by
  conv_lhs => rw [← turnJ_zp j]
  exact Tile.Construction.Family.OwnedFrame.tile_face j u zpD

theorem oldFork_zm (j : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p zmD = none := by
  unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork
  rw [frame_zm]
  simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork, GlueLift.liftTile,
    Tile.Construction.Race.Race55Source.nativeTile, zmD, Tile.Checker.TreeStock.yp,
        Tile.Checker.TreeStock.xm,
    Tile.Checker.TreeStock.zp, Tile.Construction.Race.Race55Source.xm,
        Tile.Construction.Race.Race55Source.yp, Tile.Construction.Race.Race55Source.zp]

theorem oldFork_zp (j : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p zpD ≠ none := by
  unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork
  rw [frame_zp]
  simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork, GlueLift.liftTile,
    Tile.Construction.Race.Race55Source.nativeTile, zpD, Tile.Checker.TreeStock.yp,
        Tile.Checker.TreeStock.xm,
    Tile.Checker.TreeStock.zp, Tile.Construction.Race.Race55Source.xm,
        Tile.Construction.Race.Race55Source.yp, Tile.Construction.Race.Race55Source.zp]

theorem fixed_of_zm (j : Fin 4) (u : PhysicalTile 3 String) (h : u zmD ≠ none) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile j u) = Tile.Construction.Frames.Frozen.tile j u := by
  apply Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne
  intro k p he
  have hz := congrFun he zmD
  rw [frame_zm, oldFork_zm] at hz
  exact h (Option.map_eq_none_iff.mp hz)

theorem fixed_of_zp (j : Fin 4) (u : PhysicalTile 3 String) (h : u zpD = none) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile j u) = Tile.Construction.Frames.Frozen.tile j u := by
  apply Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne
  intro k p he
  have hz := congrFun he zpD
  rw [frame_zp, h] at hz
  exact oldFork_zp k p hz.symm

theorem frame_cover (j : Fin 4) (u : PhysicalTile 3 String)
    (h : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover u) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Frames.Frozen.tile j u) :=
  Tile.Construction.Passes.Delay.DepositRepairStock.cover_image
      (Tile.Construction.Frames.Frozen.label j)
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)) u h

theorem fixed_of_cover (j : Fin 4) (u : PhysicalTile 3 String)
    (h : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover u) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile j u) = Tile.Construction.Frames.Frozen.tile j u := by
  apply Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne
  intro k p he
  exact Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
      (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three k p)
    (he ▸ frame_cover j u h)

theorem cover_map {α β : Type} (f : α → β) (u : PhysicalTile 3 α)
    (h : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover u) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover (fun e => (u e).map f) := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, fun e he => h e ((Tile.Construction.Passes.Delay.DepositRepairStock.map_ne_none f
      _).mp he)⟩

theorem cover_two {α : Type} (a b : Direction 3) (u : PhysicalTile 3 α)
    (h : ∀ e, e ≠ a → e ≠ b → u e = none) :
        Tile.Construction.Passes.Delay.DepositRepairStock.PortCover u :=
  ⟨a, b, fun e he => by
    by_contra hc
    push Not at hc
    exact he (h e hc.1 hc.2)⟩

theorem tile2_cover (a b : Direction 3) (ga gb : Tile.Construction.Prefix.Return.Port) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Prefix.Return.tile2 a ga b gb) :=
  cover_two a b _ fun e h1 h2 => by simp [Tile.Construction.Prefix.Return.tile2, h1, h2]

theorem reset_cover (p : Tile.Construction.Prefix.Stitch.ResetPhase)
    (i : Fin (Tile.Construction.Prefix.Stitch.points p).length) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Prefix.WorkingReset.resetTile p i) := by
  by_cases h : i.val + 1 < (Tile.Construction.Prefix.Stitch.points p).length
  · refine cover_two (Tile.Construction.Prefix.NativeReturn.toward
      (Tile.Construction.Prefix.Stitch.points p)[i.val]
        (if h0 : i.val = 0 then Tile.Construction.Prefix.WorkingReset.producer p
          else (Tile.Construction.Prefix.Stitch.points p)[i.val - 1]'(by omega)))
      (Tile.Construction.Prefix.NativeReturn.toward (Tile.Construction.Prefix.Stitch.points
          p)[i.val]
        ((Tile.Construction.Prefix.Stitch.points p)[i.val + 1]'h)) _ fun e h1 h2 => ?_
    simp only [Tile.Construction.Prefix.WorkingReset.resetTile]
    rw [if_neg h1, dif_pos h, if_neg h2]
  · refine cover_two (Tile.Construction.Prefix.NativeReturn.toward
      (Tile.Construction.Prefix.Stitch.points p)[i.val]
        (if h0 : i.val = 0 then Tile.Construction.Prefix.WorkingReset.producer p
          else (Tile.Construction.Prefix.Stitch.points p)[i.val - 1]'(by omega)))
      (Tile.Construction.Prefix.WorkingReset.finalDirection p) _ fun e h1 h2 => ?_
    simp only [Tile.Construction.Prefix.WorkingReset.resetTile]
    rw [if_neg h1, dif_neg h, if_neg h2]

theorem seal_serial_cover (p : Tile.Construction.Prefix.SealLN.Phase)
    (i : Fin (Tile.Construction.Prefix.SealLN.points p).length) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Prefix.SealLN.serialTile p i) := by
  by_cases h : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length
  · refine cover_two (Tile.Construction.Prefix.NativeReturn.toward
      (Tile.Construction.Prefix.SealLN.points p)[i.val]
        ((Tile.Construction.Prefix.SealLN.points p)[i.val + 1]'h))
      (Tile.Construction.Prefix.NativeReturn.toward (Tile.Construction.Prefix.SealLN.points
          p)[i.val]
        (if h0 : i.val = 0 then Tile.Construction.Prefix.SealLN.producer p
          else (Tile.Construction.Prefix.SealLN.points p)[i.val - 1]'(by omega))) _ fun e h1 h2 =>
              ?_
    simp only [Tile.Construction.Prefix.SealLN.serialTile]
    rw [dif_pos h, if_neg h1, if_neg h2]
  · refine cover_two Tile.Checker.TreeStock.zp
      (Tile.Construction.Prefix.NativeReturn.toward (Tile.Construction.Prefix.SealLN.points
          p)[i.val]
        (if h0 : i.val = 0 then Tile.Construction.Prefix.SealLN.producer p
          else (Tile.Construction.Prefix.SealLN.points p)[i.val - 1]'(by omega))) _ fun e h1 h2 =>
              ?_
    simp only [Tile.Construction.Prefix.SealLN.serialTile]
    rw [dif_neg h, if_neg h1, if_neg h2]

/-- **The seam repair fixes every framed CHAIN role.** -/
theorem role_fixed (j : Fin 4) (r : Tile.Construction.Passes.Lift.ChainStock.Role) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Passes.Lift.ChainStock.faces
        r)) =
      Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Passes.Lift.ChainStock.faces
          r) := by
  rcases r with (⟨p, i⟩ | first) | (r | r)
  · exact fixed_of_cover j _ (reset_cover p i)
  · apply fixed_of_zm
    cases first <;> simp [Tile.Construction.Passes.Lift.ChainStock.faces,
        Tile.Construction.Prefix.WorkingReset.faces,
      Tile.Construction.Prefix.WorkingReset.resetFork, zmD, Tile.Construction.Prefix.Return.xp,
          Tile.Construction.Prefix.Return.zm]
  · cases r with
    | fork =>
      apply fixed_of_zm
      simp [Tile.Construction.Passes.Lift.ChainStock.faces, Tile.Construction.Prefix.Return.faces,
          Tile.Construction.Prefix.Return.facesWith,
        Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.forkTile, zmD,
            Tile.Construction.Prefix.Return.zm]
    | entrance i =>
      apply fixed_of_cover
      show Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (fun e => (Tile.Construction.Prefix.Return.entranceTile i e).map
            Tile.Construction.Prefix.Return.spell)
      apply cover_map
      unfold Tile.Construction.Prefix.Return.entranceTile
      split_ifs <;> exact tile2_cover _ _ _ _
    | middle i =>
      apply fixed_of_cover
      show Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (fun e => (Tile.Construction.Prefix.Return.middleTile i e).map
            Tile.Construction.Prefix.Return.spell)
      apply cover_map
      unfold Tile.Construction.Prefix.Return.middleTile
      split_ifs <;> exact tile2_cover _ _ _ _
    | terminal i =>
      apply fixed_of_cover
      show Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (fun e => (Tile.Construction.Prefix.Return.terminalTile i e).map
            Tile.Construction.Prefix.Return.spell)
      apply cover_map
      unfold Tile.Construction.Prefix.Return.terminalTile
      split_ifs <;> exact tile2_cover _ _ _ _
  · cases r with
    | fork =>
      apply fixed_of_zm
      simp [Tile.Construction.Passes.Lift.ChainStock.faces, Tile.Construction.Prefix.SealLN.faces,
          Tile.Construction.Prefix.SealLN.typedFaces,
        Tile.Construction.Prefix.SealLN.forkTile, zmD, Tile.Checker.TreeStock.zm]
    | west i =>
      apply fixed_of_cover
      exact cover_map _ _ (seal_serial_cover _ _)
    | head i =>
      apply fixed_of_cover
      exact cover_map _ _ (seal_serial_cover _ _)
    | cap i =>
      by_cases h0 : i.val = 0
      · apply fixed_of_zp
        show (Tile.Construction.Prefix.SealLN.capTile i zpD).map
            Tile.Construction.Prefix.SealLN.spell = none
        simp [Tile.Construction.Prefix.SealLN.capTile, h0, zpD, Tile.Checker.TreeStock.zp]
      · apply fixed_of_cover
        show Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
          (fun e => (Tile.Construction.Prefix.SealLN.capTile i e).map
              Tile.Construction.Prefix.SealLN.spell)
        apply cover_map
        have : Tile.Construction.Prefix.SealLN.capTile i =
            Tile.Construction.Prefix.SealLN.serialTile .cap
                (Tile.Construction.Prefix.SealLN.capIndex i) := by
          funext e
          simp [Tile.Construction.Prefix.SealLN.capTile, h0]
        rw [this]
        exact seal_serial_cover _ _

/-! ## 4. Lane transport -/

/-- **A frame-zero shared label of two repair-fixed tiles is a positive bond of
their lane images.** -/
theorem render_link (c : ReceiverContext code) {a b : PhysicalMove 3 String}
    (h : SParent a b)
    (ha : Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile (c.side + 2) a.2) =
      Tile.Construction.Frames.Frozen.tile (c.side + 2) a.2)
    (hb : Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile (c.side + 2) b.2) =
      Tile.Construction.Frames.Frozen.tile (c.side + 2) b.2) :
    Link hcode hseed (c.place a.1, Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side a.2)
      (c.place b.1, Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side b.2) := by
  obtain ⟨e, hp, l, hl, hr⟩ := h
  unfold Tile.Construction.Prefix.ProbeTailDrivers.renderS
  rw [ha, hb]
  refine ⟨Tile.Construction.Family.OwnedFrame.turnJ c.turn e, ?_, ?_⟩
  · change Position.translate _ (c.place b.1) = c.place a.1
    rw [← place_step, hp]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label c.turn l, ?_, ?_, strength_pos _⟩
    · change Tile.Construction.Frames.Frozen.tile c.turn b.2
        (Tile.Construction.Family.OwnedFrame.turnJ c.turn e) = _
      rw [Tile.Construction.Family.OwnedFrame.tile_face, hl]
      rfl
    · change Tile.Construction.Frames.Frozen.tile c.turn a.2
        (Tile.Construction.Family.OwnedFrame.turnJ c.turn e).opposite = _
      rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, hr]
      rfl

theorem mem_zipWith_ex {α β γ : Type} (f : α → β → γ) :
    ∀ (l : List α) (l' : List β) (x : γ), x ∈ List.zipWith f l l' → ∃ a b, x = f a b
  | [], _, x, h => by simp at h
  | _ :: _, [], x, h => by simp at h
  | a :: l, b :: l', x, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, b, rfl⟩
    · exact mem_zipWith_ex f l l' x h

/-- The frame-zero CHAIN tiles are CHAIN role tiles. -/
theorem walkMovesT_role (n m : ℕ) :
    ∀ a ∈ walkMovesT n m, ∃ r : Tile.Construction.Passes.Lift.ChainStock.Role, a.2 =
        Tile.Construction.Passes.Lift.ChainStock.faces r := by
  intro a ha
  unfold walkMovesT at ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  suffices h : ∀ xs, ∀ x ∈ routeA xs, ∃ r, x.node =
      Tile.Construction.Prefix.ProbeTailRouteChainReceiver.Node.role r by
    obtain ⟨r, hr⟩ := h _ x hx
    exact ⟨r, by simp [Ann.move, hr, Tile.Construction.Prefix.ProbeTailRouteChainReceiver.nodeTile]⟩
  intro xs
  induction xs with
  | nil => intro x hx; simp [routeA] at hx
  | cons y ys ih =>
    intro x hx
    rw [routeA, List.mem_append] at hx
    rcases hx with hx | hx
    · unfold pmA at hx
      obtain ⟨_, r, rfl⟩ := mem_zipWith_ex _ _ _ _ hx
      exact ⟨r, rfl⟩
    · exact ih x hx

theorem isChain_mem {α : Type} {R : α → α → Prop} {P : α → Prop} :
    ∀ (l : List α), List.IsChain R l → (∀ a ∈ l, P a) →
      List.IsChain (fun a b => R a b ∧ P a ∧ P b) l
  | [], _, _ => List.IsChain.nil
  | [a], _, _ => List.IsChain.singleton a
  | a :: b :: l, h, hP => by
    rw [List.isChain_cons_cons] at h ⊢
    exact ⟨⟨h.1, hP a (by simp), hP b (by simp)⟩,
      isChain_mem (b :: l) h.2 (fun x hx => hP x (List.mem_cons_of_mem _ hx))⟩

/-- The seam repair fixes the frame-`(s+2)` image of `u`. -/
def Fixed (s : Fin 4) (u : PhysicalTile 3 String) : Prop :=
  Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
      (Tile.Construction.Frames.Frozen.tile (s + 2) u) =
      Tile.Construction.Frames.Frozen.tile (s + 2) u

theorem chainMoves_eq (c : ReceiverContext code) :
    c.chainMoves = (walkMovesT c.C c.M).map
      (fun a => (c.place a.1, Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side a.2)) := by
  unfold ReceiverContext.chainMoves
  rw [walkMovesS_eq, List.map_map]
  rfl

/-- **The receiver CHAIN is a positive chain.** -/
theorem chain_chain (c : ReceiverContext code) :
    List.IsChain (Link hcode hseed) c.chainMoves := by
  rw [chainMoves_eq]
  have h := (List.isChain_append.mp (chain_parent_chain c.C c.M)).1
  have h2 := isChain_mem (P := fun a => Fixed c.side a.2) _ h (fun a ha => by
    obtain ⟨r, hr⟩ := walkMovesT_role _ _ a ha
    show Fixed c.side a.2
    rw [hr]
    exact role_fixed _ r)
  exact (List.isChain_map _).mpr (h2.imp fun a b hab => render_link c hab.1 hab.2.1 hab.2.2)

end

#print axioms Tile.Construction.Chain.Render.chain_parent_chain
#print axioms Tile.Construction.Chain.Render.role_fixed
#print axioms Tile.Construction.Chain.Render.chain_chain

end Tile.Construction.Chain.Render
