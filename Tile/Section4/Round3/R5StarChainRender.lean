/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarIntakeChain
import Tile.Section4.Round3.P5TRouteChain
import Tile.Section4.U4.SeamRepairTransport
import Tile.Gadgets.CertifiedRouteFromRouteOK
import Tile.ATAM.SingletonRoot

/-! # M4 §2.2: the receiver CHAIN is a positive chain

`docs/r5-m4-proof.md` §2.2 (CP3 §§3–7). The receiver CHAIN script
`ReceiverContext.chainMoves` is the structural CHAIN walk `walkMovesS side C M`
in the lane, whose tiles are `renderS side u = seamRepairAll (FrozenFrames.tile (side+2) u)`
of the frame-zero CHAIN role tiles `u = G1P5ChainStock.faces r`.

* Frame zero: the intrinsic CHAIN route `walkMovesT ++ [exitT]` is route-certified
  (`P5TRouteChain.chain_routeOK_source_with_exit`) in a unit-strength source
  system over its stock, so consecutive moves share a label on facing faces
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
namespace Tile.Section4.Round3.R5StarChainRender
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Gadgets.Competition Tile.Gadgets.CertifiedRouteFromRouteOK
open Tile.Section4.U4
open R5StarSource R5StarIntakeChain
open Tile.Section4.Round3.P5TRouteChain (walkMovesT exitT walkA chainPieces pmA routeA Ann)
noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. Frame-zero shared labels -/

/-- The preceding move is adjacent and shares a label with its child; the
direction points from the child to the parent. -/
def SParent (parent child : PhysicalMove 3 String) : Prop :=
  ∃ e : Direction 3, Position.translate e.step child.1 = parent.1 ∧
    ∃ l : String, child.2 e = some l ∧ parent.2 e.opposite = some l

private def rootTile : PhysicalTile 3 String := P5TRouteChainReceiver.exitTileT

private theorem root_mem : rootTile ∈ P5TRouteChainReceiver.chainExitStock :=
  Finset.mem_insert_self _ _

/-- Unit-strength source system over the CHAIN stock, used only to read the
static label facts out of the CHAIN route certificate. -/
private noncomputable def sourceSystem : System 3 String where
  glue := ⟨fun _ => 1⟩
  tileSet := P5TRouteChainReceiver.chainExitStock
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
  have hr := P5TRouteChain.chain_routeOK_source_with_exit sourceSystem rfl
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

theorem pmS_eq (s : Fin 4) (x : Q6serGen.CKind × ℤ) :
    P5TDrivers.pmS s x = (pmA x).map (fun a => P5TDrivers.renderMove s a.move) := by
  unfold P5TDrivers.pmS pmA
  rw [List.map_zipWith]
  rfl

theorem routeS_eq (s : Fin 4) :
    ∀ xs, P5TDrivers.routeS s xs =
      (routeA xs).map (fun a => P5TDrivers.renderMove s a.move)
  | [] => rfl
  | x :: xs => by
    rw [P5TDrivers.routeS, routeA, List.map_append, pmS_eq, routeS_eq s xs]

theorem walkMovesS_eq (s : Fin 4) (n m : ℕ) :
    P5TDrivers.walkMovesS s n m = (walkMovesT n m).map (P5TDrivers.renderMove s) := by
  unfold P5TDrivers.walkMovesS walkMovesT walkA chainPieces
  rw [routeS_eq, List.map_map]
  rfl

/-! ## 3. The seam repair fixes the framed CHAIN roles -/

def zmD : Direction 3 := ⟨2, .negative⟩
def zpD : Direction 3 := ⟨2, .positive⟩

theorem turnJ_zm (j : Fin 4) : OwnedFrame.turnJ j zmD = zmD := by
  fin_cases j <;> rfl

theorem turnJ_zp (j : Fin 4) : OwnedFrame.turnJ j zpD = zpD := by
  fin_cases j <;> rfl

theorem frame_zm (j : Fin 4) (u : PhysicalTile 3 String) :
    FrozenFrames.tile j u zmD = (u zmD).map (FrozenFrames.label j) := by
  conv_lhs => rw [← turnJ_zm j]
  exact OwnedFrame.tile_face j u zmD

theorem frame_zp (j : Fin 4) (u : PhysicalTile 3 String) :
    FrozenFrames.tile j u zpD = (u zpD).map (FrozenFrames.label j) := by
  conv_lhs => rw [← turnJ_zp j]
  exact OwnedFrame.tile_face j u zpD

theorem oldFork_zm (j : Fin 4) (p : Bool) : P5ForkReplacementDesign.oldFork j p zmD = none := by
  unfold P5ForkReplacementDesign.oldFork
  rw [frame_zm]
  simp [Q6InventoryRepair.sideZeroFork, P5ForkReplacementDesign.sourceFork, GlueLift.liftTile,
    Race55Source.nativeTile, zmD, Tile.Checker.TreeStock.yp, Tile.Checker.TreeStock.xm,
    Tile.Checker.TreeStock.zp, Race55Source.xm, Race55Source.yp, Race55Source.zp]

theorem oldFork_zp (j : Fin 4) (p : Bool) : P5ForkReplacementDesign.oldFork j p zpD ≠ none := by
  unfold P5ForkReplacementDesign.oldFork
  rw [frame_zp]
  simp [Q6InventoryRepair.sideZeroFork, P5ForkReplacementDesign.sourceFork, GlueLift.liftTile,
    Race55Source.nativeTile, zpD, Tile.Checker.TreeStock.yp, Tile.Checker.TreeStock.xm,
    Tile.Checker.TreeStock.zp, Race55Source.xm, Race55Source.yp, Race55Source.zp]

theorem fixed_of_zm (j : Fin 4) (u : PhysicalTile 3 String) (h : u zmD ≠ none) :
    P5SeamRepair.seamRepairAll (FrozenFrames.tile j u) = FrozenFrames.tile j u := by
  apply SeamRepairTransport.seamRepairAll_fixed_of_ne
  intro k p he
  have hz := congrFun he zmD
  rw [frame_zm, oldFork_zm] at hz
  exact h (Option.map_eq_none_iff.mp hz)

theorem fixed_of_zp (j : Fin 4) (u : PhysicalTile 3 String) (h : u zpD = none) :
    P5SeamRepair.seamRepairAll (FrozenFrames.tile j u) = FrozenFrames.tile j u := by
  apply SeamRepairTransport.seamRepairAll_fixed_of_ne
  intro k p he
  have hz := congrFun he zpD
  rw [frame_zp, h] at hz
  exact oldFork_zp k p hz.symm

theorem frame_cover (j : Fin 4) (u : PhysicalTile 3 String)
    (h : DelayDepositRepairStock.PortCover u) :
    DelayDepositRepairStock.PortCover (FrozenFrames.tile j u) :=
  DelayDepositRepairStock.cover_image (FrozenFrames.label j)
    (FrameAction.dirPerm (QT.rhoPow j.val)) u h

theorem fixed_of_cover (j : Fin 4) (u : PhysicalTile 3 String)
    (h : DelayDepositRepairStock.PortCover u) :
    P5SeamRepair.seamRepairAll (FrozenFrames.tile j u) = FrozenFrames.tile j u := by
  apply SeamRepairTransport.seamRepairAll_fixed_of_ne
  intro k p he
  exact DelayDepositRepairStock.not_cover_of_three _ (DelayDepositRepairStock.oldFork_three k p)
    (he ▸ frame_cover j u h)

theorem cover_map {α β : Type} (f : α → β) (u : PhysicalTile 3 α)
    (h : DelayDepositRepairStock.PortCover u) :
    DelayDepositRepairStock.PortCover (fun e => (u e).map f) := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, fun e he => h e ((DelayDepositRepairStock.map_ne_none f _).mp he)⟩

theorem cover_two {α : Type} (a b : Direction 3) (u : PhysicalTile 3 α)
    (h : ∀ e, e ≠ a → e ≠ b → u e = none) : DelayDepositRepairStock.PortCover u :=
  ⟨a, b, fun e he => by
    by_contra hc
    push Not at hc
    exact he (h e hc.1 hc.2)⟩

theorem tile2_cover (a b : Direction 3) (ga gb : Q6StructuralReturn.Port) :
    DelayDepositRepairStock.PortCover (Q6StructuralReturn.tile2 a ga b gb) :=
  cover_two a b _ fun e h1 h2 => by simp [Q6StructuralReturn.tile2, h1, h2]

theorem reset_cover (p : Q6StructuralStitch.ResetPhase) (i : Fin (Q6StructuralStitch.points p).length) :
    DelayDepositRepairStock.PortCover (Q6StructuralWorkingReset.resetTile p i) := by
  by_cases h : i.val + 1 < (Q6StructuralStitch.points p).length
  · refine cover_two (Q6StructuralNativeReturn.toward (Q6StructuralStitch.points p)[i.val]
        (if h0 : i.val = 0 then Q6StructuralWorkingReset.producer p
          else (Q6StructuralStitch.points p)[i.val - 1]'(by omega)))
      (Q6StructuralNativeReturn.toward (Q6StructuralStitch.points p)[i.val]
        ((Q6StructuralStitch.points p)[i.val + 1]'h)) _ fun e h1 h2 => ?_
    simp only [Q6StructuralWorkingReset.resetTile]
    rw [if_neg h1, dif_pos h, if_neg h2]
  · refine cover_two (Q6StructuralNativeReturn.toward (Q6StructuralStitch.points p)[i.val]
        (if h0 : i.val = 0 then Q6StructuralWorkingReset.producer p
          else (Q6StructuralStitch.points p)[i.val - 1]'(by omega)))
      (Q6StructuralWorkingReset.finalDirection p) _ fun e h1 h2 => ?_
    simp only [Q6StructuralWorkingReset.resetTile]
    rw [if_neg h1, dif_neg h, if_neg h2]

theorem seal_serial_cover (p : Q6StructuralSealLN.Phase)
    (i : Fin (Q6StructuralSealLN.points p).length) :
    DelayDepositRepairStock.PortCover (Q6StructuralSealLN.serialTile p i) := by
  by_cases h : i.val + 1 < (Q6StructuralSealLN.points p).length
  · refine cover_two (Q6StructuralNativeReturn.toward (Q6StructuralSealLN.points p)[i.val]
        ((Q6StructuralSealLN.points p)[i.val + 1]'h))
      (Q6StructuralNativeReturn.toward (Q6StructuralSealLN.points p)[i.val]
        (if h0 : i.val = 0 then Q6StructuralSealLN.producer p
          else (Q6StructuralSealLN.points p)[i.val - 1]'(by omega))) _ fun e h1 h2 => ?_
    simp only [Q6StructuralSealLN.serialTile]
    rw [dif_pos h, if_neg h1, if_neg h2]
  · refine cover_two Tile.Checker.TreeStock.zp
      (Q6StructuralNativeReturn.toward (Q6StructuralSealLN.points p)[i.val]
        (if h0 : i.val = 0 then Q6StructuralSealLN.producer p
          else (Q6StructuralSealLN.points p)[i.val - 1]'(by omega))) _ fun e h1 h2 => ?_
    simp only [Q6StructuralSealLN.serialTile]
    rw [dif_neg h, if_neg h1, if_neg h2]

/-- **The seam repair fixes every framed CHAIN role.** -/
theorem role_fixed (j : Fin 4) (r : G1P5ChainStock.Role) :
    P5SeamRepair.seamRepairAll (FrozenFrames.tile j (G1P5ChainStock.faces r)) =
      FrozenFrames.tile j (G1P5ChainStock.faces r) := by
  rcases r with (⟨p, i⟩ | first) | (r | r)
  · exact fixed_of_cover j _ (reset_cover p i)
  · apply fixed_of_zm
    cases first <;> simp [G1P5ChainStock.faces, Q6StructuralWorkingReset.faces,
      Q6StructuralWorkingReset.resetFork, zmD, Q6StructuralReturn.xp, Q6StructuralReturn.zm]
  · cases r with
    | fork =>
      apply fixed_of_zm
      simp [G1P5ChainStock.faces, Q6StructuralReturn.faces, Q6StructuralReturn.facesWith,
        Q6StructuralReturn.typedFaces, Q6StructuralReturn.forkTile, zmD, Q6StructuralReturn.zm]
    | entrance i =>
      apply fixed_of_cover
      show DelayDepositRepairStock.PortCover
        (fun e => (Q6StructuralReturn.entranceTile i e).map Q6StructuralReturn.spell)
      apply cover_map
      unfold Q6StructuralReturn.entranceTile
      split_ifs <;> exact tile2_cover _ _ _ _
    | middle i =>
      apply fixed_of_cover
      show DelayDepositRepairStock.PortCover
        (fun e => (Q6StructuralReturn.middleTile i e).map Q6StructuralReturn.spell)
      apply cover_map
      unfold Q6StructuralReturn.middleTile
      split_ifs <;> exact tile2_cover _ _ _ _
    | terminal i =>
      apply fixed_of_cover
      show DelayDepositRepairStock.PortCover
        (fun e => (Q6StructuralReturn.terminalTile i e).map Q6StructuralReturn.spell)
      apply cover_map
      unfold Q6StructuralReturn.terminalTile
      split_ifs <;> exact tile2_cover _ _ _ _
  · cases r with
    | fork =>
      apply fixed_of_zm
      simp [G1P5ChainStock.faces, Q6StructuralSealLN.faces, Q6StructuralSealLN.typedFaces,
        Q6StructuralSealLN.forkTile, zmD, Tile.Checker.TreeStock.zm]
    | west i =>
      apply fixed_of_cover
      exact cover_map _ _ (seal_serial_cover _ _)
    | head i =>
      apply fixed_of_cover
      exact cover_map _ _ (seal_serial_cover _ _)
    | cap i =>
      by_cases h0 : i.val = 0
      · apply fixed_of_zp
        show (Q6StructuralSealLN.capTile i zpD).map Q6StructuralSealLN.spell = none
        simp [Q6StructuralSealLN.capTile, h0, zpD, Tile.Checker.TreeStock.zp]
      · apply fixed_of_cover
        show DelayDepositRepairStock.PortCover
          (fun e => (Q6StructuralSealLN.capTile i e).map Q6StructuralSealLN.spell)
        apply cover_map
        have : Q6StructuralSealLN.capTile i =
            Q6StructuralSealLN.serialTile .cap (Q6StructuralSealLN.capIndex i) := by
          funext e
          simp [Q6StructuralSealLN.capTile, h0]
        rw [this]
        exact seal_serial_cover _ _

/-! ## 4. Lane transport -/

/-- **A frame-zero shared label of two repair-fixed tiles is a positive bond of
their lane images.** -/
theorem render_link (c : ReceiverContext code) {a b : PhysicalMove 3 String}
    (h : SParent a b)
    (ha : P5SeamRepair.seamRepairAll (FrozenFrames.tile (c.side + 2) a.2) =
      FrozenFrames.tile (c.side + 2) a.2)
    (hb : P5SeamRepair.seamRepairAll (FrozenFrames.tile (c.side + 2) b.2) =
      FrozenFrames.tile (c.side + 2) b.2) :
    Link hcode hseed (c.place a.1, P5TDrivers.renderS c.side a.2)
      (c.place b.1, P5TDrivers.renderS c.side b.2) := by
  obtain ⟨e, hp, l, hl, hr⟩ := h
  unfold P5TDrivers.renderS
  rw [ha, hb]
  refine ⟨OwnedFrame.turnJ c.turn e, ?_, ?_⟩
  · change Position.translate _ (c.place b.1) = c.place a.1
    rw [← place_step, hp]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨FrozenFrames.label c.turn l, ?_, ?_, strength_pos _⟩
    · change FrozenFrames.tile c.turn b.2 (OwnedFrame.turnJ c.turn e) = _
      rw [OwnedFrame.tile_face, hl]
      rfl
    · change FrozenFrames.tile c.turn a.2 (OwnedFrame.turnJ c.turn e).opposite = _
      rw [OwnedFrame.tile_face_opp, hr]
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
    ∀ a ∈ walkMovesT n m, ∃ r : G1P5ChainStock.Role, a.2 = G1P5ChainStock.faces r := by
  intro a ha
  unfold walkMovesT at ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  suffices h : ∀ xs, ∀ x ∈ routeA xs, ∃ r, x.node = P5TRouteChainReceiver.Node.role r by
    obtain ⟨r, hr⟩ := h _ x hx
    exact ⟨r, by simp [Ann.move, hr, P5TRouteChainReceiver.nodeTile]⟩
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
  P5SeamRepair.seamRepairAll (FrozenFrames.tile (s + 2) u) = FrozenFrames.tile (s + 2) u

theorem chainMoves_eq (c : ReceiverContext code) :
    c.chainMoves = (walkMovesT c.C c.M).map
      (fun a => (c.place a.1, P5TDrivers.renderS c.side a.2)) := by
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

#print axioms Tile.Section4.Round3.R5StarChainRender.chain_parent_chain
#print axioms Tile.Section4.Round3.R5StarChainRender.role_fixed
#print axioms Tile.Section4.Round3.R5StarChainRender.chain_chain

end Tile.Section4.Round3.R5StarChainRender
