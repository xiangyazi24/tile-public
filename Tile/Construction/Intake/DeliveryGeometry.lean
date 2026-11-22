/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Transport.ReceiverGeometry
import Tile.Construction.Progress.CaseNoHead
import Tile.Construction.Intake.OwnIntakeRet

/-!
# The geometry of the delivery prefix

`docs/r5-transport-proof.md` §2.4 (Step E, LanePlace, TdnFrameLanding, `head_cube`), review
the source analysis §8.2–8.3. All facts are about the installed layout maps (`laneCell`, `place`,
the chain legs); no state, stock or label enumeration.

* **LanePlace** `firstFrame_place`: a receiver context's first native frame places every local
  point at its lane cell, `c.firstFrame.place v = c.place v`.
* **`head_cube`**: the HEAD reader site of side `side` of `y` lies in the cube of `y`.
* **BondSide** `bondSide`: if `x = y + e.step` and `e'` is the side of `x` toward `y`
  (`sideStep e' = -e.step`, equivalently `y = destination (x, e')`, `dest_iff`), then a requested
  bond `0 < bondStrength t u e` is membership `t ∈ bindingSet u (segDir e')`; `side_of_dir` gives
  `e'` for every `e`.
* `exitSide_cover`: the three chain exits of a winner `w` are the three sides `≠ w + 2`, each
  reached by exactly one bay (`exitSide_injective`).
* **TdnFrameLanding** `tdnFrameLanding`: the frame handed on by the last TDN pass of the chain of
  bay `bay`, in block `b` on side `s`, is the lane frame `⟨laneCell n (b, e') 0, e'⟩` of the edge
  `(b, e')`, `e' = (chainId bay + s) % 4`. The per-chain landing identity is `tdn_landing`
  (chain `k` lands on `rot (-32L-17, 17h+284, 0) k`, the cell next to chain 0's gate).
  For an occurrence of `O[ρ,bay]` handing to Q6 (`q6_frame`) the edge is
  `(ρ.word.sender, exitSide (cbpFrameIndex ρ.side) bay)`; a receiver context on
  `destination (b, e')`, side `opp e'`, has exactly that first frame (`firstFrame_of_edge`).
-/

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingEnvelope
open Tile.Construction.Passes.Out.OutgoingLegs
open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame
    HandoffTarget)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Passes.Fan.StructuralWord (chainId)
open Tile.Construction.Chain.RetentionHome (Leg Lz hz)
open Tile.Construction.Model.ServiceInstallLayout (sideStep destination incoming opp exitSide)

variable {code : CanonicalTargetCode 2}

/-! ## 1. LanePlace and the HEAD cube -/

/-- **LanePlace.** The first native frame of a receiver context places every local point at its
lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (incoming c.receiver c.side) v 0
  rw [show Position.translate v (0 : Position 3) = v from add_zero v] at h
  show Position.translate (c.place 0) _ = Tile.Construction.Intake.Lane.laneCell _ _ v
  rw [h]
  show c.place 0 + _ = Tile.Construction.Family.FamNativeIntake.laneRot _ v + c.place 0
  rw [add_comm]
  rfl

/-- **`head_cube`**: the HEAD reader site of side `side` of `y` is in the cube of `y`. -/
theorem head_cube (y : Position 2) (side : Fin 4) :
    Tile.Construction.Progress.FiniteEnvelope.InCube code y
        (Tile.Construction.Progress.CaseNoHead.headSite code.tiles.length y side) := by
  unfold Tile.Construction.Progress.FiniteEnvelope.InCube
      Tile.Construction.Progress.CaseNoHead.headSite
  rw [Tile.Construction.Intake.Lane.laneCell_reader _ _ rfl rfl rfl,
      Tile.Construction.Model.ServiceInstallLayout.readerCell_blockIndex]
  rw [show ((incoming y side).1, (incoming y side).2) = incoming y side from rfl,
    (Tile.Construction.Model.ServiceInstallLayout.destination_incoming y side).1]

/-! ## 2. BondSide -/

/-- The side `e'` of `x = y + e.step` toward `y`: `sideStep e' = -e.step` iff
`y = destination (x, e')`. -/
theorem dest_iff (y : Position 2) (e : Direction 2) (e' : Fin 4) :
    destination (Position.translate e.step y, e') = y ↔ sideStep e' = -e.step := by
  show sideStep e' + (e.step + y) = y ↔ _
  constructor
  · intro h
    calc sideStep e' = (sideStep e' + (e.step + y)) - y - e.step := by abel
      _ = y - y - e.step := by rw [h]
      _ = -e.step := by abel
  · intro h
    rw [h]
    abel

/-- Every direction has a side pointing back along it. -/
theorem side_of_dir (e : Direction 2) : ∃ e' : Fin 4, sideStep e' = -e.step := by
  obtain ⟨ax, sg⟩ := e
  fin_cases ax <;> cases sg <;> decide

/-- The segment direction of the side pointing back along `e` is `e`. -/
theorem segDir_of_sideStep (e : Direction 2) (e' : Fin 4) (h : sideStep e' = -e.step) :
    Tile.Construction.Select.CarriedWordSelection.segDir e' = e := by
  obtain ⟨ax, sg⟩ := e
  revert h
  fin_cases e' <;> fin_cases ax <;> cases sg <;> decide

/-- **BondSide.** A requested bond `0 < bondStrength t u e` toward `y` from `x = y + e.step` is
membership of `t` in the binding set of `u` across `segDir e'`, `e'` the side of `x` toward `y`. -/
theorem bondSide (hcode : code.Valid) (t u : TileType 2 (GluePort code.Label)) (e : Direction 2)
    (e' : Fin 4) (he : sideStep e' = -e.step) (ht : t ∈ (code.system hcode).tileSet)
    (hb : 0 < bondStrength (code.system hcode).glue.interactionLaw t u e) :
    t ∈ Tile.Construction.Encoding.SideEncoder.bindingSet code hcode u
        (Tile.Construction.Select.CarriedWordSelection.segDir e') := by
  rw [segDir_of_sideStep e e' he]
  exact (Tile.Construction.Encoding.SideEncoder.mem_bindingSet_iff code hcode u e t).2 ⟨ht, hb⟩

/-! ## 3. The chain exits -/

theorem exitSide_eq (w : Fin 4) (bay : Fin 3) :
    (exitSide w bay).val = (w.val + chainId bay) % 4 := by
  fin_cases bay <;> fin_cases w <;> rfl

/-- The three exits of a winner `w` are the sides `≠ w + 2`. -/
theorem exitSide_cover (w e' : Fin 4) (h : e' ≠ w + 2) : ∃ bay : Fin 3, exitSide w bay = e' := by
  revert h
  fin_cases w <;> fin_cases e' <;> decide

theorem exitSide_injective (w : Fin 4) : Function.Injective (exitSide w) := by
  intro a b
  fin_cases w <;> fin_cases a <;> fin_cases b <;> decide

/-! ## 4. TdnFrameLanding -/

/-- **The landing of the last TDN pass**: one pass `(0, 17, -7)` past the last TDN pass of the
chain `k = chainId bay` is the point `rot (-32L-17, 17h+284, 0) k`. -/
theorem tdn_landing (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay)
    (hs : segAt bay idx = .tdn) :
    (legAt n bay idx).place (legAt n bay idx).hi (0, 17, -7) =
      Tile.Construction.Model.Scale.rot (-32 * Lz n - 17, 17 * hz n + 284, 0) (chainId bay) := by
  legcases bay idx h <;>
    simp only [Leg.place, Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.px,
        chainId,
      Tile.Construction.Chain.Footprint.T1, Tile.Construction.Chain.Footprint.T33] <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Tile.Construction.Model.Scale.rot1] <;> ring

/-- The lane cell of edge `(b, e')` at the origin, as a block placement of `b` on side `e'`. -/
theorem laneCell_zero (n : ℕ) (b : Position 2) (e' : Fin 4) :
    Tile.Construction.Intake.Lane.laneCell n (b, e') 0 =
      Tile.Construction.Chain.RetentionHome.place n
          (Tile.Construction.Encoding.GridLayout.slice.embed b) e'.val
        (-32 * Lz n - 17, 17 * hz n + 284, 0) := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate n (b, e')
      (Tile.Construction.Chain.RetentionHome.vec (1, -1, 0))
    (Tile.Checker.TreeStock.pos (-1) 1 0)
  have h0 : Position.translate (Tile.Construction.Chain.RetentionHome.vec (1, -1, 0))
      (Tile.Checker.TreeStock.pos (-1) 1 0) = 0 := by
    funext k; fin_cases k <;> simp [Position.translate, Tile.Construction.Chain.RetentionHome.vec,
      Tile.Checker.TreeStock.pos]
  rw [h0, Tile.Construction.Intake.Lane.laneCell_gate (q := Tile.Checker.TreeStock.pos (-1) 1 0) _ _
      rfl rfl rfl] at h
  rw [h]
  have hp : Tile.Construction.Chain.RetentionHome.place n
      (Tile.Construction.Encoding.GridLayout.slice.embed b) e'.val
        (-32 * Lz n - 17, 17 * hz n + 284, 0) =
      Position.translate (Tile.Construction.Chain.RetentionHome.place n
          (Tile.Construction.Encoding.GridLayout.slice.embed b) e'.val
        (-32 * Lz n - 18, 17 * hz n + 285, 0))
        (Tile.Construction.Chain.RetentionHome.vec (Tile.Construction.Model.Scale.rot (1, -1, 0)
            e'.val)) := by
    have he : ((-32 * Lz n - 17, 17 * hz n + 284, 0) : Tile.Construction.Model.Scale.Pt) =
        (((-32 * Lz n - 18, 17 * hz n + 285, 0) : Tile.Construction.Model.Scale.Pt).1 +
            ((1, -1, 0) : Tile.Construction.Model.Scale.Pt).1,
          ((-32 * Lz n - 18, 17 * hz n + 285, 0) : Tile.Construction.Model.Scale.Pt).2.1 +
              ((1, -1, 0) : Tile.Construction.Model.Scale.Pt).2.1,
          ((-32 * Lz n - 18, 17 * hz n + 285, 0) : Tile.Construction.Model.Scale.Pt).2.2 +
              ((1, -1, 0) : Tile.Construction.Model.Scale.Pt).2.2) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
    rw [he, Tile.Construction.Passes.Out.OutgoingFrames.place_add]
  rw [hp, Tile.Construction.Model.ServiceInstallLayout.gateCell,
      Tile.Construction.Model.ServiceInstallLayout.landing12_eq,
    Tile.Construction.Passes.Out.OutgoingFrames.vec_rot, Nat.mod_eq_of_lt e'.isLt]
  show _ + _ = _ + _
  rw [add_comm]
  rfl

/-- **TdnFrameLanding.** The frame handed on by the last TDN pass of the chain of bay `bay` in
block `b`, side `s`, is the lane frame of the edge `(b, e')`, `e' = (chainId bay + s) % 4`. -/
theorem tdnFrameLanding (n : ℕ) (b : Position 2) (s : ℕ) (bay : Fin 3) {idx : ℕ}
    (h : idx < len bay) (hs : segAt bay idx = .tdn) (e' : Fin 4)
    (he : e'.val = (chainId bay + s) % 4) :
    (Tile.Construction.Passes.Out.OutgoingFrames.legFrame n
        (Tile.Construction.Encoding.GridLayout.slice.embed b) s (legAt n bay idx)
        (legAt n bay idx).hi).shift (Tile.Checker.TreeStock.pos 0 17 (-7)) =
      ⟨Tile.Construction.Intake.Lane.laneCell n (b, e') 0, e'⟩ := by
  have hj := Tile.Construction.Transport.ReceiverGeometry.tdn_leg_j n bay h hs
  refine Tile.Construction.Passes.Out.OutgoingFrames.frame_ext ?_ ?_
  · show (Tile.Construction.Passes.Out.OutgoingFrames.legFrame _ _ _ _ _).place _ = _
    rw [Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place, laneCell_zero]
    have hpt : Tile.Construction.Passes.Out.OutgoingFrames.ptOf
        (Tile.Checker.TreeStock.pos 0 17 (-7)) = (0, 17, -7) := rfl
    rw [hpt, tdn_landing n bay h hs]
    unfold Tile.Construction.Chain.RetentionHome.place
    funext k
    congr 2
    rw [Tile.Construction.Passes.Out.OutgoingFrames.rot_rot,
        Tile.Construction.Passes.Out.OutgoingFrames.rot_mod _ (chainId bay + s),
      Tile.Construction.Passes.Out.OutgoingFrames.rot_mod _ e'.val, he, Nat.mod_mod]
  · apply Fin.ext
    show ((legAt n bay idx).j + s) % 4 = e'.val
    rw [hj, he]

/-- A receiver context on `destination (b, e')`, side `opp e'`, has the lane frame of `(b, e')`
as its first frame. -/
theorem firstFrame_of_edge (c : ReceiverContext code) (b : Position 2) (e' : Fin 4)
    (hr : c.receiver = destination (b, e')) (hs : c.side = opp e') :
    c.firstFrame = ⟨Tile.Construction.Intake.Lane.laneCell code.tiles.length (b, e') 0, e'⟩ := by
  have hin : incoming c.receiver c.side = (b, e') := by
    rw [hr, hs]
    exact Tile.Construction.Model.ServiceInstallLayout.incoming_destination (b, e')
  refine Tile.Construction.Passes.Out.OutgoingFrames.frame_ext ?_ ?_
  · show Tile.Construction.Intake.Lane.laneCell _ (incoming c.receiver c.side) 0 = _
    rw [hin]
  · show c.side + 2 = e'
    rw [hs]
    show e' + 2 + 2 = e'
    fin_cases e' <;> rfl

variable {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **The Q6 handoff frame of `O[ρ,bay]`**: the lane frame of the edge from the sender block
across the chain's exit side `exitSide (cbpFrameIndex ρ.side) bay`. -/
theorem q6_frame {ρ : Root} {bay : Fin 3} {x : Occurrence}
    {w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {p : Bool} {f : NativeFrame}
    (hO : O_at code hcode hseed ρ bay x)
    (target : x.source.handoff x.frame = some (.q6 w p f)) :
    f = ⟨Tile.Construction.Intake.Lane.laneCell code.tiles.length
        (ρ.word.sender, exitSide (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay) 0,
      exitSide (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay⟩ := by
  obtain ⟨-, -, s, hs, idx, i, hidx, -, -, -, hcl⟩ := hO
  obtain ⟨w', pass, p', hsrc, -⟩ := Tile.Construction.Invariant.ReceiverInput.handoff_q6 target
  have hctx : x.source.context = ⟨w', .tdn pass p'⟩ := by rw [hsrc]; rfl
  rw [hctx] at hcl
  obtain ⟨hseg, hfr⟩ := Tile.Construction.Transport.ReceiverGeometry.tdn_at hcl
  have hcl' := hcl
  rw [hseg] at hcl'
  obtain ⟨-, hoff, q, hkind, -⟩ := hcl'
  rw [hsrc] at target
  simp only [SourcePiece.handoff] at target
  split at target
  · simp at target
  · rename_i hpass
    simp only [Option.some.injEq, HandoffTarget.q6.injEq] at target
    obtain ⟨-, -, hf⟩ := target
    have hk : (⟨tdnOff bay + i, hoff⟩ : Fin 12) = pass := by
      have := congrArg RunContext.kind hctx
      simp only at hkind
      cases hkind
      rfl
    have hp11 : pass.val = 11 := by have := pass.isLt; omega
    have hi : ((i : ℕ) : ℤ) = (legAt code.tiles.length bay idx).hi := by
      rw [(tdn_leg code.tiles.length bay hidx hseg).2.1]
      have := congrArg Fin.val hk
      simp only at this
      omega
    have he : (exitSide (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay).val =
        (chainId bay + s) % 4 := by
      rw [exitSide_eq, ← ρ.frame_eq, hs, Nat.add_comm, Nat.add_mod_mod]
    rw [← hf, hfr]
    unfold fr
    rw [hi]
    exact tdnFrameLanding code.tiles.length ρ.word.sender s bay hidx hseg _ he

end Tile.Construction.Intake.DeliveryGeometry

#print axioms Tile.Construction.Intake.DeliveryGeometry.firstFrame_place
#print axioms Tile.Construction.Intake.DeliveryGeometry.head_cube
#print axioms Tile.Construction.Intake.DeliveryGeometry.dest_iff
#print axioms Tile.Construction.Intake.DeliveryGeometry.side_of_dir
#print axioms Tile.Construction.Intake.DeliveryGeometry.bondSide
#print axioms Tile.Construction.Intake.DeliveryGeometry.exitSide_cover
#print axioms Tile.Construction.Intake.DeliveryGeometry.exitSide_injective
#print axioms Tile.Construction.Intake.DeliveryGeometry.tdn_landing
#print axioms Tile.Construction.Intake.DeliveryGeometry.tdnFrameLanding
#print axioms Tile.Construction.Intake.DeliveryGeometry.firstFrame_of_edge
#print axioms Tile.Construction.Intake.DeliveryGeometry.q6_frame
