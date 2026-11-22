/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Dispatch.SamePath
import Tile.Construction.Select.TrunkConsistent
import Tile.Construction.Passes.Fan.HeadConsumer

/-! # Off-trunk dispatch occurrences versus the SELECT/dispatch part of `pre` (AMB-PB, P17 part)

`Tile.Construction.Dispatch.SamePath.dispatch_mem_pre` leaves the dispatch occurrences that the
chosen trunk toward `bay` omits (`OffTrunk`): a FAN head cell after the chosen fork, or the gate of
another bay. Each of them is a move of the delivery toward another bay `b'` (the whole head is
the trunk toward bay `2`; a gate is the trunk toward its own bay). The delivery toward `b'` is
intrinsically consistent (`Tile.Construction.Select.TrunkConsistent.delivery_siteConsistent`), and
it contains every move of the delivery toward `bay` except the chosen gate and the head cells after
`b'`'s fork; those miss the off-trunk cell by the FAN head/gate position facts
(`Tile.Construction.Passes.Fan.HeadConsumer.gatePosition_ne_headPosition`, distinct bay heights).
Hence:

* `dispatch_pre_site`: for every move `a ∈ pre sel bay fork` at the site of a registered
  owner-`x` dispatch occurrence `d`, either the occurrence's move is itself in `pre`, or `d` is
  off-trunk and `a` is a move of the outgoing ARM `armMoves sel.root bay fork`.

What remains of P17 is exactly the comparison of off-trunk FAN cells with the arm.
-/
set_option autoImplicit false
namespace Tile.Construction.Dispatch.OffTrunk
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData NativeFrame)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece CbpExit)
open Tile.Construction.Intake.DeliveryMoves (pieceMoves placed phaseMoves fanMoves trunkMoves
    delivery)
open Tile.Construction.Dispatch.SamePath (OffTrunk move_eq_get fan_mem)
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. Local FAN head and gate facts -/

theorem place_inj (f : NativeFrame) : Function.Injective f.place := by
  intro u v h
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

theorem get_congr {α : Type} {l l' : List α} (h : l = l') (i : Nat) (hi : i < l.length) :
    l[i]'hi = l'[i]'(h ▸ hi) := by
  subst h; rfl

theorem headPoints_length : (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length = 136 := by
    decide +kernel

theorem fanHead_length (root : Root) (live : root.fanFinalState = .done) :
    (pieceMoves (.fanHead root live)).length = (Tile.Construction.Passes.Fan.Route.headPoints
        (-1)).length := by
  simp only
      [pieceMoves, placed, SourcePiece.moves,
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead,
    List.length_map, List.length_finRange]

theorem fanHead_pos (root : Root) (live : root.fanFinalState = .done) (i : Nat)
    (hi : i < (pieceMoves (.fanHead root live)).length) :
    ((pieceMoves (.fanHead root live))[i]).1 =
      root.fanFrame.place (Tile.Construction.Passes.Fan.HeadSegments.headPosition
        ⟨i, lt_of_lt_of_eq hi (fanHead_length root live)⟩) := by
  simp only [pieceMoves, placed, SourcePiece.moves, SourcePiece.frame,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead, List.getElem_map,
        List.getElem_finRange]
  rfl

theorem fanGate_pos (root : Root) (live : root.fanFinalState = .done) (b : Fin 3)
    {m : Tile.Construction.Intake.DeliveryLinks.Move} (hm : m ∈ pieceMoves (.fanGate root live b)) :
    m.1 = root.fanFrame.place (Tile.Construction.Select.Select.pos (-1) 18
        (Tile.Construction.Passes.Fan.Core.bayZ b)) := by
  simp only [pieceMoves, placed, SourcePiece.moves, SourcePiece.frame, List.map_cons,
    List.map_nil, List.mem_singleton] at hm
  subst hm
  rfl

theorem gate_eq (b : Fin 3) :
    Tile.Construction.Select.Select.pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ b) =
      Tile.Construction.Passes.Fan.HeadForkSteps.gatePosition b := by
  rw [Tile.Construction.Passes.Fan.HeadForkSteps.gatePosition_eq]
  fin_cases b <;> decide

theorem gate_ne_head (b : Fin 3) (i : Fin (Tile.Construction.Passes.Fan.Route.headPoints
    (-1)).length) :
    Tile.Construction.Select.Select.pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ b) ≠
      Tile.Construction.Passes.Fan.HeadSegments.headPosition i := by
  rw [gate_eq]
  exact Tile.Construction.Passes.Fan.HeadConsumer.gatePosition_ne_headPosition b i

theorem gate_ne_gate {b b' : Fin 3} (h : b ≠ b') :
    Tile.Construction.Select.Select.pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ b) ≠
      Tile.Construction.Select.Select.pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ b') := by
  rw [gate_eq, gate_eq]
  fin_cases b <;> fin_cases b' <;> first | exact absurd rfl h | decide

/-! ## 2. The delivery toward `bay` against the delivery toward `b'` -/

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

/-- The FAN pieces of a root, with its canonical `done` proof. -/
def headM (root : Root) : List Tile.Construction.Intake.DeliveryLinks.Move :=
  pieceMoves (.fanHead root (Tile.Construction.Transport.BayWord.fanFinalState_done root))

def gateM (root : Root) (bay : Fin 3) : List Tile.Construction.Intake.DeliveryLinks.Move :=
  pieceMoves (.fanGate root (Tile.Construction.Transport.BayWord.fanFinalState_done root) bay)

/-- Everything of the delivery before the FAN head. -/
def commonM (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    List Tile.Construction.Intake.DeliveryLinks.Move :=
  Tile.Construction.Intake.DeliveryMoves.selectContinuation sel ++
    (((List.finRange (sel.root.content.n + 1)).flatMap (phaseMoves sel.root) ++
      (List.finRange 9).flatMap (Tile.Construction.Intake.DeliveryMoves.fupMoves sel.root)) ++
    (((List.finRange sel.root.fanWord.bits.length).flatMap fun c =>
        pieceMoves (.fanStation sel.root c)) ++
      pieceMoves (.fanReset sel.root (Tile.Construction.Transport.BayWord.fanFinalState_done
          sel.root))))

theorem delivery_mem_iff (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3)
    (m : Tile.Construction.Intake.DeliveryLinks.Move) :
    m ∈ delivery sel bay ↔ m ∈ commonM sel ∨
      m ∈ (headM sel.root).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay + 1) ∨
      m ∈ gateM sel.root bay := by
  show m ∈ Tile.Construction.Intake.DeliveryMoves.selectContinuation sel ++
    (((List.finRange (sel.root.content.n + 1)).flatMap (phaseMoves sel.root) ++
      (List.finRange 9).flatMap (Tile.Construction.Intake.DeliveryMoves.fupMoves sel.root)) ++
    (((((List.finRange sel.root.fanWord.bits.length).flatMap fun c =>
        pieceMoves (.fanStation sel.root c)) ++
      pieceMoves (.fanReset sel.root (Tile.Construction.Transport.BayWord.fanFinalState_done
          sel.root))) ++
      (headM sel.root).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay + 1)) ++
      gateM sel.root bay)) ↔ _
  unfold commonM
  simp only [List.mem_append, or_assoc]

theorem head_take_mem (root : Root) (j k : Nat) (hj : j < (headM root).length) (hk : j ≤ k) :
    (headM root)[j] ∈ (headM root).take (k + 1) := by
  have hlt2 : j < ((headM root).take (k + 1)).length := by
    rw [List.length_take]; omega
  have hin := List.getElem_mem hlt2
  rw [List.getElem_take] at hin
  exact hin

/-- Every move of the delivery toward `bay` is a move of the delivery toward `b'`, the chosen
gate, or a head cell strictly after `b'`'s fork. -/
theorem delivery_cases (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay b' : Fin 3)
    {a : Tile.Construction.Intake.DeliveryLinks.Move} (ha : a ∈ delivery sel bay) :
    a ∈ delivery sel b' ∨ a ∈ gateM sel.root bay ∨
      ∃ (j : Nat) (hj : j < (headM sel.root).length),
        Tile.Construction.Passes.Fan.HeadBays.bayForkNat b' < j ∧ a = (headM sel.root)[j] := by
  rcases (delivery_mem_iff sel bay a).mp ha with hc | ht | hg
  · exact Or.inl ((delivery_mem_iff sel b' a).mpr (Or.inl hc))
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    rw [List.length_take] at hj
    have hjl : j < (headM sel.root).length := by omega
    rw [List.getElem_take]
    by_cases hb : j ≤ Tile.Construction.Passes.Fan.HeadBays.bayForkNat b'
    · exact Or.inl ((delivery_mem_iff sel b' _).mpr
        (Or.inr (Or.inl (head_take_mem sel.root j _ hjl hb))))
    · exact Or.inr (Or.inr ⟨j, hjl, by omega, rfl⟩)
  · exact Or.inr (Or.inl hg)

/-! ## 3. The off-trunk occurrence at a `pre` site -/

/-- **Off-trunk dispatch versus `pre`.** At a site of `pre sel bay fork` occupied by a registered
owner-`x` dispatch occurrence `d`, either `d`'s move is in `pre`, or `d` is off-trunk and the
`pre` move at that site belongs to the outgoing arm. -/
theorem dispatch_pre_site (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef)
    {o : cert.history.NonseedOccurrence}
        {d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (hreg : (cert.ancestry.registration o).source = .dispatch d)
    (hsender : d.owner = x) :
    ∀ a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork, a.1 = d.position →
      (d.position, d.tile) ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork ∨
        (OffTrunk bay d ∧ a ∈ Tile.Construction.Arm.Passes.armMoves sel.root bay fork) := by
  intro a ha hpos
  rcases Tile.Construction.Dispatch.SamePath.dispatch_mem_pre cert sel bay fork hreg hsender with
      h | hoff
  · exact Or.inl h
  unfold Tile.Construction.Intake.DeliveryPrefixStock.pre at ha
  rcases List.mem_append.mp ha with hd | harm
  swap
  · exact Or.inr ⟨hoff, harm⟩
  left
  have howner : d.source.root.word.sender = sel.root.word.sender := by
    rw [← Tile.Construction.Dispatch.SamePath.owner_eq, hsender, sel.root_sender]
  obtain ⟨hw, hs, hp, hf⟩ :=
    Tile.Construction.Dispatch.OriginalDispatchProgram.registered_prospective_original_program cert
        sel o d hreg howner
  have hP := Tile.Construction.Dispatch.RootPhysicalFields.physicalProgramEq_of_original _ _ hw hs
      hp hf
  -- the off-trunk move lies in the delivery toward some `b'`, and the common sites agree
  have hfinish : ∀ b' : Fin 3, (d.position, d.tile) ∈ delivery sel b' →
      a ∈ delivery sel b' → (d.position, d.tile) ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre
          sel bay fork := by
    intro b' hdb hab
    have ht := Tile.Construction.Select.TrunkConsistent.delivery_siteConsistent sel b' a hab _ hdb
        hpos
    have hmove : (d.position, d.tile) = a := Prod.ext hpos.symm ht.symm
    rw [hmove]
    exact ha
  have hdone := Tile.Construction.Transport.BayWord.fanFinalState_done sel.root
  rcases hoff with ⟨root, live, hsrc, hi⟩ | ⟨root, live, b, hsrc, hb⟩
  · -- a FAN head cell after the chosen fork: it is on the trunk toward bay 2
    have hroot : root = d.source.root := by rw [hsrc]; rfl
    have hlenEq : pieceMoves (.fanHead root live) = pieceMoves (.fanHead sel.root hdone) := by
      subst hroot
      simp only [pieceMoves, SourcePiece.frame, SourcePiece.moves, hP.fanFrame, hP.fanParity, hs]
    have hiL : d.index.val < (pieceMoves (.fanHead sel.root hdone)).length := by
      have h0 : d.index.val < (pieceMoves d.source).length := by
        simp only [pieceMoves, placed, List.length_map]; exact d.index.isLt
      exact lt_of_lt_of_eq h0
        ((congrArg (fun P => (pieceMoves P).length) hsrc).trans (congrArg List.length hlenEq))
    have hm : (d.position, d.tile) = (pieceMoves (.fanHead sel.root hdone))[d.index.val] := by
      have h0 : d.index.val < (pieceMoves d.source).length := by
        simp only [pieceMoves, placed, List.length_map]; exact d.index.isLt
      have h1 : d.index.val < (pieceMoves (.fanHead root live)).length :=
        lt_of_lt_of_eq h0 (congrArg (fun P => (pieceMoves P).length) hsrc)
      have e1 := move_eq_get d
      have e2 := get_congr (congrArg pieceMoves hsrc) d.index.val h0
      have e3 := get_congr hlenEq d.index.val h1
      exact e1.trans (e2.trans e3)
    have hlen136 := fanHead_length sel.root hdone
    rw [headPoints_length] at hlen136
    have hin2 : (d.position, d.tile) ∈ delivery sel 2 := by
      rw [hm]
      refine (delivery_mem_iff sel 2 _).mpr (Or.inr (Or.inl ?_))
      have hk : d.index.val ≤ Tile.Construction.Passes.Fan.HeadBays.bayForkNat 2 := by
        show d.index.val ≤ 135
        omega
      exact head_take_mem sel.root d.index.val _ hiL hk
    rcases delivery_cases sel bay 2 hd with h2 | hg | ⟨j, hj, hj2, -⟩
    · exact hfinish 2 hin2 h2
    · exfalso
      have h1 := fanGate_pos sel.root hdone bay hg
      have h2 : (d.position, d.tile).1 = sel.root.fanFrame.place
          (Tile.Construction.Passes.Fan.HeadSegments.headPosition
            ⟨d.index.val, lt_of_lt_of_eq hiL (fanHead_length sel.root hdone)⟩) := by
        exact (congrArg Prod.fst hm).trans (fanHead_pos sel.root hdone _ hiL)
      have heq := h1.symm.trans (hpos.trans h2)
      exact gate_ne_head bay _ (place_inj _ heq)
    · exfalso
      have h135 : Tile.Construction.Passes.Fan.HeadBays.bayForkNat 2 = 135 := rfl
      have hl : (headM sel.root).length = 136 := by
        unfold headM; rw [fanHead_length, headPoints_length]
      omega
  · -- another bay's gate: it is on the trunk toward its own bay
    have hroot : root = d.source.root := by rw [hsrc]; rfl
    have hgEq : pieceMoves (.fanGate root live b) = pieceMoves (.fanGate sel.root hdone b) := by
      subst hroot
      simp only [pieceMoves, SourcePiece.frame, SourcePiece.moves, hP.fanFrame, hP.fanParity, hs]
    have hmem : (d.position, d.tile) ∈ pieceMoves (.fanGate sel.root hdone b) := by
      have := Tile.Construction.Dispatch.SamePath.move_mem d
      rw [hsrc, hgEq] at this
      exact this
    have hinb : (d.position, d.tile) ∈ delivery sel b :=
      (delivery_mem_iff sel b _).mpr (Or.inr (Or.inr hmem))
    have hdpos := fanGate_pos sel.root hdone b hmem
    rcases delivery_cases sel bay b hd with h2 | hg | ⟨j, hj, -, hja⟩
    · exact hfinish b hinb h2
    · exfalso
      have h1 := fanGate_pos sel.root hdone bay hg
      have heq := h1.symm.trans (hpos.trans hdpos)
      exact gate_ne_gate (Ne.symm hb) (place_inj _ heq)
    · exfalso
      have h1 := fanHead_pos sel.root hdone j hj
      have heq := hdpos.symm.trans (hpos.symm.trans ((congrArg Prod.fst hja).trans h1))
      exact gate_ne_head b _ (place_inj _ heq)

end
end Tile.Construction.Dispatch.OffTrunk

#print axioms Tile.Construction.Dispatch.OffTrunk.gate_ne_head
#print axioms Tile.Construction.Dispatch.OffTrunk.gate_ne_gate
#print axioms Tile.Construction.Dispatch.OffTrunk.delivery_cases
#print axioms Tile.Construction.Dispatch.OffTrunk.dispatch_pre_site
