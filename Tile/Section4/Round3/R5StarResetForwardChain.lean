/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarProbeForwardChain
import Tile.Section4.Round3.P5TRouteReset
import Tile.Section4.U4.StructuralForkIdentity

/-! # Forward bonds of the structural PROBE reset

The five serial source phases and their forks form the exact installed reset chronology.
The return driver preserves the first-column choice and joins successive columns one pitch
west. Context adapters retain the actual row offsets for both PROBE and reset lists.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarResetForwardChain
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5StarSource R5StarIntakeChain R5StarAdm0 R5StarHistory
open Q6StructuralProbeResetLN (Phase Port points serialTile)
open P5TRouteReset (phaseMove outFace inFace inPort outPort)
open P5TRoutePt (cp nbr_translate toward_nbr)
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

/-- A typed reset parent and child have adjacent cells with equal facing ports. -/
def PortLink (a b : PhysicalMove 3 Port) : Prop :=
  ∃ e : Direction 3, nbr a.1 e = b.1 ∧
    ∃ g : Port, a.2 e = some g ∧ b.2 e.opposite = some g

theorem phase_successor (p : Bool) (ph : Phase) (v : Position 3) (i : Nat)
    (hi : i + 1 < (points ph).length) :
    PortLink (phaseMove p ph v ⟨i, by omega⟩) (phaseMove p ph v ⟨i + 1, hi⟩) := by
  let a : Fin (points ph).length := ⟨i, by omega⟩
  let b : Fin (points ph).length := ⟨i + 1, hi⟩
  have hin : inFace ph b = (outFace ph a).opposite := by
    rw [P5TRouteReset.inFace_eq ph b (by simp only [b]; omega),
      P5TRouteReset.outFace_next ph a hi]
    simp only [a, b, Nat.add_sub_cancel]
  refine ⟨outFace ph a, ?_, .edge p ph i, ?_, ?_⟩
  · change nbr (Position.translate v (cp (points ph)[i])) (outFace ph a) =
      Position.translate v (cp (points ph)[i + 1])
    rw [P5TRoutePt.nbr_translate, P5TRouteReset.outFace_next ph a hi]
    exact congrArg (Position.translate v)
      (toward_nbr _ _ (P5TRouteReset.unit_next ph i hi))
  · change serialTile p ph a (outFace ph a) = some (.edge p ph i)
    rw [P5TRouteReset.serial_out]
    simp only [outPort, a, hi, ↓reduceIte]
  · change serialTile p ph b (outFace ph a).opposite = some (.edge p ph i)
    rw [← hin, P5TRouteReset.serial_in]
    simp only [inPort, b, Nat.add_sub_cancel, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, ↓reduceIte]

/-- All source reset phases are serial, at any translation. -/
theorem phase_chain (p : Bool) (ph : Phase) (v : Position 3) :
    List.IsChain PortLink ((List.finRange (points ph).length).map (phaseMove p ph v)) := by
  refine List.isChain_iff_getElem.mpr fun i hi => ?_
  simp only [List.length_map, List.length_finRange] at hi
  simp only [List.getElem_map, List.getElem_finRange]
  exact phase_successor p ph v i hi

def firstIndex (ph : Phase) : Fin (points ph).length :=
  ⟨0, P5TRouteReset.phase_length_pos ph⟩

def lastIndex (ph : Phase) : Fin (points ph).length :=
  ⟨(points ph).length - 1, by have := P5TRouteReset.phase_length_pos ph; omega⟩

theorem phase_first_face (p : Bool) (ph : Phase) :
    serialTile p ph (firstIndex ph) (inFace ph (firstIndex ph)) =
      some (Q6StructuralProbeResetLN.firstPort p ph) := by
  rw [P5TRouteReset.serial_in]
  rfl

theorem phase_last_face (p : Bool) (ph : Phase) :
    serialTile p ph (lastIndex ph) (Q6StructuralProbeResetLN.finalDirection ph) =
      some (Q6StructuralProbeResetLN.finalPort p ph) := by
  have hn : ¬ (lastIndex ph).val + 1 < (points ph).length := by
    have := P5TRouteReset.phase_length_pos ph
    simp only [lastIndex]
    omega
  rw [← P5TRouteReset.outFace_last ph (lastIndex ph) hn,
    P5TRouteReset.serial_out]
  simp only [outPort, hn, ↓reduceIte]

def forkMove (p first : Bool) : PhysicalMove 3 Port :=
  (if first then Tile.Checker.TreeStock.pos 31 8 5 else Tile.Checker.TreeStock.pos (-1) 8 5,
    Q6StructuralProbeResetLN.forkTile p first)

theorem tail_fork (p : Bool) :
    PortLink (phaseMove p .tail (Tile.Checker.TreeStock.pos 31 0 0) (lastIndex .tail))
      (forkMove p true) := by
  refine ⟨Tile.Checker.TreeStock.xm, ?_, .tailFork p, phase_last_face p .tail, ?_⟩
  · change nbr (Position.translate (Tile.Checker.TreeStock.pos 31 0 0)
      (cp (points .tail)[(lastIndex .tail).val])) Tile.Checker.TreeStock.xm =
        Tile.Checker.TreeStock.pos 31 8 5
    decide
  · simp [forkMove, Q6StructuralProbeResetLN.forkTile, Tile.Checker.TreeStock.xm,
      Tile.Checker.TreeStock.xp, Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp,
      Direction.opposite, AxisSign.opposite]

theorem first_fork_lower (p : Bool) :
    PortLink (forkMove p true)
      (phaseMove p .lowerFirst (Tile.Checker.TreeStock.pos 31 0 0) (firstIndex .lowerFirst)) := by
  refine ⟨Tile.Checker.TreeStock.zm, ?_, .lower p true, ?_, ?_⟩
  · change nbr (Tile.Checker.TreeStock.pos 31 8 5) Tile.Checker.TreeStock.zm =
      Position.translate (Tile.Checker.TreeStock.pos 31 0 0)
        (cp (points .lowerFirst)[(firstIndex .lowerFirst).val])
    decide
  · simp [forkMove, Q6StructuralProbeResetLN.forkTile, Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp]
  · have hf := phase_first_face p .lowerFirst
    have hd : inFace .lowerFirst (firstIndex .lowerFirst) = Tile.Checker.TreeStock.zp := by decide
    rw [hd] at hf
    exact hf

theorem middle_fork_lower (p : Bool) :
    PortLink (forkMove p false)
      (phaseMove p .lowerMiddle (Tile.Checker.TreeStock.pos (-1) 0 0) (firstIndex .lowerMiddle)) := by
  refine ⟨Tile.Checker.TreeStock.zm, ?_, .lower p false, ?_, ?_⟩
  · change nbr (Tile.Checker.TreeStock.pos (-1) 8 5) Tile.Checker.TreeStock.zm =
      Position.translate (Tile.Checker.TreeStock.pos (-1) 0 0)
        (cp (points .lowerMiddle)[(firstIndex .lowerMiddle).val])
    decide
  · simp [forkMove, Q6StructuralProbeResetLN.forkTile, Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp]
  · have hf := phase_first_face p .lowerMiddle
    have hd : inFace .lowerMiddle (firstIndex .lowerMiddle) = Tile.Checker.TreeStock.zp := by decide
    rw [hd] at hf
    exact hf

theorem lower_west (p : Bool) (first : Bool) :
    PortLink
      (phaseMove p (if first then .lowerFirst else .lowerMiddle)
        (Tile.Checker.TreeStock.pos 31 0 0) (lastIndex (if first then .lowerFirst else .lowerMiddle)))
      (phaseMove p .west (Tile.Checker.TreeStock.pos 31 0 0) (firstIndex .west)) := by
  cases first
  all_goals refine ⟨Tile.Checker.TreeStock.xm, ?_, .westIn p, ?_, ?_⟩
  all_goals first
    | (change nbr (Position.translate (Tile.Checker.TreeStock.pos 31 0 0) (cp _))
          Tile.Checker.TreeStock.xm =
        Position.translate (Tile.Checker.TreeStock.pos 31 0 0) (cp _); decide)
    | exact phase_last_face p _
    | (have hf := phase_first_face p .west
       have hd : inFace .west (firstIndex .west) = Tile.Checker.TreeStock.xp := by decide
       rw [hd] at hf
       exact hf)

theorem west_fork (p : Bool) :
    PortLink (phaseMove p .west (Tile.Checker.TreeStock.pos 31 0 0) (lastIndex .west))
      (forkMove p false) := by
  refine ⟨Tile.Checker.TreeStock.xm, ?_, .arrive p, phase_last_face p .west, ?_⟩
  · change nbr (Position.translate (Tile.Checker.TreeStock.pos 31 0 0)
      (cp (points .west)[(lastIndex .west).val])) Tile.Checker.TreeStock.xm =
        Tile.Checker.TreeStock.pos (-1) 8 5
    decide
  · simp [forkMove, Q6StructuralProbeResetLN.forkTile, Tile.Checker.TreeStock.xm,
      Tile.Checker.TreeStock.xp, Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp,
      Direction.opposite, AxisSign.opposite]

theorem fork_head (p : Bool) :
    PortLink (forkMove p false)
      (phaseMove p .head (Tile.Checker.TreeStock.pos (-1) 0 0) (firstIndex .head)) := by
  refine ⟨Tile.Checker.TreeStock.zp, ?_, .upper p, ?_, ?_⟩
  · change nbr (Tile.Checker.TreeStock.pos (-1) 8 5) Tile.Checker.TreeStock.zp =
      Position.translate (Tile.Checker.TreeStock.pos (-1) 0 0)
        (cp (points .head)[(firstIndex .head).val])
    decide
  · simp [forkMove, Q6StructuralProbeResetLN.forkTile, Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp]
  · have hf := phase_first_face p .head
    have hd : inFace .head (firstIndex .head) = Tile.Checker.TreeStock.zm := by decide
    rw [hd] at hf
    exact hf

/-- The installed map preserves a reset port's closed source spelling. -/
theorem installed_face (side : Fin 4) (t : PhysicalTile 3 Port) (e : Direction 3)
    (g : Port) (ht : t e = some g) :
    P5TDrivers.renderS side (GlueLift.liftTile Q6StructuralProbeResetLN.spell t)
      (OwnedFrame.turnJ (side + 2) e) =
        some (FrozenFrames.label (side + 2) (Q6StructuralProbeResetLN.spell g)) := by
  exact P5TOwnFibre.inst_face (side + 2)
    (GlueLift.liftTile Q6StructuralProbeResetLN.spell t) e (Q6StructuralProbeResetLN.spell g)
    (Q6ESourceLabels.resetSpell_shaped g).2
    (by rw [GlueLift.liftTile_apply, ht]; rfl)

theorem finMap_head {α : Type} (n : Nat) (hn : 0 < n) (f : Fin n → α) :
    ((List.finRange n).map f).head? = some (f ⟨0, hn⟩) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by
    simp only [List.length_map, List.length_finRange]
    exact hn)]
  simp only [List.getElem_map, List.getElem_finRange]
  rfl

theorem finMap_last {α : Type} (n : Nat) (hn : 0 < n) (f : Fin n → α) :
    ((List.finRange n).map f).getLast? = some (f ⟨n - 1, by omega⟩) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by
    simp only [List.length_map, List.length_finRange]
    omega)]
  simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
  rfl

theorem join_fin {α : Type} {R : α → α → Prop} (n m : Nat) (hn : 0 < n) (hm : 0 < m)
    (f : Fin n → α) (g : Fin m → α)
    (hf : List.IsChain R ((List.finRange n).map f))
    (hg : List.IsChain R ((List.finRange m).map g))
    (hlink : R (f ⟨n - 1, by omega⟩) (g ⟨0, hm⟩)) :
    List.IsChain R (((List.finRange n).map f) ++ ((List.finRange m).map g)) :=
  R5StarProbeStationChain.chain_join _ _ hf hg (finMap_last n hn f) (finMap_head m hm g) hlink


theorem finRange_one : List.finRange 1 = [0] := rfl

theorem west_length : (points .west).length = 30 :=
  Q6StructuralStitch.reset_path_lengths .west

theorem return_origin (side : Fin 4) (p : Q6serGen.Parity) (k : Nat) :
    (P5TDrivers.returnDriverS side p).origin k =
      PassDriverChain.cellPos (PassDriverChain.col k) := by
  funext a
  rw [PassDriver.Driver.origin_apply]
  fin_cases a <;>
    simp [P5TDrivers.returnDriverS, PassDriverChain.cellPos, PassDriverChain.col,
      Tile.Checker.TreeStock.pos] <;> ring

/-- Offset changes every placed position and preserves the driver chronology. -/
theorem offset_passSchedule {S : System 3 String} (D : PassDriver.Driver 3 String)
    (v : Position 3) (s : D.State) (w : List Bool) :
    (D.offset v).passSchedule S s w =
      (D.passSchedule S s w).map (fun a =>
        ({position := Position.translate v a.position, tile := a.tile} : S.Placement)) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    simp only [PassDriver.Driver.passSchedule, List.map_append]
    change (D.offset v).stationSchedule S s b w.length ++ (D.offset v).passSchedule S (D.step s b) w = _
    rw [ih]
    congr 1
    simp only [PassDriver.Driver.stationSchedule, PassDriver.Driver.offset_placed, List.map_map]
    apply List.map_congr_left
    intro a ha
    rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

def installedMove (c : ReceiverContext code) (v : Position 3)
    (a : PhysicalMove 3 Port) : PhysicalMove 3 String :=
  (c.place (Position.translate v a.1),
    P5TDrivers.renderS c.side (GlueLift.liftTile Q6StructuralProbeResetLN.spell a.2))

/-- A typed reset bond is a real positive bond of the installed receiver schedule. -/
theorem installed_link (c : ReceiverContext code) (v : Position 3)
    {a b : PhysicalMove 3 Port} (h : PortLink a b) :
    Link hcode hseed (installedMove c v a) (installedMove c v b) := by
  obtain ⟨out, hp, g, ha, hb⟩ := h
  have hback : Position.translate out.opposite.step b.1 = a.1 := by
    rw [← hp]
    exact nbr_nbr_opposite a.1 out
  refine ⟨OwnedFrame.turnJ c.turn out.opposite, ?_, ?_⟩
  · change Position.translate _ (c.place (Position.translate v b.1)) =
      c.place (Position.translate v a.1)
    rw [← place_step]
    congr 1
    rw [← hback]
    simp only [Position.translate]
    abel
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨FrozenFrames.label c.turn (Q6StructuralProbeResetLN.spell g), ?_, ?_, strength_pos _⟩
    · exact installed_face c.side b.2 out.opposite g hb
    · rw [← OwnedFrame.turnJ_opp, Direction.opposite_opposite]
      exact installed_face c.side a.2 out g ha

theorem installed_chain (c : ReceiverContext code) (v : Position 3)
    (route : List (PhysicalMove 3 Port)) (hc : List.IsChain PortLink route) :
    List.IsChain (Link hcode hseed) (route.map (installedMove c v)) :=
  (List.isChain_map _).mpr (hc.imp fun _ _ h => installed_link c v h)

theorem phase_installed_chain (c : ReceiverContext code) (v w : Position 3)
    (p : Bool) (ph : Phase) :
    List.IsChain (Link hcode hseed)
      (((List.finRange (points ph).length).map (phaseMove p ph w)).map (installedMove c v)) :=
  installed_chain c v _ (phase_chain p ph w)

def placedSourceMove (c : ReceiverContext code) (v : Position 3)
    (a : PhysicalMove 3 String) : PhysicalMove 3 String :=
  (c.place (Position.translate v a.1), P5TDrivers.renderS c.side a.2)

/-- An exact occurrence-index bridge transports a source phase without changing its list. -/
theorem source_phase_chain (c : ReceiverContext code) (v w : Position 3)
    (p : Bool) (ph : Phase) (n : Nat) (f : Fin n → PhysicalMove 3 String)
    (hlen : (points ph).length = n)
    (hf : ∀ i, f i =
      (Position.translate w (cp ((points ph)[i.val]'(by rw [hlen]; exact i.isLt))),
        GlueLift.liftTile Q6StructuralProbeResetLN.spell
          (serialTile p ph ⟨i.val, by rw [hlen]; exact i.isLt⟩))) :
    List.IsChain (Link hcode hseed)
      (((List.finRange n).map f).map (placedSourceMove c v)) := by
  have he : ((List.finRange n).map f).map (placedSourceMove c v) =
      ((List.finRange (points ph).length).map (phaseMove p ph w)).map (installedMove c v) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, hlen]
    · intro i hi hj
      simp only [List.length_map, List.length_finRange] at hi hj
      simp only [List.getElem_map, List.getElem_finRange]
      rw [hf]
      rfl
  rw [he]
  exact phase_installed_chain c v w p ph

/-- The actual thirteen tail source occurrences form an installed chain. -/
theorem tail_source_chain (c : ReceiverContext code) (v : Position 3) (p : Q6serGen.Parity) :
    List.IsChain (Link hcode hseed)
      (((List.finRange 13).map (ResetTailHead.tailSourceMove p)).map
        (placedSourceMove c v)) :=
  source_phase_chain c v (Tile.Checker.TreeStock.pos 31 0 0)
    (ResetTailHead.parityBit p) .tail 13 (ResetTailHead.tailSourceMove p)
    ResetTailHead.sourceTail_length (fun _ => rfl)

/-- The actual fifty-one head source occurrences form an installed chain. -/
theorem head_source_chain (c : ReceiverContext code) (v : Position 3) (p : Q6serGen.Parity) :
    List.IsChain (Link hcode hseed)
      (((List.finRange 51).map (ResetTailHead.headSourceMove p)).map
        (placedSourceMove c v)) :=
  source_phase_chain c v (Tile.Checker.TreeStock.pos (-1) 0 0)
    (ResetTailHead.parityBit p) .head 51 (ResetTailHead.headSourceMove p)
    ResetTailHead.sourceHead_length (fun _ => rfl)

/-- The actual first lower path forms an installed chain. -/
theorem lower_first_source_chain (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) :
    List.IsChain (Link hcode hseed)
      (((List.finRange 47).map (ResetLowerFirst.sourceMove p)).map
        (placedSourceMove c v)) :=
  source_phase_chain c v (Tile.Checker.TreeStock.pos 31 0 0)
    (ResetLowerFirst.parityBit p) .lowerFirst 47 (ResetLowerFirst.sourceMove p)
    ResetLowerFirst.sourceLowerFirst_length (fun _ => rfl)

/-- The actual middle lower path forms an installed chain. -/
theorem lower_middle_source_chain (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) :
    List.IsChain (Link hcode hseed)
      (((List.finRange 47).map (ResetLowerMiddle.sourceMove p)).map
        (placedSourceMove c v)) :=
  source_phase_chain c v (Tile.Checker.TreeStock.pos 31 0 0)
    (ResetLowerMiddle.parityBit p) .lowerMiddle 47 (ResetLowerMiddle.sourceMove p)
    ResetLowerMiddle.sourceLowerMiddle_length (fun _ => rfl)

/-- The actual thirty west-path occurrences form an installed chain. -/
theorem west_source_chain (c : ReceiverContext code) (v : Position 3) (p : Q6serGen.Parity) :
    List.IsChain (Link hcode hseed)
      (((List.finRange 30).map (ResetWest.sourceMove p)).map
        (placedSourceMove c v)) :=
  source_phase_chain c v (Tile.Checker.TreeStock.pos 31 0 0)
    (ResetWest.parityBit p) .west 30 (ResetWest.sourceMove p)
    (Q6StructuralStitch.reset_path_lengths .west) (fun _ => rfl)

theorem fork_source_eq (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (first : Bool) :
    placedSourceMove c v (ResetTailHead.forkSourceMove p first) =
      installedMove c v (forkMove (ResetTailHead.parityBit p) first) := rfl

theorem tail_fork_installed (c : ReceiverContext code) (v : Position 3) (p : Q6serGen.Parity) :
    Link hcode hseed
      (placedSourceMove c v (ResetTailHead.tailSourceMove p ⟨12, by decide⟩))
      (placedSourceMove c v (ResetTailHead.forkSourceMove p true)) := by
  have he (i : Fin 13) : placedSourceMove c v (ResetTailHead.tailSourceMove p i) =
      installedMove c v (phaseMove (ResetTailHead.parityBit p) .tail
        (Tile.Checker.TreeStock.pos 31 0 0) ⟨i.val, by rw [ResetTailHead.sourceTail_length]; exact i.isLt⟩) := rfl
  rw [he, fork_source_eq]
  have hi : (⟨12, by rw [ResetTailHead.sourceTail_length]; decide⟩ : Fin (points .tail).length) =
      lastIndex .tail := by
    apply Fin.ext
    simp only [lastIndex, ResetTailHead.sourceTail_length]
  rw [hi]
  exact installed_link c v (tail_fork (ResetTailHead.parityBit p))

theorem first_fork_lower_installed (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) :
    Link hcode hseed
      (placedSourceMove c v (ResetTailHead.forkSourceMove p true))
      (placedSourceMove c v (ResetLowerFirst.sourceMove p 0)) := by
  have he (i : Fin 47) : placedSourceMove c v (ResetLowerFirst.sourceMove p i) =
      installedMove c v (phaseMove (ResetLowerFirst.parityBit p) .lowerFirst
        (Tile.Checker.TreeStock.pos 31 0 0) ⟨i.val, by rw [ResetLowerFirst.sourceLowerFirst_length]; exact i.isLt⟩) := rfl
  rw [he, fork_source_eq]
  exact installed_link c v (first_fork_lower (ResetTailHead.parityBit p))

theorem lower_west_installed (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (first : Bool) :
    Link hcode hseed
      (placedSourceMove c v (if first then ResetLowerFirst.sourceMove p ⟨46, by decide⟩
        else ResetLowerMiddle.sourceMove p ⟨46, by decide⟩))
      (placedSourceMove c v (ResetWest.sourceMove p 0)) := by
  cases first
  · have hl (i : Fin 47) : placedSourceMove c v (ResetLowerMiddle.sourceMove p i) =
        installedMove c v (phaseMove (ResetLowerMiddle.parityBit p) .lowerMiddle
          (Tile.Checker.TreeStock.pos 31 0 0) ⟨i.val, by rw [ResetLowerMiddle.sourceLowerMiddle_length]; exact i.isLt⟩) := rfl
    have hw (i : Fin 30) : placedSourceMove c v (ResetWest.sourceMove p i) =
        installedMove c v (phaseMove (ResetWest.parityBit p) .west
          (Tile.Checker.TreeStock.pos 31 0 0) ⟨i.val, by rw [west_length]; exact i.isLt⟩) := rfl
    simp only [Bool.false_eq_true, if_false]
    rw [hl, hw]
    have hi : (⟨46, by rw [ResetLowerMiddle.sourceLowerMiddle_length]; decide⟩ : Fin (points .lowerMiddle).length) =
        lastIndex .lowerMiddle := by
      apply Fin.ext
      simp only [lastIndex, ResetLowerMiddle.sourceLowerMiddle_length]
    rw [hi]
    exact installed_link c v (lower_west (ResetLowerMiddle.parityBit p) false)
  · have hl (i : Fin 47) : placedSourceMove c v (ResetLowerFirst.sourceMove p i) =
        installedMove c v (phaseMove (ResetLowerFirst.parityBit p) .lowerFirst
          (Tile.Checker.TreeStock.pos 31 0 0) ⟨i.val, by rw [ResetLowerFirst.sourceLowerFirst_length]; exact i.isLt⟩) := rfl
    have hw (i : Fin 30) : placedSourceMove c v (ResetWest.sourceMove p i) =
        installedMove c v (phaseMove (ResetWest.parityBit p) .west
          (Tile.Checker.TreeStock.pos 31 0 0) ⟨i.val, by rw [west_length]; exact i.isLt⟩) := rfl
    simp only [if_true]
    rw [hl, hw]
    have hi : (⟨46, by rw [ResetLowerFirst.sourceLowerFirst_length]; decide⟩ : Fin (points .lowerFirst).length) =
        lastIndex .lowerFirst := by
      apply Fin.ext
      simp only [lastIndex, ResetLowerFirst.sourceLowerFirst_length]
    rw [hi]
    exact installed_link c v (lower_west (ResetLowerFirst.parityBit p) true)

theorem west_fork_installed (c : ReceiverContext code) (v : Position 3) (p : Q6serGen.Parity) :
    Link hcode hseed
      (placedSourceMove c v (ResetWest.sourceMove p ⟨29, by decide⟩))
      (placedSourceMove c v (ResetTailHead.forkSourceMove p false)) := by
  have he (i : Fin 30) : placedSourceMove c v (ResetWest.sourceMove p i) =
      installedMove c v (phaseMove (ResetWest.parityBit p) .west
        (Tile.Checker.TreeStock.pos 31 0 0) ⟨i.val, by rw [west_length]; exact i.isLt⟩) := rfl
  rw [he, fork_source_eq]
  have hi : (⟨29, by decide⟩ : Fin (points .west).length) = lastIndex .west := by
    apply Fin.ext
    rfl
  rw [hi]
  exact installed_link c v (west_fork (ResetWest.parityBit p))

theorem fork_head_installed (c : ReceiverContext code) (v : Position 3) (p : Q6serGen.Parity) :
    Link hcode hseed
      (placedSourceMove c v (ResetTailHead.forkSourceMove p false))
      (placedSourceMove c v (ResetTailHead.headSourceMove p 0)) := by
  have he (i : Fin 51) : placedSourceMove c v (ResetTailHead.headSourceMove p i) =
      installedMove c v (phaseMove (ResetTailHead.parityBit p) .head
        (Tile.Checker.TreeStock.pos (-1) 0 0) ⟨i.val, by rw [ResetTailHead.sourceHead_length]; exact i.isLt⟩) := rfl
  rw [he, fork_source_eq]
  exact installed_link c v (fork_head (ResetTailHead.parityBit p))

theorem middle_fork_lower_installed (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) :
    Link hcode hseed
      (placedSourceMove c v (ResetTailHead.forkSourceMove p false))
      (placedSourceMove c (Position.translate v (Tile.Checker.TreeStock.pos (-32) 0 0))
        (ResetLowerMiddle.sourceMove p 0)) := by
  have he (i : Fin 47) :
      placedSourceMove c (Position.translate v (Tile.Checker.TreeStock.pos (-32) 0 0))
        (ResetLowerMiddle.sourceMove p i) =
      installedMove c v (phaseMove (ResetLowerMiddle.parityBit p) .lowerMiddle
        (Tile.Checker.TreeStock.pos (-1) 0 0)
        ⟨i.val, by rw [ResetLowerMiddle.sourceLowerMiddle_length]; exact i.isLt⟩) := by
    apply Prod.ext
    · change c.place (Position.translate (Position.translate v (Tile.Checker.TreeStock.pos (-32) 0 0))
          (Position.translate (Tile.Checker.TreeStock.pos 31 0 0) (cp _))) =
        c.place (Position.translate v (Position.translate (Tile.Checker.TreeStock.pos (-1) 0 0) (cp _)))
      congr 1
      funext a
      fin_cases a <;> simp only [Position.translate, Pi.add_apply, Tile.Checker.TreeStock.pos,
        ResetLowerMiddle.lowerMiddleIndex, Fin.val_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> norm_num <;> ring
    · rfl
  rw [he, fork_source_eq]
  exact installed_link c v (middle_fork_lower (ResetTailHead.parityBit p))

/-- The exact installed tail includes its first fork. -/
theorem tail_installed_chain (c : ReceiverContext code) (v : Position 3) (p : Q6serGen.Parity) :
    List.IsChain (Link hcode hseed) ((P5TDrivers.tailMovesS c.side p).map fun a =>
      (c.place (Position.translate v a.1), a.2)) := by
  have hf := tail_source_chain (hcode := hcode) (hseed := hseed) c v p
  rw [List.map_map] at hf
  have h := join_fin 13 1 (by decide) (by decide)
    (fun i => placedSourceMove c v (ResetTailHead.tailSourceMove p i))
    (fun _ => placedSourceMove c v (ResetTailHead.forkSourceMove p true))
    hf (List.isChain_singleton _) (tail_fork_installed c v p)
  simpa only [P5TDrivers.tailMovesS, List.map_append, List.map_map, List.map_cons,
    List.map_nil, finRange_one, Function.comp_def, P5TDrivers.renderMove,
    placedSourceMove] using h

/-- One exact installed reset column: lower phase, west phase, and middle fork. -/
theorem column_installed_chain (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (first : Bool) :
    List.IsChain (Link hcode hseed) ((P5TDrivers.colS c.side p first).map fun a =>
      (c.place (Position.translate v a.1), a.2)) := by
  let lower : Fin 47 → PhysicalMove 3 String := fun i =>
    if first then ResetLowerFirst.sourceMove p i else ResetLowerMiddle.sourceMove p i
  have hl : List.IsChain (Link hcode hseed)
      ((List.finRange 47).map fun i => placedSourceMove c v (lower i)) := by
    cases first
    · simpa only [lower, Bool.false_eq_true, if_false, List.map_map, Function.comp_def] using
        lower_middle_source_chain (hcode := hcode) (hseed := hseed) c v p
    · simpa only [lower, if_true, List.map_map, Function.comp_def] using
        lower_first_source_chain (hcode := hcode) (hseed := hseed) c v p
  have hw := west_source_chain (hcode := hcode) (hseed := hseed) c v p
  rw [List.map_map] at hw
  have hwest := join_fin 30 1 (by decide) (by decide)
    (fun i => placedSourceMove c v (ResetWest.sourceMove p i))
    (fun _ => placedSourceMove c v (ResetTailHead.forkSourceMove p false))
    hw (List.isChain_singleton _) (west_fork_installed c v p)
  simp only [finRange_one, List.map_cons, List.map_nil] at hwest
  have hhead : (((List.finRange 30).map fun i =>
      placedSourceMove c v (ResetWest.sourceMove p i)) ++
      [placedSourceMove c v (ResetTailHead.forkSourceMove p false)]).head? =
        some (placedSourceMove c v (ResetWest.sourceMove p 0)) := by
    rw [List.head?_append, finMap_head 30 (by decide)]
    rfl
  have hall := R5StarProbeStationChain.chain_join
    (placedSourceMove c v (lower ⟨46, by decide⟩))
    (placedSourceMove c v (ResetWest.sourceMove p 0)) hl hwest
    (finMap_last 47 (by decide) _) hhead (lower_west_installed c v p first)
  cases first <;>
    simpa only [P5TDrivers.colS, lower, Bool.false_eq_true, if_false, if_true,
      List.map_append, List.map_map, List.map_cons, List.map_nil, finRange_one,
      Function.comp_def, P5TDrivers.renderMove, placedSourceMove, List.append_assoc] using hall

def laneMove (c : ReceiverContext code) (v : Position 3) (a : PhysicalMove 3 String) :
    PhysicalMove 3 String := (c.place (Position.translate v a.1), a.2)

def lanePlacement (c : ReceiverContext code) (v : Position 3)
    (a : (simulator code hcode hseed).Placement) : PhysicalMove 3 String :=
  (c.place (Position.translate v a.position), a.tile)

theorem tail_last (c : ReceiverContext code) (v : Position 3) (p : Q6serGen.Parity) :
    ((P5TDrivers.tailMovesS c.side p).map (laneMove c v)).getLast? =
      some (placedSourceMove c v (ResetTailHead.forkSourceMove p true)) := by
  simp only [P5TDrivers.tailMovesS, List.map_append, List.map_map, List.map_cons,
    List.map_nil, List.getLast?_append, List.getLast?_singleton, Option.some_or]
  rfl

theorem column_last (c : ReceiverContext code) (v : Position 3) (p : Q6serGen.Parity)
    (first : Bool) :
    ((P5TDrivers.colS c.side p first).map (laneMove c v)).getLast? =
      some (placedSourceMove c v (ResetTailHead.forkSourceMove p false)) := by
  simp only [P5TDrivers.colS, List.map_append, List.map_map, List.map_cons,
    List.map_nil, List.getLast?_append, List.getLast?_singleton, Option.some_or]
  rfl

theorem column_head (c : ReceiverContext code) (v : Position 3) (p : Q6serGen.Parity)
    (first : Bool) :
    ((P5TDrivers.colS c.side p first).map (laneMove c v)).head? =
      some (laneMove c v (P5TDrivers.colFirstS c.side p first)) := by
  cases first <;>
    simp only [P5TDrivers.colS, Bool.false_eq_true, if_false, if_true,
      List.map_append, List.map_map]
  all_goals rw [List.head?_append, List.head?_append, finMap_head 47 (by decide)]
  all_goals rfl

theorem return_station_eq (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (first b : Bool) (k : Nat) :
    (((P5TDrivers.returnDriverS c.side p).stationSchedule
      (simulator code hcode hseed) first b k).map (lanePlacement c v)) =
      (P5TDrivers.colS c.side p first).map
        (laneMove c (Position.translate v ((P5TDrivers.returnDriverS c.side p).origin k))) := by
  simp only [PassDriver.Driver.stationSchedule, PassDriver.Driver.placed, List.map_map]
  apply List.map_congr_left
  intro a ha
  apply Prod.ext
  · change c.place (Position.translate v (Position.translate
        (((P5TDrivers.returnDriverS c.side p).origin k)) a.1)) =
      c.place (Position.translate (Position.translate v
        ((P5TDrivers.returnDriverS c.side p).origin k)) a.1)
    congr 1
    simp only [Position.translate]
    abel
  · rfl


theorem return_offset_map (c : ReceiverContext code) (v offset : Position 3)
    (p : Q6serGen.Parity) (first : Bool) (w : List Bool) :
    (((P5TDrivers.returnDriverS c.side p).offset offset).passSchedule
      (simulator code hcode hseed) first w).map (lanePlacement c v) =
    ((P5TDrivers.returnDriverS c.side p).passSchedule
      (simulator code hcode hseed) first w).map (lanePlacement c (Position.translate v offset)) := by
  rw [offset_passSchedule (S := simulator code hcode hseed)
    (P5TDrivers.returnDriverS c.side p) offset first w, List.map_map]
  apply List.map_congr_left
  intro a ha
  apply Prod.ext
  · change c.place (Position.translate v (Position.translate offset a.position)) =
      c.place (Position.translate (Position.translate v offset) a.position)
    congr 1
    simp only [Position.translate]
    abel
  · rfl

/-- Consecutive return columns use the middle lower path one pitch west. -/
theorem return_seam (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (k : Nat) :
    Link hcode hseed
      (placedSourceMove c (Position.translate v ((P5TDrivers.returnDriverS c.side p).origin (k + 1)))
        (ResetTailHead.forkSourceMove p false))
      (laneMove c (Position.translate v ((P5TDrivers.returnDriverS c.side p).origin k))
        (P5TDrivers.colFirstS c.side p false)) := by
  have hpos : Position.translate
      (Position.translate v ((P5TDrivers.returnDriverS c.side p).origin (k + 1)))
      (Tile.Checker.TreeStock.pos (-32) 0 0) =
      Position.translate v ((P5TDrivers.returnDriverS c.side p).origin k) := by
    rw [PassDriver.Driver.origin_succ]
    change Position.translate (Position.translate v
      (Position.translate (Tile.Checker.TreeStock.pos 32 0 0)
        ((P5TDrivers.returnDriverS c.side p).origin k)))
      (Tile.Checker.TreeStock.pos (-32) 0 0) = _
    funext a
    fin_cases a <;> dsimp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega
  have h := middle_fork_lower_installed (hcode := hcode) (hseed := hseed) c
    (Position.translate v ((P5TDrivers.returnDriverS c.side p).origin (k + 1))) p
  rw [hpos] at h
  exact h

theorem return_pass_cons (c : ReceiverContext code) (p : Q6serGen.Parity)
    (first b : Bool) (w : List Bool) :
    (P5TDrivers.returnDriverS c.side p).passSchedule (simulator code hcode hseed) first (b :: w) =
      (P5TDrivers.returnDriverS c.side p).stationSchedule
        (simulator code hcode hseed) first b w.length ++
      (P5TDrivers.returnDriverS c.side p).passSchedule (simulator code hcode hseed) false w := rfl

theorem return_pass_nil (c : ReceiverContext code) (p : Q6serGen.Parity) (first : Bool) :
    (P5TDrivers.returnDriverS c.side p).passSchedule (simulator code hcode hseed) first [] = [] := rfl

/-- The exact first move of any nonempty return-driver pass. -/
theorem return_pass_head (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (first b : Bool) (w : List Bool) :
    (((P5TDrivers.returnDriverS c.side p).passSchedule
      (simulator code hcode hseed) first (b :: w)).map (lanePlacement c v)).head? =
      some (laneMove c (Position.translate v ((P5TDrivers.returnDriverS c.side p).origin w.length))
        (P5TDrivers.colFirstS c.side p first)) := by
  simp only [return_pass_cons, List.map_append, return_station_eq,
    List.head?_append, column_head, Option.some_or]

/-- The last move of every nonempty return pass is its westmost middle fork. -/
theorem return_pass_last (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (first b : Bool) (w : List Bool) :
    (((P5TDrivers.returnDriverS c.side p).passSchedule
      (simulator code hcode hseed) first (b :: w)).map (lanePlacement c v)).getLast? =
      some (placedSourceMove c v (ResetTailHead.forkSourceMove p false)) := by
  induction w generalizing first b with
  | nil =>
    simp only [return_pass_cons, return_pass_nil, List.map_append, List.map_nil, List.length_nil,
      List.append_nil, return_station_eq, column_last, PassDriver.Driver.origin_zero,
      PassDriver.translate_zero]
    congr 2
    funext a
    simp [Position.translate]
  | cons b' w ih =>
    rw [return_pass_cons, List.map_append, List.getLast?_append, ih]
    rfl

/-- Every actual return-driver pass is serial, including all intercolumn seams. -/
theorem return_pass_chain (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (first : Bool) (w : List Bool) :
    List.IsChain (Link hcode hseed)
      (((P5TDrivers.returnDriverS c.side p).passSchedule
        (simulator code hcode hseed) first w).map (lanePlacement c v)) := by
  induction w generalizing first with
  | nil => exact List.isChain_nil
  | cons b w ih =>
    rw [return_pass_cons, List.map_append, return_station_eq]
    have hc := column_installed_chain (hcode := hcode) (hseed := hseed) c
      (Position.translate v ((P5TDrivers.returnDriverS c.side p).origin w.length)) p first
    cases w with
    | nil =>
      rw [return_pass_nil, List.map_nil, List.append_nil]
      exact hc
    | cons b' w =>
      exact R5StarProbeStationChain.chain_join _ _ hc (ih false)
        (column_last c _ p first) (return_pass_head c v p false b' w)
        (return_seam c v p w.length)


def resetPass (c : ReceiverContext code) (v : Position 3) (p : Q6serGen.Parity) (n : Nat) :
    List (PhysicalMove 3 String) :=
  ((P5TDrivers.resetDriverS c.side p n).passSchedule
    (simulator code hcode hseed) true (PassDriverProbeReset.resetWord n)).map (lanePlacement c v)

theorem reset_pass_chain (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (n : Nat) : List.IsChain (Link hcode hseed) (resetPass (hcode := hcode) (hseed := hseed) c v p n) := by
  unfold resetPass P5TDrivers.resetDriverS
  rw [return_offset_map]
  exact return_pass_chain c _ p true _

theorem reset_first_origin (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (n : Nat) :
    Position.translate (Position.translate v (PassDriverChain.cellPos (PassDriverChain.col (-(n : Int)))))
      ((P5TDrivers.returnDriverS c.side p).origin n) = v := by
  rw [return_origin]
  funext a
  fin_cases a <;> dsimp [Position.translate, PassDriverChain.cellPos, PassDriverChain.col,
    Tile.Checker.TreeStock.pos] <;> ring

theorem reset_pass_head (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (n : Nat) :
    (resetPass (hcode := hcode) (hseed := hseed) c v p n).head? =
      some (placedSourceMove c v (ResetLowerFirst.sourceMove p 0)) := by
  unfold resetPass P5TDrivers.resetDriverS
  rw [return_offset_map]
  simp only [PassDriverProbeReset.resetWord, List.replicate_succ, return_pass_head,
    List.length_replicate, reset_first_origin]
  rfl

theorem reset_pass_last (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (n : Nat) :
    (resetPass (hcode := hcode) (hseed := hseed) c v p n).getLast? =
      some (placedSourceMove c (Position.translate v
        (PassDriverChain.cellPos (PassDriverChain.col (-(n : Int)))))
          (ResetTailHead.forkSourceMove p false)) := by
  unfold resetPass P5TDrivers.resetDriverS
  rw [return_offset_map]
  simp only [PassDriverProbeReset.resetWord, List.replicate_succ, return_pass_last]

theorem head_map_eq (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (n : Nat) :
    (P5TDrivers.headMovesS c.side p n).map (laneMove c v) =
      (List.finRange 51).map (fun i => placedSourceMove c
        (Position.translate v (PassDriverChain.cellPos (PassDriverChain.col (-(n : Int)))))
          (ResetTailHead.headSourceMove p i)) := by
  simp only [P5TDrivers.headMovesS, List.map_map]
  apply List.map_congr_left
  intro i hi
  apply Prod.ext
  · change c.place (Position.translate v (Position.translate _ _)) =
      c.place (Position.translate (Position.translate v _) _)
    congr 1
    simp only [Position.translate]
    abel
  · rfl

/-- The full installed reset is one chain: tail, all return columns, then head. -/
theorem reset_installed_chain (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (n : Nat) :
    List.IsChain (Link hcode hseed)
      ((P5TDrivers.resetScheduleS (simulator code hcode hseed) c.side p n).map
        (lanePlacement c v)) := by
  have ht := tail_installed_chain (hcode := hcode) (hseed := hseed) c v p
  change List.IsChain (Link hcode hseed) ((P5TDrivers.tailMovesS c.side p).map (laneMove c v)) at ht
  have hp := reset_pass_chain (hcode := hcode) (hseed := hseed) c v p n
  have htp := R5StarProbeStationChain.chain_join _ _ ht hp (tail_last c v p)
    (reset_pass_head c v p n) (first_fork_lower_installed c v p)
  have hh := head_source_chain (hcode := hcode) (hseed := hseed) c
    (Position.translate v (PassDriverChain.cellPos (PassDriverChain.col (-(n : Int))))) p
  have hlast : (((P5TDrivers.tailMovesS c.side p).map (laneMove c v)) ++
      resetPass (hcode := hcode) (hseed := hseed) c v p n).getLast? =
      some (placedSourceMove c (Position.translate v
        (PassDriverChain.cellPos (PassDriverChain.col (-(n : Int)))))
          (ResetTailHead.forkSourceMove p false)) := by
    rw [List.getLast?_append, reset_pass_last]
    rfl
  simp only [List.map_map, Function.comp_def] at hh
  have hall := R5StarProbeStationChain.chain_join _ _ htp hh hlast
    (finMap_head 51 (by decide) _) (fork_head_installed c _ p)
  simp only [P5TDrivers.resetScheduleS, List.map_append]
  change List.IsChain (Link hcode hseed)
    ((P5TDrivers.tailMovesS c.side p).map (laneMove c v) ++
      resetPass (hcode := hcode) (hseed := hseed) c v p n ++
      (P5TDrivers.headMovesS c.side p n).map (laneMove c v))
  rw [head_map_eq]
  simpa only [List.append_assoc] using hall



/-- The context reset list uses the same installed full reset, at its actual row offset. -/
theorem context_reset_chain (c : ReceiverContext code) (row : Fin c.height) :
    List.IsChain (Link hcode hseed) (c.resetMoves hcode hseed row) := by
  unfold ReceiverContext.resetMoves P5TDrivers.resetScheduleAtS
  simp only [List.map_map]
  exact reset_installed_chain c (ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val)
    (ProbeRowFrame.rowParity row.val) (ProbeRowFrame.probeTail c.fields.ds row.val).length

/-- The context PROBE list retains its installed row offset and current state transition. -/
theorem context_probe_chain (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    List.IsChain (Link hcode hseed) (c.probeMoves hcode hseed row) := by
  unfold ReceiverContext.probeMoves P5TDrivers.rowDriverS
  rw [offset_passSchedule (S := simulator code hcode hseed)
    (P5TDrivers.probeDriverS c.side (ProbeRowFrame.rowParity row.val))
    (ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val) .head (c.probeWord row.val), List.map_map]
  exact R5StarProbeForwardChain.probe_pass_chain c
    (ProbeRowFrame.rowOffset c.C c.M c.fields.ds row.val)
    (ProbeRowFrame.rowParity row.val) .head (c.probeWord row.val)

theorem reset_schedule_head (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (n : Nat) :
    ((P5TDrivers.resetScheduleS (simulator code hcode hseed) c.side p n).map
      (lanePlacement c v)).head? =
      some (placedSourceMove c v (ResetTailHead.tailSourceMove p 0)) := by
  simp only [P5TDrivers.resetScheduleS, List.map_append, List.head?_append]
  have hh : (((P5TDrivers.tailMovesS c.side p).map (Move.toPlacement
      (simulator code hcode hseed))).map (lanePlacement c v)).head? =
      some (placedSourceMove c v (ResetTailHead.tailSourceMove p 0)) := by
    simp only [P5TDrivers.tailMovesS, List.map_append, List.map_map, List.head?_append]
    rw [finMap_head 13 (by decide)]
    rfl
  rw [hh]
  rfl

theorem reset_schedule_last (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (n : Nat) :
    ((P5TDrivers.resetScheduleS (simulator code hcode hseed) c.side p n).map
      (lanePlacement c v)).getLast? =
      some (placedSourceMove c (Position.translate v
        (PassDriverChain.cellPos (PassDriverChain.col (-(n : Int)))))
          (ResetTailHead.headSourceMove p (Fin.last 50))) := by
  simp only [P5TDrivers.resetScheduleS, List.map_append, List.getLast?_append]
  have hh : (((P5TDrivers.headMovesS c.side p n).map (Move.toPlacement
      (simulator code hcode hseed))).map (lanePlacement c v)).getLast? =
      some (placedSourceMove c (Position.translate v
        (PassDriverChain.cellPos (PassDriverChain.col (-(n : Int)))))
          (ResetTailHead.headSourceMove p (Fin.last 50))) := by
    change ((P5TDrivers.headMovesS c.side p n).map (laneMove c v)).getLast? = _
    rw [head_map_eq, finMap_last 51 (by decide)]
    rfl
  rw [hh]
  rfl

#print axioms phase_chain
#print axioms tail_fork
#print axioms first_fork_lower
#print axioms middle_fork_lower
#print axioms lower_west
#print axioms west_fork
#print axioms fork_head
#print axioms installed_chain
#print axioms phase_installed_chain
#print axioms tail_source_chain
#print axioms head_source_chain
#print axioms lower_first_source_chain
#print axioms lower_middle_source_chain
#print axioms west_source_chain
#print axioms tail_installed_chain
#print axioms column_installed_chain
#print axioms return_station_eq
#print axioms return_pass_chain
#print axioms reset_installed_chain
#print axioms context_reset_chain
#print axioms context_probe_chain
#print axioms reset_schedule_head
#print axioms reset_schedule_last

end
end Tile.Section4.Round3.R5StarResetForwardChain

namespace Tile.Section4.Round3.R5StarProbeResetSeams

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open R5StarSource R5StarIntakeChain P5TDrivers

noncomputable section

variable {code : CanonicalTargetCode 2}
  {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! 1. Genuine continue completion -> actual first reset-tail tile. -/

private theorem tail_parent_step (v : Position 3) :
    Position.translate ym.step (v + pos 31 2 0) =
      v + pos 31 1 0 := by
  funext i
  fin_cases i
  · change (0 : Int) + (v 0 + 31) = v 0 + 31
    omega
  · change (-1 : Int) + (v 1 + 2) = v 1 + 1
    omega
  · change (0 : Int) + (v 2 + 0) = v 2 + 0
    omega

private theorem continue_spell (p : Q6serGen.Parity) :
    Q6StructuralProbeResetLN.spell (.continueIn (bitOf p)) =
      Q6StructuralProbeReader.labelSpell
        (.resetStart (bitOf p) .continueKey) := by
  cases p <;> rfl

private theorem tail0_input (p : Q6serGen.Parity) :
    Q6StructuralProbeResetLN.typedFaces
      (ResetTailHead.tailRole p 0) ym =
        some (.continueIn (bitOf p)) := by
  rfl

private theorem fork_continue_output (p : Q6serGen.Parity)
    (s : Q6StructuralProbeState.State) (b : Bool)
    (hq : (Q6StructuralProbeState.step s b).2 = .done false) :
    Q6StructuralProbeStation.forkTile (bitOf p) s b yp =
      some (.resetStart (bitOf p) .continueKey) := by
  simp [Q6StructuralProbeStation.forkTile, hq,
    Q6StructuralProbeStation.resetKey, xm, zp, yp]

theorem done_false_to_tail (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (s : Q6StructuralProbeState.State) (b : Bool)
    (hq : (Q6StructuralProbeState.step s b).2 = .done false) :
    Link hcode hseed
      (c.place (v + pos 31 1 0),
        stationTileS c.side
          (Q6StructuralProbeStation.forkTile (bitOf p) s b))
      (c.place (v + pos 31 2 0),
        renderS c.side
          (ResetTailHead.tailSourceMove p 0).2) := by
  refine ⟨OwnedFrame.turnJ c.turn ym, ?_, ?_⟩
  · change Position.translate _ (c.place (v + pos 31 2 0)) = _
    rw [← place_step, tail_parent_step]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨FrozenFrames.label (c.side + 2)
      (Q6StructuralProbeResetLN.spell (.continueIn (bitOf p))),
      ?_, ?_, strength_pos _⟩
    · change renderS c.side
        (GlueLift.liftTile Q6StructuralProbeResetLN.spell
          (Q6StructuralProbeResetLN.typedFaces
            (ResetTailHead.tailRole p 0)))
        (OwnedFrame.turnJ (c.side + 2) ym) = _
      exact R5StarResetForwardChain.installed_face c.side _ ym
        (.continueIn (bitOf p)) (tail0_input p)
    · change stationTileS c.side
        (Q6StructuralProbeStation.forkTile (bitOf p) s b)
        (OwnedFrame.turnJ (c.side + 2) ym).opposite = _
      rw [← OwnedFrame.turnJ_opp]
      change stationTileS c.side
        (Q6StructuralProbeStation.forkTile (bitOf p) s b)
        (OwnedFrame.turnJ (c.side + 2) yp) = _
      rw [continue_spell]
      exact R5StarProbeForwardChain.stationTile_face c.side _ yp
        (.resetStart (bitOf p) .continueKey)
        (fork_continue_output p s b hq)
        (by intro q he; cases he)

/-! 2. Genuine terminal completion -> installed seam fork -> actual apex. -/

theorem terminal_station_eq_seamFork
    (side : Fin 4) (p : Q6serGen.Parity)
    (s : Q6StructuralProbeState.State) (b : Bool)
    (hq : (Q6StructuralProbeState.step s b).2 = .done true) :
    stationTileS side
      (Q6StructuralProbeStation.forkTile (bitOf p) s b) =
        P5SeamRepair.seamFork (side + 2) (bitOf p) := by
  have hd :=
    (Z10BStructuralProbeSemantics.terminalFork_finalFork_iff
      (bitOf p) s b).mpr hq
  unfold stationTileS renderS
  rw [Z10BStructuralProbe.repair, if_pos hd,
    P5StructuralForkIdentity.terminal_fork_physical _ _ _ hq]
  exact P5SeamRepair.seamRepairAll_oldFork (side + 2) (bitOf p)

theorem done_true_to_apex (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) (s : Q6StructuralProbeState.State) (b : Bool)
    (hq : (Q6StructuralProbeState.step s b).2 = .done true) :
    Link hcode hseed
      (c.place (v + pos 31 1 0),
        stationTileS c.side
          (Q6StructuralProbeStation.forkTile (bitOf p) s b))
      (c.place (v + pos 31 2 0),
        R5IntakeTailConcrete.apexTile c.side (bitOf p) 0) := by
  have he :
      (P5ForkReplacementDesign.outputDir (c.side + 2)).opposite =
        OwnedFrame.turnJ c.turn ym := by
    change (OwnedFrame.turnJ (c.side + 2) yp).opposite =
      OwnedFrame.turnJ (c.side + 2) ym
    exact (OwnedFrame.turnJ_opp (c.side + 2) yp).symm
  obtain ⟨hfork, hapex⟩ :=
    P5SeamRepair.seamFork_bonds_apexHead c.side (bitOf p)
  refine ⟨(P5ForkReplacementDesign.outputDir (c.side + 2)).opposite,
    ?_, ?_⟩
  · change Position.translate
      (P5ForkReplacementDesign.outputDir (c.side + 2)).opposite.step
      (c.place (v + pos 31 2 0)) = c.place (v + pos 31 1 0)
    rw [he, ← place_step, tail_parent_step]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨P5ForkReplacementDesign.seamLabel c.side (bitOf p),
      ?_, ?_, strength_pos _⟩
    · exact hapex
    · rw [Direction.opposite_opposite,
        terminal_station_eq_seamFork c.side p s b hq]
      exact hfork

/-! 3. Actual PROBE head51 final tile -> flipped-parity PROBE head LU. -/

private theorem head50_position (p : Q6serGen.Parity) :
    (ResetTailHead.headSourceMove p (50 : Fin 51)).1 =
      pos (-1) 18 0 := by
  funext i
  fin_cases i <;> rfl

private theorem head50_launch (p : Q6serGen.Parity) :
    Q6StructuralProbeResetLN.typedFaces
      (ResetTailHead.headRole p (50 : Fin 51)) zp =
      some (.launch (ResetTailHead.parityBit p)) := by
  have hlast :
      ¬ (ResetTailHead.headIndex (50 : Fin 51)).val + 1 <
        (Q6StructuralProbeResetLN.points .head).length := by
    change ¬ 50 + 1 < (Q6StructuralProbeResetLN.points .head).length
    rw [ResetTailHead.sourceHead_length]
    omega
  change Q6StructuralProbeResetLN.serialTile
    (ResetTailHead.parityBit p) .head
    (ResetTailHead.headIndex (50 : Fin 51)) zp = _
  simp only [Q6StructuralProbeResetLN.serialTile, dif_neg hlast,
    Q6StructuralProbeResetLN.finalDirection,
    Q6StructuralProbeResetLN.finalPort, if_pos]

private theorem head_launch_spell (p : Q6serGen.Parity) :
    Q6StructuralProbeResetLN.spell
      (.launch (ResetTailHead.parityBit p)) =
    Q6StructuralProbeReader.labelSpell
      (.north (.lo (bitOf p.flip) .head 3)) := by
  cases p <;> rfl

theorem head50_to_flipped_lu (c : ReceiverContext code) (v : Position 3)
    (p : Q6serGen.Parity) :
    Link hcode hseed
      (c.place
        (v + (ResetTailHead.headSourceMove p (50 : Fin 51)).1),
        renderS c.side
          (ResetTailHead.headSourceMove p (50 : Fin 51)).2)
      (c.place (v + pos (-1) 18 1), luS c.side p.flip .head) := by
  refine ⟨OwnedFrame.turnJ c.turn zm, ?_, ?_⟩
  · change Position.translate (OwnedFrame.turnJ c.turn zm).step
      (c.place (v + pos (-1) 18 1)) = _
    rw [← place_step, head50_position]
    apply congrArg c.place
    funext i
    fin_cases i
    · change (0 : Int) + (v 0 + (-1)) = v 0 + (-1)
      omega
    · change (0 : Int) + (v 1 + 18) = v 1 + 18
      omega
    · change (-1 : Int) + (v 2 + 1) = v 2 + 0
      omega
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨FrozenFrames.label c.turn
      (Q6StructuralProbeReader.labelSpell
        (.north (.lo (bitOf p.flip) .head 3))),
      ?_, ?_, strength_pos _⟩
    · change stationTileS c.side
        (Q6StructuralProbeReader.rawTile
          (bitOf p.flip) .head false .lu)
        (OwnedFrame.turnJ (c.side + 2) zm) = _
      exact R5StarProbeForwardChain.stationTile_face c.side _ zm
        (.north (.lo (bitOf p.flip) .head 3))
        (by rfl) (by intro q h; cases h)
    · rw [← OwnedFrame.turnJ_opp]
      change renderS c.side
        (GlueLift.liftTile Q6StructuralProbeResetLN.spell
          (Q6StructuralProbeResetLN.typedFaces
            (ResetTailHead.headRole p (50 : Fin 51))))
        (OwnedFrame.turnJ (c.side + 2) zp) = _
      rw [← head_launch_spell]
      exact R5StarResetForwardChain.installed_face c.side _ zp
        (.launch (ResetTailHead.parityBit p)) (head50_launch p)

#print axioms done_false_to_tail
#print axioms terminal_station_eq_seamFork
#print axioms done_true_to_apex
#print axioms head50_to_flipped_lu
end
end Tile.Section4.Round3.R5StarProbeResetSeams
