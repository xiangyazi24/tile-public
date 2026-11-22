/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Probe.ForwardChain
import Tile.Construction.Probe.TailRouteReset
import Tile.Construction.Probe.ForkIdentity

/-! # Forward bonds of the structural PROBE reset

The five serial source phases and their forks form the exact installed reset chronology.
The return driver preserves the first-column choice and joins successive columns one pitch
west. Context adapters retain the actual row offsets for both PROBE and reset lists.
-/
set_option autoImplicit false
namespace Tile.Construction.Reset.ForwardChain
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.History
open Tile.Construction.Prefix.ProbeResetLN (Phase Port points serialTile)
open Tile.Construction.Probe.TailRouteReset (phaseMove outFace inFace inPort outPort)
open Tile.Construction.Prefix.ProbeTailRoutePt (cp nbr_translate toward_nbr)
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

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
    rw [Tile.Construction.Probe.TailRouteReset.inFace_eq ph b (by simp only [b]; omega),
      Tile.Construction.Probe.TailRouteReset.outFace_next ph a hi]
    simp only [a, b, Nat.add_sub_cancel]
  refine ⟨outFace ph a, ?_, .edge p ph i, ?_, ?_⟩
  · change nbr (Position.translate v (cp (points ph)[i])) (outFace ph a) =
      Position.translate v (cp (points ph)[i + 1])
    rw [Tile.Construction.Prefix.ProbeTailRoutePt.nbr_translate,
        Tile.Construction.Probe.TailRouteReset.outFace_next ph a hi]
    exact congrArg (Position.translate v)
      (toward_nbr _ _ (Tile.Construction.Probe.TailRouteReset.unit_next ph i hi))
  · change serialTile p ph a (outFace ph a) = some (.edge p ph i)
    rw [Tile.Construction.Probe.TailRouteReset.serial_out]
    simp only [outPort, a, hi, ↓reduceIte]
  · change serialTile p ph b (outFace ph a).opposite = some (.edge p ph i)
    rw [← hin, Tile.Construction.Probe.TailRouteReset.serial_in]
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
  ⟨0, Tile.Construction.Probe.TailRouteReset.phase_length_pos ph⟩

def lastIndex (ph : Phase) : Fin (points ph).length :=
  ⟨(points ph).length - 1, by have := Tile.Construction.Probe.TailRouteReset.phase_length_pos
                                  ph; omega⟩

theorem phase_first_face (p : Bool) (ph : Phase) :
    serialTile p ph (firstIndex ph) (inFace ph (firstIndex ph)) =
      some (Tile.Construction.Prefix.ProbeResetLN.firstPort p ph) := by
  rw [Tile.Construction.Probe.TailRouteReset.serial_in]
  rfl

theorem phase_last_face (p : Bool) (ph : Phase) :
    serialTile p ph (lastIndex ph) (Tile.Construction.Prefix.ProbeResetLN.finalDirection ph) =
      some (Tile.Construction.Prefix.ProbeResetLN.finalPort p ph) := by
  have hn : ¬ (lastIndex ph).val + 1 < (points ph).length := by
    have := Tile.Construction.Probe.TailRouteReset.phase_length_pos ph
    simp only [lastIndex]
    omega
  rw [← Tile.Construction.Probe.TailRouteReset.outFace_last ph (lastIndex ph) hn,
    Tile.Construction.Probe.TailRouteReset.serial_out]
  simp only [outPort, hn, ↓reduceIte]

def forkMove (p first : Bool) : PhysicalMove 3 Port :=
  (if first then Tile.Checker.TreeStock.pos 31 8 5 else Tile.Checker.TreeStock.pos (-1) 8 5,
    Tile.Construction.Prefix.ProbeResetLN.forkTile p first)

theorem tail_fork (p : Bool) :
    PortLink (phaseMove p .tail (Tile.Checker.TreeStock.pos 31 0 0) (lastIndex .tail))
      (forkMove p true) := by
  refine ⟨Tile.Checker.TreeStock.xm, ?_, .tailFork p, phase_last_face p .tail, ?_⟩
  · change nbr (Position.translate (Tile.Checker.TreeStock.pos 31 0 0)
      (cp (points .tail)[(lastIndex .tail).val])) Tile.Checker.TreeStock.xm =
        Tile.Checker.TreeStock.pos 31 8 5
    decide
  · simp [forkMove, Tile.Construction.Prefix.ProbeResetLN.forkTile, Tile.Checker.TreeStock.xm,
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
  · simp [forkMove, Tile.Construction.Prefix.ProbeResetLN.forkTile, Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp]
  · have hf := phase_first_face p .lowerFirst
    have hd : inFace .lowerFirst (firstIndex .lowerFirst) = Tile.Checker.TreeStock.zp := by decide
    rw [hd] at hf
    exact hf

theorem middle_fork_lower (p : Bool) :
    PortLink (forkMove p false)
      (phaseMove p .lowerMiddle (Tile.Checker.TreeStock.pos (-1) 0 0)
          (firstIndex .lowerMiddle)) := by
  refine ⟨Tile.Checker.TreeStock.zm, ?_, .lower p false, ?_, ?_⟩
  · change nbr (Tile.Checker.TreeStock.pos (-1) 8 5) Tile.Checker.TreeStock.zm =
      Position.translate (Tile.Checker.TreeStock.pos (-1) 0 0)
        (cp (points .lowerMiddle)[(firstIndex .lowerMiddle).val])
    decide
  · simp [forkMove, Tile.Construction.Prefix.ProbeResetLN.forkTile, Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp]
  · have hf := phase_first_face p .lowerMiddle
    have hd : inFace .lowerMiddle (firstIndex .lowerMiddle) = Tile.Checker.TreeStock.zp := by decide
    rw [hd] at hf
    exact hf

theorem lower_west (p : Bool) (first : Bool) :
    PortLink
      (phaseMove p (if first then .lowerFirst else .lowerMiddle)
        (Tile.Checker.TreeStock.pos 31 0 0) (lastIndex (if first
            then .lowerFirst else .lowerMiddle)))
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
  · simp [forkMove, Tile.Construction.Prefix.ProbeResetLN.forkTile, Tile.Checker.TreeStock.xm,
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
  · simp [forkMove, Tile.Construction.Prefix.ProbeResetLN.forkTile, Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp]
  · have hf := phase_first_face p .head
    have hd : inFace .head (firstIndex .head) = Tile.Checker.TreeStock.zm := by decide
    rw [hd] at hf
    exact hf

/-- The installed map preserves a reset port's closed source spelling. -/
theorem installed_face (side : Fin 4) (t : PhysicalTile 3 Port) (e : Direction 3)
    (g : Port) (ht : t e = some g) :
    Tile.Construction.Prefix.ProbeTailDrivers.renderS side
        (GlueLift.liftTile Tile.Construction.Prefix.ProbeResetLN.spell t)
      (Tile.Construction.Family.OwnedFrame.turnJ (side + 2) e) =
        some (Tile.Construction.Frames.Frozen.label (side + 2)
            (Tile.Construction.Prefix.ProbeResetLN.spell g)) := by
  exact Tile.Construction.FrameZero.ProbeTailOwnFibre.inst_face (side + 2)
    (GlueLift.liftTile Tile.Construction.Prefix.ProbeResetLN.spell t) e
        (Tile.Construction.Prefix.ProbeResetLN.spell g)
    (Tile.Construction.Prefix.EvenSourceLabels.resetSpell_shaped g).2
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
  Tile.Construction.Probe.StationChain.chain_join _ _ hf hg (finMap_last n hn f)
      (finMap_head m hm g) hlink


theorem finRange_one : List.finRange 1 = [0] := rfl

theorem west_length : (points .west).length = 30 :=
  Tile.Construction.Prefix.Stitch.reset_path_lengths .west

theorem return_origin (side : Fin 4) (p : Tile.Construction.Prefix.Q6serGen.Parity) (k : Nat) :
    (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS side p).origin k =
      Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col k) := by
  funext a
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases a <;>
    simp [Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS,
        Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.col,
      Tile.Checker.TreeStock.pos] <;> ring

/-- Offset changes every placed position and preserves the driver chronology. -/
theorem offset_passSchedule {S : System 3 String} (D :
    Tile.Construction.Passes.Driver.Driver 3 String)
    (v : Position 3) (s : D.State) (w : List Bool) :
    (D.offset v).passSchedule S s w =
      (D.passSchedule S s w).map (fun a =>
        ({position := Position.translate v a.position, tile := a.tile} : S.Placement)) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    simp only [Tile.Construction.Passes.Driver.Driver.passSchedule, List.map_append]
    change (D.offset v).stationSchedule S s b w.length ++
        (D.offset v).passSchedule S (D.step s b) w = _
    rw [ih]
    congr 1
    simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
        Tile.Construction.Passes.Driver.Driver.offset_placed, List.map_map]
    apply List.map_congr_left
    intro a ha
    rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

def installedMove (c : ReceiverContext code) (v : Position 3)
    (a : PhysicalMove 3 Port) : PhysicalMove 3 String :=
  (c.place (Position.translate v a.1),
    Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side
        (GlueLift.liftTile Tile.Construction.Prefix.ProbeResetLN.spell a.2))

/-- A typed reset bond is a real positive bond of the installed receiver schedule. -/
theorem installed_link (c : ReceiverContext code) (v : Position 3)
    {a b : PhysicalMove 3 Port} (h : PortLink a b) :
    Link hcode hseed (installedMove c v a) (installedMove c v b) := by
  obtain ⟨out, hp, g, ha, hb⟩ := h
  have hback : Position.translate out.opposite.step b.1 = a.1 := by
    rw [← hp]
    exact nbr_nbr_opposite a.1 out
  refine ⟨Tile.Construction.Family.OwnedFrame.turnJ c.turn out.opposite, ?_, ?_⟩
  · change Position.translate _ (c.place (Position.translate v b.1)) =
      c.place (Position.translate v a.1)
    rw [← place_step]
    congr 1
    rw [← hback]
    simp only [Position.translate]
    abel
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label c.turn
        (Tile.Construction.Prefix.ProbeResetLN.spell g), ?_, ?_, strength_pos _⟩
    · exact installed_face c.side b.2 out.opposite g hb
    · rw [← Tile.Construction.Family.OwnedFrame.turnJ_opp, Direction.opposite_opposite]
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
  (c.place (Position.translate v a.1), Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side a.2)

/-- An exact occurrence-index bridge transports a source phase without changing its list. -/
theorem source_phase_chain (c : ReceiverContext code) (v w : Position 3)
    (p : Bool) (ph : Phase) (n : Nat) (f : Fin n → PhysicalMove 3 String)
    (hlen : (points ph).length = n)
    (hf : ∀ i, f i =
      (Position.translate w (cp ((points ph)[i.val]'(by rw [hlen]; exact i.isLt))),
        GlueLift.liftTile Tile.Construction.Prefix.ProbeResetLN.spell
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
theorem tail_source_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    List.IsChain (Link hcode hseed)
      (((List.finRange 13).map (Tile.Construction.Reset.TailHead.tailSourceMove p)).map
        (placedSourceMove c v)) :=
  source_phase_chain c v (Tile.Checker.TreeStock.pos 31 0 0)
    (Tile.Construction.Reset.TailHead.parityBit p) .tail 13
        (Tile.Construction.Reset.TailHead.tailSourceMove p)
    Tile.Construction.Reset.TailHead.sourceTail_length (fun _ => rfl)

/-- The actual fifty-one head source occurrences form an installed chain. -/
theorem head_source_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    List.IsChain (Link hcode hseed)
      (((List.finRange 51).map (Tile.Construction.Reset.TailHead.headSourceMove p)).map
        (placedSourceMove c v)) :=
  source_phase_chain c v (Tile.Checker.TreeStock.pos (-1) 0 0)
    (Tile.Construction.Reset.TailHead.parityBit p) .head 51
        (Tile.Construction.Reset.TailHead.headSourceMove p)
    Tile.Construction.Reset.TailHead.sourceHead_length (fun _ => rfl)

/-- The actual first lower path forms an installed chain. -/
theorem lower_first_source_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    List.IsChain (Link hcode hseed)
      (((List.finRange 47).map (Tile.Construction.Reset.LowerFirst.sourceMove p)).map
        (placedSourceMove c v)) :=
  source_phase_chain c v (Tile.Checker.TreeStock.pos 31 0 0)
    (Tile.Construction.Reset.LowerFirst.parityBit p) .lowerFirst 47
        (Tile.Construction.Reset.LowerFirst.sourceMove p)
    Tile.Construction.Reset.LowerFirst.sourceLowerFirst_length (fun _ => rfl)

/-- The actual middle lower path forms an installed chain. -/
theorem lower_middle_source_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    List.IsChain (Link hcode hseed)
      (((List.finRange 47).map (Tile.Construction.Reset.LowerMiddle.sourceMove p)).map
        (placedSourceMove c v)) :=
  source_phase_chain c v (Tile.Checker.TreeStock.pos 31 0 0)
    (Tile.Construction.Reset.LowerMiddle.parityBit p) .lowerMiddle 47
        (Tile.Construction.Reset.LowerMiddle.sourceMove p)
    Tile.Construction.Reset.LowerMiddle.sourceLowerMiddle_length (fun _ => rfl)

/-- The actual thirty west-path occurrences form an installed chain. -/
theorem west_source_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    List.IsChain (Link hcode hseed)
      (((List.finRange 30).map (Tile.Construction.Reset.West.sourceMove p)).map
        (placedSourceMove c v)) :=
  source_phase_chain c v (Tile.Checker.TreeStock.pos 31 0 0)
    (Tile.Construction.Reset.West.parityBit p) .west 30 (Tile.Construction.Reset.West.sourceMove p)
    (Tile.Construction.Prefix.Stitch.reset_path_lengths .west) (fun _ => rfl)

theorem fork_source_eq (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p first) =
      installedMove c v (forkMove (Tile.Construction.Reset.TailHead.parityBit p) first) := rfl

theorem tail_fork_installed (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Link hcode hseed
      (placedSourceMove c v (Tile.Construction.Reset.TailHead.tailSourceMove p ⟨12, by decide⟩))
      (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p true)) := by
  have he (i : Fin 13) : placedSourceMove c v (Tile.Construction.Reset.TailHead.tailSourceMove p
      i) =
      installedMove c v (phaseMove (Tile.Construction.Reset.TailHead.parityBit p) .tail
        (Tile.Checker.TreeStock.pos 31 0 0)
            ⟨i.val, by rw [Tile.Construction.Reset.TailHead.sourceTail_length]; exact i.isLt⟩) :=
            rfl
  rw [he, fork_source_eq]
  have hi : (⟨12, by rw [Tile.Construction.Reset.TailHead.sourceTail_length]; decide⟩ :
      Fin (points .tail).length) =
      lastIndex .tail := by
    apply Fin.ext
    simp only [lastIndex, Tile.Construction.Reset.TailHead.sourceTail_length]
  rw [hi]
  exact installed_link c v (tail_fork (Tile.Construction.Reset.TailHead.parityBit p))

theorem first_fork_lower_installed (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Link hcode hseed
      (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p true))
      (placedSourceMove c v (Tile.Construction.Reset.LowerFirst.sourceMove p 0)) := by
  have he (i : Fin 47) : placedSourceMove c v (Tile.Construction.Reset.LowerFirst.sourceMove p i) =
      installedMove c v (phaseMove (Tile.Construction.Reset.LowerFirst.parityBit p) .lowerFirst
        (Tile.Checker.TreeStock.pos 31 0 0)
            ⟨i.val, by rw [Tile.Construction.Reset.LowerFirst.sourceLowerFirst_length]; exact
                        i.isLt⟩) := rfl
  rw [he, fork_source_eq]
  exact installed_link c v (first_fork_lower (Tile.Construction.Reset.TailHead.parityBit p))

theorem lower_west_installed (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    Link hcode hseed
      (placedSourceMove c v (if first then Tile.Construction.Reset.LowerFirst.sourceMove p
                                              ⟨46, by decide⟩
        else Tile.Construction.Reset.LowerMiddle.sourceMove p ⟨46, by decide⟩))
      (placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p 0)) := by
  cases first
  · have hl (i : Fin 47) : placedSourceMove c v (Tile.Construction.Reset.LowerMiddle.sourceMove p
      i) =
        installedMove c v (phaseMove (Tile.Construction.Reset.LowerMiddle.parityBit p) .lowerMiddle
          (Tile.Checker.TreeStock.pos 31 0 0)
              ⟨i.val, by rw [Tile.Construction.Reset.LowerMiddle.sourceLowerMiddle_length]; exact
                          i.isLt⟩) := rfl
    have hw (i : Fin 30) : placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p i) =
        installedMove c v (phaseMove (Tile.Construction.Reset.West.parityBit p) .west
          (Tile.Checker.TreeStock.pos 31 0 0) ⟨i.val, by rw [west_length]; exact i.isLt⟩) := rfl
    simp only [Bool.false_eq_true, if_false]
    rw [hl, hw]
    have hi : (⟨46, by rw [Tile.Construction.Reset.LowerMiddle.sourceLowerMiddle_length]; decide⟩ :
        Fin (points .lowerMiddle).length) =
        lastIndex .lowerMiddle := by
      apply Fin.ext
      simp only [lastIndex, Tile.Construction.Reset.LowerMiddle.sourceLowerMiddle_length]
    rw [hi]
    exact installed_link c v (lower_west (Tile.Construction.Reset.LowerMiddle.parityBit p) false)
  · have hl (i : Fin 47) : placedSourceMove c v (Tile.Construction.Reset.LowerFirst.sourceMove p
      i) =
        installedMove c v (phaseMove (Tile.Construction.Reset.LowerFirst.parityBit p) .lowerFirst
          (Tile.Checker.TreeStock.pos 31 0 0)
              ⟨i.val, by rw [Tile.Construction.Reset.LowerFirst.sourceLowerFirst_length]; exact
                          i.isLt⟩) := rfl
    have hw (i : Fin 30) : placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p i) =
        installedMove c v (phaseMove (Tile.Construction.Reset.West.parityBit p) .west
          (Tile.Checker.TreeStock.pos 31 0 0) ⟨i.val, by rw [west_length]; exact i.isLt⟩) := rfl
    simp only [if_true]
    rw [hl, hw]
    have hi : (⟨46, by rw [Tile.Construction.Reset.LowerFirst.sourceLowerFirst_length]; decide⟩ :
        Fin (points .lowerFirst).length) =
        lastIndex .lowerFirst := by
      apply Fin.ext
      simp only [lastIndex, Tile.Construction.Reset.LowerFirst.sourceLowerFirst_length]
    rw [hi]
    exact installed_link c v (lower_west (Tile.Construction.Reset.LowerFirst.parityBit p) true)

theorem west_fork_installed (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Link hcode hseed
      (placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p ⟨29, by decide⟩))
      (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p false)) := by
  have he (i : Fin 30) : placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p i) =
      installedMove c v (phaseMove (Tile.Construction.Reset.West.parityBit p) .west
        (Tile.Checker.TreeStock.pos 31 0 0) ⟨i.val, by rw [west_length]; exact i.isLt⟩) := rfl
  rw [he, fork_source_eq]
  have hi : (⟨29, by decide⟩ : Fin (points .west).length) = lastIndex .west := by
    apply Fin.ext
    rfl
  rw [hi]
  exact installed_link c v (west_fork (Tile.Construction.Reset.West.parityBit p))

theorem fork_head_installed (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Link hcode hseed
      (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p false))
      (placedSourceMove c v (Tile.Construction.Reset.TailHead.headSourceMove p 0)) := by
  have he (i : Fin 51) : placedSourceMove c v (Tile.Construction.Reset.TailHead.headSourceMove p
      i) =
      installedMove c v (phaseMove (Tile.Construction.Reset.TailHead.parityBit p) .head
        (Tile.Checker.TreeStock.pos (-1) 0 0)
            ⟨i.val, by rw [Tile.Construction.Reset.TailHead.sourceHead_length]; exact i.isLt⟩) :=
            rfl
  rw [he, fork_source_eq]
  exact installed_link c v (fork_head (Tile.Construction.Reset.TailHead.parityBit p))

theorem middle_fork_lower_installed (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Link hcode hseed
      (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p false))
      (placedSourceMove c (Position.translate v (Tile.Checker.TreeStock.pos (-32) 0 0))
        (Tile.Construction.Reset.LowerMiddle.sourceMove p 0)) := by
  have he (i : Fin 47) :
      placedSourceMove c (Position.translate v (Tile.Checker.TreeStock.pos (-32) 0 0))
        (Tile.Construction.Reset.LowerMiddle.sourceMove p i) =
      installedMove c v (phaseMove (Tile.Construction.Reset.LowerMiddle.parityBit p) .lowerMiddle
        (Tile.Checker.TreeStock.pos (-1) 0 0)
        ⟨i.val, by rw [Tile.Construction.Reset.LowerMiddle.sourceLowerMiddle_length]; exact
                    i.isLt⟩) := by
    apply Prod.ext
    · change c.place (Position.translate (Position.translate v
        (Tile.Checker.TreeStock.pos (-32) 0 0))
          (Position.translate (Tile.Checker.TreeStock.pos 31 0 0) (cp _))) =
        c.place (Position.translate v (Position.translate (Tile.Checker.TreeStock.pos (-1) 0 0)
            (cp _)))
      congr 1
      funext a
      fin_cases a <;> simp only [Position.translate, Pi.add_apply, Tile.Checker.TreeStock.pos,
        Tile.Construction.Reset.LowerMiddle.lowerMiddleIndex, Fin.val_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> norm_num <;> ring
    · rfl
  rw [he, fork_source_eq]
  exact installed_link c v (middle_fork_lower (Tile.Construction.Reset.TailHead.parityBit p))

/-- The exact installed tail includes its first fork. -/
theorem tail_installed_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    List.IsChain (Link hcode hseed) ((Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side
        p).map fun a =>
      (c.place (Position.translate v a.1), a.2)) := by
  have hf := tail_source_chain (hcode := hcode) (hseed := hseed) c v p
  rw [List.map_map] at hf
  have h := join_fin 13 1 (by decide) (by decide)
    (fun i => placedSourceMove c v (Tile.Construction.Reset.TailHead.tailSourceMove p i))
    (fun _ => placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p true))
    hf (List.isChain_singleton _) (tail_fork_installed c v p)
  simpa only [Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS, List.map_append, List.map_map,
      List.map_cons,
    List.map_nil, finRange_one, Function.comp_def,
        Tile.Construction.Prefix.ProbeTailDrivers.renderMove,
    placedSourceMove] using h

/-- One exact installed reset column: lower phase, west phase, and middle fork. -/
theorem column_installed_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    List.IsChain (Link hcode hseed) ((Tile.Construction.Prefix.ProbeTailDrivers.colS c.side p
        first).map fun a =>
      (c.place (Position.translate v a.1), a.2)) := by
  let lower : Fin 47 → PhysicalMove 3 String := fun i =>
    if first then Tile.Construction.Reset.LowerFirst.sourceMove p i else
                    Tile.Construction.Reset.LowerMiddle.sourceMove p i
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
    (fun i => placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p i))
    (fun _ => placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p false))
    hw (List.isChain_singleton _) (west_fork_installed c v p)
  simp only [finRange_one, List.map_cons, List.map_nil] at hwest
  have hhead : (((List.finRange 30).map fun i =>
      placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p i)) ++
      [placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p false)]).head? =
        some (placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p 0)) := by
    rw [List.head?_append, finMap_head 30 (by decide)]
    rfl
  have hall := Tile.Construction.Probe.StationChain.chain_join
    (placedSourceMove c v (lower ⟨46, by decide⟩))
    (placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p 0)) hl hwest
    (finMap_last 47 (by decide) _) hhead (lower_west_installed c v p first)
  cases first <;>
    simpa only [Tile.Construction.Prefix.ProbeTailDrivers.colS, lower, Bool.false_eq_true, if_false,
        if_true,
      List.map_append, List.map_map, List.map_cons, List.map_nil, finRange_one,
      Function.comp_def, Tile.Construction.Prefix.ProbeTailDrivers.renderMove, placedSourceMove,
          List.append_assoc] using hall

def laneMove (c : ReceiverContext code) (v : Position 3) (a : PhysicalMove 3 String) :
    PhysicalMove 3 String := (c.place (Position.translate v a.1), a.2)

def lanePlacement (c : ReceiverContext code) (v : Position 3)
    (a : (simulator code hcode hseed).Placement) : PhysicalMove 3 String :=
  (c.place (Position.translate v a.position), a.tile)

theorem tail_last (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side p).map (laneMove c v)).getLast? =
      some (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p true)) := by
  simp only [Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS, List.map_append, List.map_map,
      List.map_cons,
    List.map_nil, List.getLast?_append, List.getLast?_singleton, Option.some_or]
  rfl

theorem column_last (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (first : Bool) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.colS c.side p first).map (laneMove c v)).getLast? =
      some (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p false)) := by
  simp only [Tile.Construction.Prefix.ProbeTailDrivers.colS, List.map_append, List.map_map,
      List.map_cons,
    List.map_nil, List.getLast?_append, List.getLast?_singleton, Option.some_or]
  rfl

theorem column_head (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (first : Bool) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.colS c.side p first).map (laneMove c v)).head? =
      some (laneMove c v (Tile.Construction.Prefix.ProbeTailDrivers.colFirstS c.side p first)) := by
  cases first <;>
    simp only [Tile.Construction.Prefix.ProbeTailDrivers.colS, Bool.false_eq_true, if_false,
        if_true,
      List.map_append, List.map_map]
  all_goals rw [List.head?_append, List.head?_append, finMap_head 47 (by decide)]
  all_goals rfl

theorem return_station_eq (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first b : Bool) (k : Nat) :
    (((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).stationSchedule
      (simulator code hcode hseed) first b k).map (lanePlacement c v)) =
      (Tile.Construction.Prefix.ProbeTailDrivers.colS c.side p first).map
        (laneMove c (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS
            c.side p).origin k))) := by
  simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
      Tile.Construction.Passes.Driver.Driver.placed, List.map_map]
  apply List.map_congr_left
  intro a ha
  apply Prod.ext
  · change c.place (Position.translate v (Position.translate
        (((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).origin k)) a.1)) =
      c.place (Position.translate (Position.translate v
        ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).origin k)) a.1)
    congr 1
    simp only [Position.translate]
    abel
  · rfl


theorem return_offset_map (c : ReceiverContext code) (v offset : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) (w : List Bool) :
    (((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).offset offset).passSchedule
      (simulator code hcode hseed) first w).map (lanePlacement c v) =
    ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule
      (simulator code hcode hseed) first w).map (lanePlacement c
          (Position.translate v offset)) := by
  rw [offset_passSchedule (S := simulator code hcode hseed)
    (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p) offset first w, List.map_map]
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
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (k : Nat) :
    Link hcode hseed
      (placedSourceMove c
          (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side
          p).origin (k + 1)))
        (Tile.Construction.Reset.TailHead.forkSourceMove p false))
      (laneMove c (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS
          c.side p).origin k))
        (Tile.Construction.Prefix.ProbeTailDrivers.colFirstS c.side p false)) := by
  have hpos : Position.translate
      (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side
          p).origin (k + 1)))
      (Tile.Checker.TreeStock.pos (-32) 0 0) =
      Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side
          p).origin k) := by
    rw [Tile.Construction.Passes.Driver.Driver.origin_succ]
    change Position.translate (Position.translate v
      (Position.translate (Tile.Checker.TreeStock.pos 32 0 0)
        ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).origin k)))
      (Tile.Checker.TreeStock.pos (-32) 0 0) = _
    funext a
    fin_cases a <;> dsimp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega
  have h := middle_fork_lower_installed (hcode := hcode) (hseed := hseed) c
    (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).origin
        (k + 1))) p
  rw [hpos] at h
  exact h

theorem return_pass_cons (c : ReceiverContext code) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (first b : Bool) (w : List Bool) :
    (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule (simulator code hcode hseed) first (b :: w) =
      (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).stationSchedule
        (simulator code hcode hseed) first b w.length ++
      (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule
          (simulator code hcode hseed) false w :=
  (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule_cons _ first b w

theorem return_pass_nil (c : ReceiverContext code) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (first : Bool) :
    (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule (simulator code hcode hseed) first [] =
      [] :=
  Tile.Construction.Passes.Driver.Driver.passSchedule.eq_1 ..

/-- The exact first move of any nonempty return-driver pass. -/
theorem return_pass_head (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first b : Bool) (w : List Bool) :
    (((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule
      (simulator code hcode hseed) first (b :: w)).map (lanePlacement c v)).head? =
      some
          (laneMove c
          (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side
          p).origin w.length))
        (Tile.Construction.Prefix.ProbeTailDrivers.colFirstS c.side p first)) := by
  simp only [return_pass_cons, List.map_append, return_station_eq,
    List.head?_append, column_head, Option.some_or]

/-- The last move of every nonempty return pass is its westmost middle fork. -/
theorem return_pass_last (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first b : Bool) (w : List Bool) :
    (((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule
      (simulator code hcode hseed) first (b :: w)).map (lanePlacement c v)).getLast? =
      some (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p false)) := by
  induction w generalizing first b with
  | nil =>
    simp only [return_pass_cons, return_pass_nil, List.map_append, List.map_nil, List.length_nil,
      List.append_nil, return_station_eq, column_last,
          Tile.Construction.Passes.Driver.Driver.origin_zero,
      Tile.Construction.Passes.Driver.translate_zero]
    congr 2
    funext a
    simp [Position.translate]
  | cons b' w ih =>
    rw [return_pass_cons, List.map_append, List.getLast?_append, ih]
    rfl

/-- Every actual return-driver pass is serial, including all intercolumn seams. -/
theorem return_pass_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) (w : List Bool) :
    List.IsChain (Link hcode hseed)
      (((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule
        (simulator code hcode hseed) first w).map (lanePlacement c v)) := by
  induction w generalizing first with
  | nil => exact List.isChain_nil
  | cons b w ih =>
    rw [return_pass_cons, List.map_append, return_station_eq]
    have hc := column_installed_chain (hcode := hcode) (hseed := hseed) c
      (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side
          p).origin w.length)) p first
    cases w with
    | nil =>
      rw [return_pass_nil, List.map_nil, List.append_nil]
      exact hc
    | cons b' w =>
      exact Tile.Construction.Probe.StationChain.chain_join _ _ hc (ih false)
        (column_last c _ p first) (return_pass_head c v p false b' w)
        (return_seam c v p w.length)


def resetPass (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    List (PhysicalMove 3 String) :=
  ((Tile.Construction.Prefix.ProbeTailDrivers.resetDriverS c.side p n).passSchedule
    (simulator code hcode hseed) true (Tile.Construction.Probe.Reset.resetWord n)).map
        (lanePlacement c v)

theorem reset_pass_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
        List.IsChain (Link hcode hseed) (resetPass (hcode := hcode) (hseed := hseed) c v p n) := by
  unfold resetPass Tile.Construction.Prefix.ProbeTailDrivers.resetDriverS
  rw [return_offset_map]
  exact return_pass_chain c _ p true _

theorem reset_first_origin (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    Position.translate (Position.translate v (Tile.Construction.Chain.Chain.cellPos
        (Tile.Construction.Chain.Chain.col (-(n : Int)))))
      ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).origin n) = v := by
  rw [return_origin]
  funext a
  fin_cases a <;> dsimp [Position.translate, Tile.Construction.Chain.Chain.cellPos,
      Tile.Construction.Chain.Chain.col,
    Tile.Checker.TreeStock.pos] <;> ring

theorem reset_pass_head (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    (resetPass (hcode := hcode) (hseed := hseed) c v p n).head? =
      some (placedSourceMove c v (Tile.Construction.Reset.LowerFirst.sourceMove p 0)) := by
  unfold resetPass Tile.Construction.Prefix.ProbeTailDrivers.resetDriverS
  rw [return_offset_map]
  simp only [Tile.Construction.Probe.Reset.resetWord, List.replicate_succ, return_pass_head,
    List.length_replicate, reset_first_origin]
  rfl

theorem reset_pass_last (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    (resetPass (hcode := hcode) (hseed := hseed) c v p n).getLast? =
      some (placedSourceMove c (Position.translate v
        (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col (-(n : Int)))))
          (Tile.Construction.Reset.TailHead.forkSourceMove p false)) := by
  unfold resetPass Tile.Construction.Prefix.ProbeTailDrivers.resetDriverS
  rw [return_offset_map]
  simp only [Tile.Construction.Probe.Reset.resetWord, List.replicate_succ, return_pass_last]

theorem head_map_eq (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    (Tile.Construction.Prefix.ProbeTailDrivers.headMovesS c.side p n).map (laneMove c v) =
      (List.finRange 51).map (fun i => placedSourceMove c
        (Position.translate v (Tile.Construction.Chain.Chain.cellPos
            (Tile.Construction.Chain.Chain.col (-(n : Int)))))
          (Tile.Construction.Reset.TailHead.headSourceMove p i)) := by
  simp only [Tile.Construction.Prefix.ProbeTailDrivers.headMovesS, List.map_map]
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
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    List.IsChain (Link hcode hseed)
      ((Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS (simulator code hcode hseed) c.side
          p n).map
        (lanePlacement c v)) := by
  have ht := tail_installed_chain (hcode := hcode) (hseed := hseed) c v p
  change List.IsChain (Link hcode hseed) ((Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS
      c.side p).map (laneMove c v)) at ht
  have hp := reset_pass_chain (hcode := hcode) (hseed := hseed) c v p n
  have htp := Tile.Construction.Probe.StationChain.chain_join _ _ ht hp (tail_last c v p)
    (reset_pass_head c v p n) (first_fork_lower_installed c v p)
  have hh := head_source_chain (hcode := hcode) (hseed := hseed) c
    (Position.translate v (Tile.Construction.Chain.Chain.cellPos
        (Tile.Construction.Chain.Chain.col (-(n : Int))))) p
  have hlast : (((Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side p).map
      (laneMove c v)) ++
      resetPass (hcode := hcode) (hseed := hseed) c v p n).getLast? =
      some (placedSourceMove c (Position.translate v
        (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col (-(n : Int)))))
          (Tile.Construction.Reset.TailHead.forkSourceMove p false)) := by
    rw [List.getLast?_append, reset_pass_last]
    rfl
  simp only [List.map_map, Function.comp_def] at hh
  have hall := Tile.Construction.Probe.StationChain.chain_join _ _ htp hh hlast
    (finMap_head 51 (by decide) _) (fork_head_installed c _ p)
  simp only [Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS, List.map_append]
  change List.IsChain (Link hcode hseed)
    ((Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side p).map (laneMove c v) ++
      resetPass (hcode := hcode) (hseed := hseed) c v p n ++
      (Tile.Construction.Prefix.ProbeTailDrivers.headMovesS c.side p n).map (laneMove c v))
  rw [head_map_eq]
  simpa only [List.append_assoc] using hall



/-- The context reset list uses the same installed full reset, at its actual row offset. -/
theorem context_reset_chain (c : ReceiverContext code) (row : Fin c.height) :
    List.IsChain (Link hcode hseed) (c.resetMoves hcode hseed row) := by
  unfold ReceiverContext.resetMoves Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS
  simp only [List.map_map]
  exact reset_installed_chain c (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds
      row.val)
    (Tile.Construction.Probe.RowFrame.rowParity row.val)
        (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length

/-- The context PROBE list retains its installed row offset and current state transition. -/
theorem context_probe_chain (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    List.IsChain (Link hcode hseed) (c.probeMoves hcode hseed row) := by
  unfold ReceiverContext.probeMoves Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS
  rw [offset_passSchedule (S := simulator code hcode hseed)
    (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
        (Tile.Construction.Probe.RowFrame.rowParity row.val))
    (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val) .head
        (c.probeWord row.val), List.map_map]
  exact Tile.Construction.Probe.ForwardChain.probe_pass_chain c
    (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)
    (Tile.Construction.Probe.RowFrame.rowParity row.val) .head (c.probeWord row.val)

theorem reset_schedule_head (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS (simulator code hcode hseed) c.side p
        n).map
      (lanePlacement c v)).head? =
      some (placedSourceMove c v (Tile.Construction.Reset.TailHead.tailSourceMove p 0)) := by
  simp only [Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS, List.map_append,
      List.head?_append]
  have hh : (((Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side p).map (Move.toPlacement
      (simulator code hcode hseed))).map (lanePlacement c v)).head? =
      some (placedSourceMove c v (Tile.Construction.Reset.TailHead.tailSourceMove p 0)) := by
    simp only [Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS, List.map_append, List.map_map,
        List.head?_append]
    rw [finMap_head 13 (by omega)]
    rfl
  rw [hh]
  rfl

theorem reset_schedule_last (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS (simulator code hcode hseed) c.side p
        n).map
      (lanePlacement c v)).getLast? =
      some (placedSourceMove c (Position.translate v
        (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col (-(n : Int)))))
          (Tile.Construction.Reset.TailHead.headSourceMove p (Fin.last 50))) := by
  simp only [Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS, List.map_append,
      List.getLast?_append]
  have hh : (((Tile.Construction.Prefix.ProbeTailDrivers.headMovesS c.side p n).map
      (Move.toPlacement
      (simulator code hcode hseed))).map (lanePlacement c v)).getLast? =
      some (placedSourceMove c (Position.translate v
        (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col (-(n : Int)))))
          (Tile.Construction.Reset.TailHead.headSourceMove p (Fin.last 50))) := by
    change ((Tile.Construction.Prefix.ProbeTailDrivers.headMovesS c.side p n).map
        (laneMove c v)).getLast? = _
    rw [head_map_eq, finMap_last 51 (by omega)]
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
end Tile.Construction.Reset.ForwardChain

namespace Tile.Construction.Reset.ProbeResetSeams

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain
open Tile.Construction.Prefix.ProbeTailDrivers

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

private theorem continue_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.ProbeResetLN.spell (.continueIn (bitOf p)) =
      Tile.Construction.Prefix.ProbeReader.labelSpell
        (.resetStart (bitOf p) .continueKey) := by
  cases p <;> rfl

private theorem tail0_input (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.ProbeResetLN.typedFaces
      (Tile.Construction.Reset.TailHead.tailRole p 0) ym =
        some (.continueIn (bitOf p)) := by
  rfl

private theorem fork_continue_output (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool)
    (hq : (Tile.Construction.Prefix.ProbeState.step s b).2 = .done false) :
    Tile.Construction.Prefix.ProbeStation.forkTile (bitOf p) s b yp =
      some (.resetStart (bitOf p) .continueKey) := by
  simp [Tile.Construction.Prefix.ProbeStation.forkTile, hq,
    Tile.Construction.Prefix.ProbeStation.resetKey, xm, zp, yp]

theorem done_false_to_tail (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : Tile.Construction.Prefix.ProbeState.State)
        (b : Bool)
    (hq : (Tile.Construction.Prefix.ProbeState.step s b).2 = .done false) :
    Link hcode hseed
      (c.place (v + pos 31 1 0),
        stationTileS c.side
          (Tile.Construction.Prefix.ProbeStation.forkTile (bitOf p) s b))
      (c.place (v + pos 31 2 0),
        renderS c.side
          (Tile.Construction.Reset.TailHead.tailSourceMove p 0).2) := by
  refine ⟨Tile.Construction.Family.OwnedFrame.turnJ c.turn ym, ?_, ?_⟩
  · change Position.translate _ (c.place (v + pos 31 2 0)) = _
    rw [← place_step, tail_parent_step]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label (c.side + 2)
      (Tile.Construction.Prefix.ProbeResetLN.spell (.continueIn (bitOf p))),
      ?_, ?_, strength_pos _⟩
    · change renderS c.side
        (GlueLift.liftTile Tile.Construction.Prefix.ProbeResetLN.spell
          (Tile.Construction.Prefix.ProbeResetLN.typedFaces
            (Tile.Construction.Reset.TailHead.tailRole p 0)))
        (Tile.Construction.Family.OwnedFrame.turnJ (c.side + 2) ym) = _
      exact Tile.Construction.Reset.ForwardChain.installed_face c.side _ ym
        (.continueIn (bitOf p)) (tail0_input p)
    · change stationTileS c.side
        (Tile.Construction.Prefix.ProbeStation.forkTile (bitOf p) s b)
        (Tile.Construction.Family.OwnedFrame.turnJ (c.side + 2) ym).opposite = _
      rw [← Tile.Construction.Family.OwnedFrame.turnJ_opp]
      change stationTileS c.side
        (Tile.Construction.Prefix.ProbeStation.forkTile (bitOf p) s b)
        (Tile.Construction.Family.OwnedFrame.turnJ (c.side + 2) yp) = _
      rw [continue_spell]
      exact Tile.Construction.Probe.ForwardChain.stationTile_face c.side _ yp
        (.resetStart (bitOf p) .continueKey)
        (fork_continue_output p s b hq)
        (by intro q he; cases he)

/-! 2. Genuine terminal completion -> installed seam fork -> actual apex. -/

theorem terminal_station_eq_seamFork
    (side : Fin 4) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool)
    (hq : (Tile.Construction.Prefix.ProbeState.step s b).2 = .done true) :
    stationTileS side
      (Tile.Construction.Prefix.ProbeStation.forkTile (bitOf p) s b) =
        Tile.Construction.FrameZero.ApexSeamRepair.seamFork (side + 2) (bitOf p) := by
  have hd :=
    (Tile.Construction.FrameZero.ProbeSemantics.terminalFork_finalFork_iff
      (bitOf p) s b).mpr hq
  unfold stationTileS renderS
  rw [Tile.Construction.FrameZero.Probe.repair, if_pos hd,
    Tile.Construction.Probe.P5StructuralForkIdentity.terminal_fork_physical _ _ _ hq]
  exact Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork (side + 2) (bitOf p)

theorem done_true_to_apex (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : Tile.Construction.Prefix.ProbeState.State)
        (b : Bool)
    (hq : (Tile.Construction.Prefix.ProbeState.step s b).2 = .done true) :
    Link hcode hseed
      (c.place (v + pos 31 1 0),
        stationTileS c.side
          (Tile.Construction.Prefix.ProbeStation.forkTile (bitOf p) s b))
      (c.place (v + pos 31 2 0),
        Tile.Construction.Intake.TailConcrete.apexTile c.side (bitOf p) 0) := by
  have he :
      (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir (c.side + 2)).opposite =
        Tile.Construction.Family.OwnedFrame.turnJ c.turn ym := by
    change (Tile.Construction.Family.OwnedFrame.turnJ (c.side + 2) yp).opposite =
      Tile.Construction.Family.OwnedFrame.turnJ (c.side + 2) ym
    exact (Tile.Construction.Family.OwnedFrame.turnJ_opp (c.side + 2) yp).symm
  obtain ⟨hfork, hapex⟩ :=
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork_bonds_apexHead c.side (bitOf p)
  refine ⟨(Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir (c.side + 2)).opposite,
    ?_, ?_⟩
  · change Position.translate
      (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir (c.side + 2)).opposite.step
      (c.place (v + pos 31 2 0)) = c.place (v + pos 31 1 0)
    rw [he, ← place_step, tail_parent_step]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel c.side (bitOf p),
      ?_, ?_, strength_pos _⟩
    · exact hapex
    · rw [Direction.opposite_opposite,
        terminal_station_eq_seamFork c.side p s b hq]
      exact hfork

/-! 3. Actual PROBE head51 final tile -> flipped-parity PROBE head LU. -/

private theorem head50_position (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Reset.TailHead.headSourceMove p (50 : Fin 51)).1 =
      pos (-1) 18 0 := by
  funext i
  fin_cases i <;> rfl

private theorem head50_launch (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.ProbeResetLN.typedFaces
      (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51)) zp =
      some (.launch (Tile.Construction.Reset.TailHead.parityBit p)) := by
  have hlast :
      ¬ (Tile.Construction.Reset.TailHead.headIndex (50 : Fin 51)).val + 1 <
        (Tile.Construction.Prefix.ProbeResetLN.points .head).length := by
    change ¬ 50 + 1 < (Tile.Construction.Prefix.ProbeResetLN.points .head).length
    rw [Tile.Construction.Reset.TailHead.sourceHead_length]
    omega
  change Tile.Construction.Prefix.ProbeResetLN.serialTile
    (Tile.Construction.Reset.TailHead.parityBit p) .head
    (Tile.Construction.Reset.TailHead.headIndex (50 : Fin 51)) zp = _
  simp only [Tile.Construction.Prefix.ProbeResetLN.serialTile, dif_neg hlast,
    Tile.Construction.Prefix.ProbeResetLN.finalDirection,
    Tile.Construction.Prefix.ProbeResetLN.finalPort, if_pos]

private theorem head_launch_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.ProbeResetLN.spell
      (.launch (Tile.Construction.Reset.TailHead.parityBit p)) =
    Tile.Construction.Prefix.ProbeReader.labelSpell
      (.north (.lo (bitOf p.flip) .head 3)) := by
  cases p <;> rfl

theorem head50_to_flipped_lu (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Link hcode hseed
      (c.place
        (v + (Tile.Construction.Reset.TailHead.headSourceMove p (50 : Fin 51)).1),
        renderS c.side
          (Tile.Construction.Reset.TailHead.headSourceMove p (50 : Fin 51)).2)
      (c.place (v + pos (-1) 18 1), luS c.side p.flip .head) := by
  refine ⟨Tile.Construction.Family.OwnedFrame.turnJ c.turn zm, ?_, ?_⟩
  · change Position.translate (Tile.Construction.Family.OwnedFrame.turnJ c.turn zm).step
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
    refine ⟨Tile.Construction.Frames.Frozen.label c.turn
      (Tile.Construction.Prefix.ProbeReader.labelSpell
        (.north (.lo (bitOf p.flip) .head 3))),
      ?_, ?_, strength_pos _⟩
    · change stationTileS c.side
        (Tile.Construction.Prefix.ProbeReader.rawTile
          (bitOf p.flip) .head false .lu)
        (Tile.Construction.Family.OwnedFrame.turnJ (c.side + 2) zm) = _
      exact Tile.Construction.Probe.ForwardChain.stationTile_face c.side _ zm
        (.north (.lo (bitOf p.flip) .head 3))
        (by rfl) (by intro q h; cases h)
    · rw [← Tile.Construction.Family.OwnedFrame.turnJ_opp]
      change renderS c.side
        (GlueLift.liftTile Tile.Construction.Prefix.ProbeResetLN.spell
          (Tile.Construction.Prefix.ProbeResetLN.typedFaces
            (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51))))
        (Tile.Construction.Family.OwnedFrame.turnJ (c.side + 2) zp) = _
      rw [← head_launch_spell]
      exact Tile.Construction.Reset.ForwardChain.installed_face c.side _ zp
        (.launch (Tile.Construction.Reset.TailHead.parityBit p)) (head50_launch p)

#print axioms done_false_to_tail
#print axioms terminal_station_eq_seamFork
#print axioms done_true_to_apex
#print axioms head50_to_flipped_lu
end
end Tile.Construction.Reset.ProbeResetSeams
