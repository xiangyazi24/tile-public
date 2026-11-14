/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5ExemptWorld
import Tile.Section4.Round3.R5FanStructuralJ
import Tile.Section4.Round3.R5GateFibre4
import Tile.Section4.Round3.R5NativeIntakeSeparation
import Tile.Section4.Round3.R5P5InTailNative
import Tile.Section4.Round3.R5Q6NativeSpell
import Tile.Section4.Round3.R5SelectShapeFacts
import Tile.Section4.Round3.R5StrongSelected2
import Tile.Section4.Round3.Q6serChainMaterial
import Tile.Section4.Round3.R5NativeWritersFull
import Tile.Section4.Round3.ProbeRowTransport


set_option autoImplicit false


namespace Tile.Section4.Round3.Intake


open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.Round3.R5ServiceInstallLayout (incoming Payload)
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.R5FamNativeIntake (laneF laneFrame)
open Tile.Section4.Round3.R5ServiceSeam (recvCell)
open Tile.Section4.Round3.PassDriverChain (cp)
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.Q6serGen (qInitial qtemplate labelCount)
open Tile.Section4.U4 (FrameAction)
open Tile.Section4.Round3.QT (rhoPow)


noncomputable section


variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Section4.U4.R5Platform.platform
    Tile.Section4.U4.R5Platform.tileIndex code hcode)


/-! 1. Exact world/source correspondence. -/


/-- Extract the real generated row, not an arbitrary stock row. The tile
    equality is part of the conclusion; a position-only qSchedule_geometry
    lemma would lose the information needed by rawShape_of_row. -/
private theorem source_row
    (C : Nat) (w : List Bool)
    (src : P5LawU.refP5.Placement)
    (h : src ∈ Q6serChainMaterial.qSchedule P5LawU.refP5 C w) :
    ∃ t ∈ PassDriverQ6ser.q6serDriver.stations qInitial w,
      ∃ ent ∈ qtemplate t.1 t.2.1,
        src.position =
          cp ((C : ℤ) + 1 - t.2.2.length)
            (ProbeRowReset.posCell ent.1) ∧
        src.tile = Q6serGen.stock.tileAt
          (N := labelCount) ent.2 := by
  unfold Q6serChainMaterial.qSchedule
    Q6serChainMaterial.qDriver at h
  erw [ProbeRowTransport.offset_passSchedule] at h
  obtain ⟨src0, hs0, rfl⟩ := List.mem_map.mp h
  obtain ⟨t, ht, move, hm, rfl⟩ :=
    (PassDriverQ6ser.q6serDriver.mem_passSchedule
      P5LawU.refP5 qInitial w src0).mp hs0
  change move ∈ (qtemplate t.1 t.2.1).map
    (Q6serGen.stock.decode (N := labelCount)) at hm
  obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp hm
  refine ⟨t, ht, ent, hent, ?_, rfl⟩
  change Position.translate (Q6serRetFrame.qFrame C)
    (Position.translate
      (PassDriverQ6ser.q6serDriver.origin t.2.2.length) ent.1) =
    cp ((C : ℤ) + 1 - t.2.2.length)
      (ProbeRowReset.posCell ent.1)
  exact Q6serChainMaterial.q_station_frame C t.2.2.length ent.1


/-! 2. Frozen-face and position transport, independent of any row. -/


private theorem z_fixed (n : Nat) (e : Edge) :
    (laneFrame n e).σ zp = zp := by
  rcases e with ⟨b, j⟩
  fin_cases j <;> rfl


private theorem low_faces (raw : PhysicalTile 3 (Fin labelCount))
    (h : raw xp = none ∧ raw ym = none ∧
      raw zm = none ∧ raw zp = none)
    (d : Direction 3) (hd : raw d ≠ none) :
    d = xm ∨ d = yp := by
  rcases d with ⟨axis,sgn⟩
  fin_cases axis <;> cases sgn <;>
    simp_all [xm, xp, ym, yp, zm, zp]


private theorem high_faces (raw : PhysicalTile 3 (Fin labelCount))
    (h : raw xp = none ∧ raw yp = none ∧
      raw zm = none ∧ raw zp = none)
    (d : Direction 3) (hd : raw d ≠ none) :
    d = xm ∨ d = ym := by
  rcases d with ⟨axis,sgn⟩
  fin_cases axis <;> cases sgn <;>
    simp_all [xm, xp, ym, yp, zm, zp]


/-! 3. The bridge and the (previously conditional) headline. -/


end
end Tile.Section4.Round3.Intake

