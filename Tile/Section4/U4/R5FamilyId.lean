/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Inventory

@[expose] public section


/-! Semantic IDs and frozen order of the 101 v7g U4 families.  These names
identify source families; they do not assert that a family value is installed. -/

set_option autoImplicit false

namespace Tile.Section4.U4.R5Inventory

inductive Fam where
  | bgate (frame : Fin 4)
  | bgateSide (side frame : Fin 4)
  | cbp (side : Fin 4)
  | cdprime (frame : Fin 4)
  | drp (frame : Fin 4)
  | f (frame : Fin 4)
  | fan (side : Fin 4)
  | fup (side : Fin 4)
  | leg (frame : Fin 4)
  | originGate (frame : Fin 4)
  | originProbeRace (frame : Fin 4)
  | originRetCd (frame : Fin 4)
  | originSeal (frame : Fin 4)
  | q6d (frame : Fin 4)
  | q6eStitch (frame : Fin 4)
  | q6e (frame : Fin 4)
  | race55 (frame : Fin 4)
  | ret (frame : Fin 4)
  | retSide (side : Fin 3) (frame : Fin 4)
  | seed
  | z10b (frame : Fin 4)
  deriving DecidableEq

def optionalFrame (stem : String) (j : Fin 4) : String :=
  if j.val = 0 then stem else stem ++ "_F" ++ toString j.val

def frozenName : Fam → String
  | .bgate j => "BGATE_F" ++ toString j.val
  | .bgateSide s j => "BGATE_SIDE" ++ toString s.val ++ "_F" ++ toString j.val
  | .cbp s => "CBP" ++ toString s.val
  | .cdprime j => optionalFrame "CDPRIME" j
  | .drp j => optionalFrame "DRP" j
  | .f j => "F" ++ toString j.val
  | .fan s => "FAN" ++ toString s.val
  | .fup s => "FUP" ++ toString s.val
  | .leg j => optionalFrame "LEG" j
  | .originGate j => "ORIGIN_E_GATE_F" ++ toString j.val
  | .originProbeRace j => "ORIGIN_E_PROBE_RACE_F" ++ toString j.val
  | .originRetCd j => "ORIGIN_E_RET_CD_F" ++ toString j.val
  | .originSeal j => "ORIGIN_E_SEAL_F" ++ toString j.val
  | .q6d j => if j.val = 0 then "Q6D" else "Q6D" ++ toString j.val
  | .q6eStitch j => "Q6ESTITCH_F" ++ toString j.val
  | .q6e j => optionalFrame "Q6E" j
  | .race55 j => optionalFrame "RACE55" j
  | .ret j => optionalFrame "RET" j
  | .retSide s j => optionalFrame ("RET_SIDE" ++ toString (s.val + 1)) j
  | .seed => "SEED"
  | .z10b j => optionalFrame "Z10B" j

def frames : List (Fin 4) := List.finRange 4
def retSides : List (Fin 3) := List.finRange 3

/-- The order in the frozen family census.  Q6E's F0 row precedes the stitch
rows, while its remaining frame rows follow them. -/
def famOrder : List Fam :=
  frames.map Fam.bgate ++
  frames.flatMap (fun s => frames.map (Fam.bgateSide s)) ++
  frames.map Fam.cbp ++
  frames.map Fam.cdprime ++
  frames.map Fam.drp ++
  frames.map Fam.f ++
  frames.map Fam.fan ++
  frames.map Fam.fup ++
  frames.map Fam.leg ++
  frames.map Fam.originGate ++
  frames.map Fam.originProbeRace ++
  frames.map Fam.originRetCd ++
  frames.map Fam.originSeal ++
  frames.map Fam.q6d ++
  [Fam.q6e 0] ++
  frames.map Fam.q6eStitch ++
  (frames.drop 1).map Fam.q6e ++
  frames.map Fam.race55 ++
  frames.map Fam.ret ++
  retSides.flatMap (fun s => frames.map (Fam.retSide s)) ++
  [Fam.seed] ++
  frames.map Fam.z10b

theorem famOrder_length : famOrder.length = 101 := by decide
theorem famOrder_nodup : famOrder.Nodup := by decide
theorem mem_famOrder (f : Fam) : f ∈ famOrder := by
  cases f with
  | bgate frame => fin_cases frame <;> decide +kernel
  | bgateSide side frame => fin_cases side <;> fin_cases frame <;> decide +kernel
  | cbp side => fin_cases side <;> decide +kernel
  | cdprime frame => fin_cases frame <;> decide +kernel
  | drp frame => fin_cases frame <;> decide +kernel
  | f frame => fin_cases frame <;> decide +kernel
  | fan side => fin_cases side <;> decide +kernel
  | fup side => fin_cases side <;> decide +kernel
  | leg frame => fin_cases frame <;> decide +kernel
  | originGate frame => fin_cases frame <;> decide +kernel
  | originProbeRace frame => fin_cases frame <;> decide +kernel
  | originRetCd frame => fin_cases frame <;> decide +kernel
  | originSeal frame => fin_cases frame <;> decide +kernel
  | q6d frame => fin_cases frame <;> decide +kernel
  | q6eStitch frame => fin_cases frame <;> decide +kernel
  | q6e frame => fin_cases frame <;> decide +kernel
  | race55 frame => fin_cases frame <;> decide +kernel
  | ret frame => fin_cases frame <;> decide +kernel
  | retSide side frame => fin_cases side <;> fin_cases frame <;> decide +kernel
  | seed => decide +kernel
  | z10b frame => fin_cases frame <;> decide +kernel

instance : Fintype Fam := Fintype.ofList famOrder mem_famOrder

theorem fam_card : Fintype.card Fam = 101 := by
  rw [← Finset.card_univ]
  have h : (Finset.univ : Finset Fam) = famOrder.toFinset := by
    ext f
    simp [mem_famOrder]
  rw [h, List.toFinset_card_of_nodup famOrder_nodup, famOrder_length]

#print axioms fam_card
#print axioms famOrder_length
#print axioms famOrder_nodup
#print axioms mem_famOrder

end Tile.Section4.U4.R5Inventory
