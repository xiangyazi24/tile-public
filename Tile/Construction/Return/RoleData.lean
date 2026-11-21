/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.Generated
public import Tile.Construction.Return.SourceLabel
public import Tile.Construction.Return.BodyGrammar
public import Mathlib.Tactic

@[expose] public section


/-! The public RET spellings now arise from the body grammar.
The numeric physical rows remain owned by Tile.Construction.Return.Generated.
The centre override and every ordered label/role index are preserved. -/

set_option autoImplicit false

namespace Tile.Construction.Return.RoleData

open Tile.Construction.Return.Source

def centreIndex : Fin 290 := ⟨1, by omega⟩

def decodeNonCentre (i : Fin 290) : NonCentreLabel :=
  if i.val < 2 then .prbClimb
  else if i.val < 289 then .retWire (Tile.Construction.Return.BodyGrammar.bodyAt i.val).spell
  else .seedLink

def decode (i : Fin 290) : SourceLabel :=
  Tile.Construction.Return.Source.decodeWith centreIndex decodeNonCentre i

def labelName (i : Fin 290) : String := (decode i).spell

theorem decode_eq_centre_iff (i : Fin 290) :
    decode i = SourceLabel.centre ↔ i = centreIndex := by
  exact Tile.Construction.Return.Source.decodeWith_eq_centre_iff centreIndex decodeNonCentre i


/-- Consecutive repaired row indices, all beyond the RET_START row. -/
structure RepairSpan where
  first : Nat
  count : Nat
  first_ge : 2 ≤ first
  in_stock : first + count ≤ 305

def RepairSpan.rows (r : RepairSpan) : List (Fin 305) :=
  List.ofFn fun j : Fin r.count =>
    ⟨r.first + j.val, by have := j.isLt; have := r.in_stock; omega⟩

def emitRepair (rs : List RepairSpan) : List (Fin 305) :=
  rs.flatMap RepairSpan.rows

def walkSpans : List RepairSpan :=
  [⟨2, 49, by omega, by omega⟩,
   ⟨61, 1, by omega, by omega⟩,
   ⟨63, 3, by omega, by omega⟩,
   ⟨68, 1, by omega, by omega⟩,
   ⟨73, 29, by omega, by omega⟩,
   ⟨140, 2, by omega, by omega⟩,
   ⟨148, 10, by omega, by omega⟩,
   ⟨162, 2, by omega, by omega⟩,
   ⟨168, 44, by omega, by omega⟩,
   ⟨295, 1, by omega, by omega⟩,
   ⟨297, 3, by omega, by omega⟩]

def cSpans : List RepairSpan :=
  [⟨66, 2, by omega, by omega⟩,
   ⟨102, 6, by omega, by omega⟩,
   ⟨158, 2, by omega, by omega⟩,
   ⟨164, 1, by omega, by omega⟩,
   ⟨212, 2, by omega, by omega⟩]

def dSpans : List RepairSpan :=
  [⟨108, 1, by omega, by omega⟩,
   ⟨142, 2, by omega, by omega⟩,
   ⟨160, 2, by omega, by omega⟩,
   ⟨214, 32, by omega, by omega⟩]

def walk11Continuation : List (Fin 305) := emitRepair walkSpans

def realC : List (Fin 305) := emitRepair cSpans

def realD : List (Fin 305) := emitRepair dSpans

/-- The synthetic C/D rows removed from the native stock: the repaired `C` rows and `D` rows. -/
def syntheticCD : List (Fin 305) := realC ++ realD

def ain0 : Fin 305 := ⟨199, by omega⟩

end Tile.Construction.Return.RoleData

#print axioms Tile.Construction.Return.RoleData.decode_eq_centre_iff
