/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverReturnGenerated
public import Tile.Section4.U4.ReturnSourceLabel
public import Tile.Section4.U4.ReturnBodyGrammar
public import Mathlib.Tactic

@[expose] public section


/-! The public RET spellings now arise from the body grammar.
The numeric physical rows remain owned by PassDriverReturnGenerated.
The centre override and every ordered label/role index are preserved. -/

set_option autoImplicit false

namespace Tile.Section4.U4.ReturnRoleData

open Tile.Section4.U4.ReturnSource

def centreIndex : Fin 290 := ⟨1, by omega⟩

def decodeNonCentre (i : Fin 290) : NonCentreLabel :=
  if i.val < 2 then .prbClimb
  else if i.val < 289 then .retWire (ReturnBodyGrammar.bodyAt i.val).spell
  else .seedLink

theorem decodeNonCentre_eq_prbClimb_iff (i : Fin 290) :
    decodeNonCentre i = NonCentreLabel.prbClimb ↔ i.val < 2 := by
  unfold decodeNonCentre
  split_ifs <;> simp_all

/-- Every emitted wire body comes from the source grammar. -/
theorem decodeNonCentre_wire_image (i : Fin 290) (body : String)
    (h : decodeNonCentre i = NonCentreLabel.retWire body) :
    ∃ b : ReturnBodyGrammar.Body, body = b.spell := by
  unfold decodeNonCentre at h
  split_ifs at h
  exact ⟨ReturnBodyGrammar.bodyAt i.val,
    (NonCentreLabel.retWire.inj h).symm⟩

def decode (i : Fin 290) : SourceLabel :=
  ReturnSource.decodeWith centreIndex decodeNonCentre i

def labelName (i : Fin 290) : String := (decode i).spell

theorem decode_eq_centre_iff (i : Fin 290) :
    decode i = SourceLabel.centre ↔ i = centreIndex := by
  exact ReturnSource.decodeWith_eq_centre_iff centreIndex decodeNonCentre i

def syntheticCD : List (Fin 305) := [⟨66, by omega⟩, ⟨67, by omega⟩, ⟨102, by omega⟩, ⟨103, by omega⟩, ⟨104, by omega⟩, ⟨105, by omega⟩, ⟨106, by omega⟩, ⟨107, by omega⟩, ⟨108, by omega⟩, ⟨142, by omega⟩, ⟨143, by omega⟩, ⟨158, by omega⟩, ⟨159, by omega⟩, ⟨160, by omega⟩, ⟨161, by omega⟩, ⟨164, by omega⟩, ⟨212, by omega⟩, ⟨213, by omega⟩, ⟨214, by omega⟩, ⟨215, by omega⟩, ⟨216, by omega⟩, ⟨217, by omega⟩, ⟨218, by omega⟩, ⟨219, by omega⟩, ⟨220, by omega⟩, ⟨221, by omega⟩, ⟨222, by omega⟩, ⟨223, by omega⟩, ⟨224, by omega⟩, ⟨225, by omega⟩, ⟨226, by omega⟩, ⟨227, by omega⟩, ⟨228, by omega⟩, ⟨229, by omega⟩, ⟨230, by omega⟩, ⟨231, by omega⟩, ⟨232, by omega⟩, ⟨233, by omega⟩, ⟨234, by omega⟩, ⟨235, by omega⟩, ⟨236, by omega⟩, ⟨237, by omega⟩, ⟨238, by omega⟩, ⟨239, by omega⟩, ⟨240, by omega⟩, ⟨241, by omega⟩, ⟨242, by omega⟩, ⟨243, by omega⟩, ⟨244, by omega⟩, ⟨245, by omega⟩]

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

theorem RepairSpan.rows_ge (r : RepairSpan) (i : Fin 305)
    (hi : i ∈ r.rows) : 2 ≤ i.val := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
  have := r.first_ge
  change 2 ≤ r.first + j.val
  omega

theorem emitRepair_ge (rs : List RepairSpan) (i : Fin 305)
    (hi : i ∈ emitRepair rs) : 2 ≤ i.val := by
  obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hi
  exact r.rows_ge i hr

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

def ain0 : Fin 305 := ⟨199, by omega⟩

end Tile.Section4.U4.ReturnRoleData

#print axioms Tile.Section4.U4.ReturnRoleData.decodeNonCentre_eq_prbClimb_iff
#print axioms Tile.Section4.U4.ReturnRoleData.decodeNonCentre_wire_image
#print axioms Tile.Section4.U4.ReturnRoleData.decode_eq_centre_iff
#print axioms Tile.Section4.U4.ReturnRoleData.RepairSpan.rows_ge
#print axioms Tile.Section4.U4.ReturnRoleData.emitRepair_ge
