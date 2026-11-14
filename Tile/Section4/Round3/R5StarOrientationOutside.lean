/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOrientationProjection

@[expose] public section


/-!
# Orientation: tiles outside the cone need no contact law of their own

The certificate of `docs/r5-orientation-close-plan.md` §1 is built from a **cone**: a carrier
`X` of nonblank U* tiles, each with one designated input face `input t`.  Every tile of `X` gets
the singleton `{input t}`; every other tile gets all its nonblank faces except those excluded by
`Ex` (the plan excludes a `zp` face carrying a `portP` label, for the seed base clauses).

The cone's obligation is its **whole-U\* law** (`ConeLaw`), the checked shape of
`R5StarRetContactRun.ret_positive_contact` and `R5StarRaceContact.*_positive_contact`: a
positive bond of a cone tile with any U* tile is on its input face, or the partner is a cone
tile whose input is the opposite face.

`contact`: given the cone law and the compatibility `ExOK` of the exclusion, **every** role of
the certificate satisfies `PaperStatic.Valid.contact`, including every role of a tile outside
the cone.  For an outside tile `t` bonded to `u` across `e ≠ pred`:

* `u` outside the cone: `e.opposite` is a nonblank face of `u`, hence a predecessor of `u`;
* `u` in the cone: the cone law of `u`, applied to the reversed bond (`bond_symm`), says that
  `e.opposite` is the input of `u`, because `t` is not a cone tile.

So the partner side of a bond between an outside producer and a cone tile is discharged by the
cone tile's own whole-U* law; no fibre of the outside tile's labels is needed.  This settles, for
this certificate, the rows that the orientation plan keeps outside the cone: the RACE55 fork
(`Race55Source.Role.fork`, three ports), the standalone CDPRIME string and the original native
RET rows (`ReturnStructural.native255`).  They need no family law unless some cone law names one
of them as a child, in which case it belongs to the cone and its law is that family's
obligation.  The checked contacts between them and cone tiles (CDPRIME `stop` → ordinary BGATE
input, the fork's reset face → the apex head input `θ(ym)`) are on the cone tile's input face,
as the cone law requires.

`nonblank_pred`, `coverage` and `head` are the other three `Valid` clauses for this
certificate, from their direct premises.  The two seed-base clauses are not treated here.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationOutside

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5StarOutgoingSource.PaperStatic

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory R5StarConstruction.simulator

/-- A positive bond read from the other side. -/
theorem bond_symm (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength R5Platform.glue.interactionLaw u v e) :
    0 < bondStrength R5Platform.glue.interactionLaw v u e.opposite := by
  change 0 < R5Platform.glue.bond (u e) (v e.opposite) at h
  change 0 < R5Platform.glue.bond (v e.opposite) (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

/-- A U* tile with a nonblank face is a certificate tile. -/
theorem mem_nonblank {u : PhysicalTile 3 String} (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    {e : Direction 3} {l : String} (he : u e = some l) : u ∈ nonblankStock :=
  (R5StarOrientationProjection.mem_nonblankStock_iff u).mpr
    ⟨hu, R5StarOrientationProjection.nonblank_of_face u e l he⟩

theorem tile_stock (t : R5StarOutgoingSource.PaperStatic.Tile) :
    t.val ∈ DelayDepositRepairStock.starInventory.stock :=
  ((R5StarOrientationProjection.mem_nonblankStock_iff t.val).mp t.property).1

section Cone

variable (X : R5StarOutgoingSource.PaperStatic.Tile → Prop)
  (input : R5StarOutgoingSource.PaperStatic.Tile → Direction 3)
  (Ex : R5StarOutgoingSource.PaperStatic.Tile → Direction 3 → Prop)

/-- **The cone certificate**: singleton input on the cone, all non-excluded nonblank faces
elsewhere. -/
noncomputable def certificate : Certificate := by
  classical
  exact ⟨fun t => if X t then {input t}
    else Finset.univ.filter fun d => (t.val d).isSome = true ∧ ¬ Ex t d⟩

theorem mem_predecessors (t : R5StarOutgoingSource.PaperStatic.Tile) (d : Direction 3) :
    d ∈ (certificate X input Ex).predecessors t ↔
      (X t ∧ d = input t) ∨ (¬ X t ∧ (t.val d).isSome = true ∧ ¬ Ex t d) := by
  classical
  unfold certificate
  by_cases h : X t
  · simp only [if_pos h, Finset.mem_singleton]
    exact ⟨fun hd => Or.inl ⟨h, hd⟩, fun hd => hd.elim (fun hd => hd.2) (fun hd => absurd h hd.1)⟩
  · simp only [if_neg h, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hd => Or.inr ⟨h, hd⟩, fun hd => hd.elim (fun hd => absurd hd.1 h) (fun hd => hd.2)⟩

/-- **The whole-U\* cone law**, the checked shape of the family contact theorems: a positive
bond of a cone tile is on its input, or with a cone tile on that tile's input. -/
def ConeLaw : Prop :=
  ∀ t : R5StarOutgoingSource.PaperStatic.Tile, X t →
    ∀ (u : PhysicalTile 3 String) (e : Direction 3),
      u ∈ DelayDepositRepairStock.starInventory.stock →
      0 < bondStrength R5Platform.glue.interactionLaw t.val u e →
        e = input t ∨ ∃ hu : u ∈ nonblankStock, X ⟨u, hu⟩ ∧ e.opposite = input ⟨u, hu⟩

/-- The exclusion never removes the face through which two outside tiles bond. -/
def ExOK : Prop :=
  ∀ (t u : R5StarOutgoingSource.PaperStatic.Tile) (e : Direction 3), ¬ X t → ¬ X u →
    0 < bondStrength R5Platform.glue.interactionLaw t.val u.val e → ¬ Ex u e.opposite

/-- **Contact for every role**, inside and outside the cone, from the cone law alone. -/
theorem contact (hlaw : ConeLaw X input) (hex : ExOK X Ex)
    (role : Role (certificate X input Ex)) (tile : PhysicalTile 3 String) (direction : Direction 3)
    (hstock : tile ∈ DelayDepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (tileOf role) tile direction) :
    (direction = pred role ∧ Prev role tile) ∨
      ∃ child : Role (certificate X input Ex), tile = tileOf child ∧
        direction.opposite = pred child := by
  obtain ⟨label, hX, hT⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  have hnb : tile ∈ nonblankStock := mem_nonblank hstock hT
  have hprev : direction = pred role → (direction = pred role ∧ Prev role tile) := by
    intro hd
    refine ⟨hd, hstock, label, ?_, ?_⟩
    · rw [← hd]; exact hX
    · rw [← hd]; exact hT
  have hchild : direction.opposite ∈ (certificate X input Ex).predecessors ⟨tile, hnb⟩ →
      ∃ child : Role (certificate X input Ex), tile = tileOf child ∧
        direction.opposite = pred child :=
    fun h => ⟨⟨⟨tile, hnb⟩, ⟨direction.opposite, h⟩⟩, rfl, rfl⟩
  obtain ⟨t, d, hd⟩ := role
  change t.val direction = some label at hX
  change 0 < bondStrength R5Platform.glue.interactionLaw t.val tile direction at hpos
  rcases (mem_predecessors X input Ex t d).mp hd with ⟨hXt, hdi⟩ | ⟨hXt, -, -⟩
  · rcases hlaw t hXt tile direction hstock hpos with h | ⟨_, hXu, hin⟩
    · exact Or.inl (hprev (h.trans hdi.symm))
    · exact Or.inr (hchild ((mem_predecessors X input Ex _ _).mpr (Or.inl ⟨hXu, hin⟩)))
  · by_cases hdir : direction = d
    · exact Or.inl (hprev hdir)
    · right
      apply hchild
      by_cases hXu : X ⟨tile, hnb⟩
      · rcases hlaw ⟨tile, hnb⟩ hXu t.val direction.opposite (tile_stock t)
          (bond_symm _ _ _ hpos) with h | ⟨_, hXt', -⟩
        · exact (mem_predecessors X input Ex _ _).mpr (Or.inl ⟨hXu, h⟩)
        · exact absurd hXt' hXt
      · refine (mem_predecessors X input Ex _ _).mpr (Or.inr ⟨hXu, ?_, ?_⟩)
        · change (tile direction.opposite).isSome = true
          rw [hT]; rfl
        · exact hex t ⟨tile, hnb⟩ direction hXt hXu hpos

/-- Every predecessor face is nonblank, given that every cone input is nonblank. -/
theorem nonblank_pred (hin : ∀ t, X t → (t.val (input t)).isSome = true)
    (role : Role (certificate X input Ex)) :
    ∃ label : String, tileOf role (pred role) = some label := by
  obtain ⟨t, d, hd⟩ := role
  change ∃ label : String, t.val d = some label
  rcases (mem_predecessors X input Ex t d).mp hd with ⟨hXt, rfl⟩ | ⟨-, hs, -⟩
  · exact Option.isSome_iff_exists.mp (hin t hXt)
  · exact Option.isSome_iff_exists.mp hs

/-- Every tile has a predecessor, given one non-excluded nonblank face off the cone. -/
theorem coverage (hcov : ∀ t, ¬ X t → ∃ d, (t.val d).isSome = true ∧ ¬ Ex t d)
    (t : R5StarOutgoingSource.PaperStatic.Tile) :
    ((certificate X input Ex).predecessors t).Nonempty := by
  by_cases hXt : X t
  · exact ⟨input t, (mem_predecessors X input Ex t _).mpr (Or.inl ⟨hXt, rfl⟩)⟩
  · obtain ⟨d, hs, hn⟩ := hcov t hXt
    exact ⟨d, (mem_predecessors X input Ex t _).mpr (Or.inr ⟨hXt, hs, hn⟩)⟩

/-- The HEAD clause from cone heads with input `zm`. -/
theorem head (hhead : ∀ (parity : Bool) (turn : Fin 4), ∃ t, X t ∧
      t.val = ordinaryHead parity turn ∧ input t = Tile.Checker.TreeStock.zm)
    (parity : Bool) (turn : Fin 4) :
    ∃ role : Role (certificate X input Ex), tileOf role = ordinaryHead parity turn ∧
      pred role = Tile.Checker.TreeStock.zm := by
  obtain ⟨t, hXt, ht, hi⟩ := hhead parity turn
  exact ⟨⟨t, ⟨input t, (mem_predecessors X input Ex t _).mpr (Or.inl ⟨hXt, rfl⟩)⟩⟩, ht, hi⟩

end Cone

end Tile.Section4.Round3.R5StarOrientationOutside

#print axioms Tile.Section4.Round3.R5StarOrientationOutside.bond_symm
#print axioms Tile.Section4.Round3.R5StarOrientationOutside.mem_predecessors
#print axioms Tile.Section4.Round3.R5StarOrientationOutside.contact
#print axioms Tile.Section4.Round3.R5StarOrientationOutside.nonblank_pred
#print axioms Tile.Section4.Round3.R5StarOrientationOutside.coverage
#print axioms Tile.Section4.Round3.R5StarOrientationOutside.head
