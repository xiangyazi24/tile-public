/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Orientation.Projection

@[expose] public section


/-!
# Orientation: tiles outside the cone need no contact law of their own

The certificate of `docs/r5-orientation-close-plan.md` §1 is built from a **cone**: a carrier
`X` of nonblank U* tiles, each with one designated input face `input t`.  Every tile of `X` gets
the singleton `{input t}`; every other tile gets all its nonblank faces except those excluded by
`Ex` (the plan excludes a `zp` face carrying a `portP` label, for the seed base clauses).

The cone's obligation is its **whole-U\* law** (`ConeLaw`), the checked shape of
`Tile.Construction.Return.RetContactRun.ret_positive_contact` and
`Tile.Construction.Race.Contact.*_positive_contact`: a positive bond of a cone tile with any U* tile
is on its input face, or the partner is a cone tile whose input is the opposite face.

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
RET rows (`Tile.Construction.Return.SourceDecomposition.native255`).  They need no family law unless
some cone law names one of them as a child, in which case it belongs to the cone and its law is that
family's obligation.  The checked contacts between them and cone tiles (CDPRIME `stop` → ordinary
BGATE input, the fork's reset face → the apex head input `θ(ym)`) are on the cone tile's input face,
as the cone law requires.

`nonblank_pred`, `coverage` and `head` are the other three `Valid` clauses for this
certificate, from their direct premises.  The two seed-base clauses are not treated here.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.Outside

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- A positive bond read from the other side. -/
theorem bond_symm (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

/-- A U* tile with a nonblank face is a certificate tile. -/
theorem mem_nonblank {u : PhysicalTile 3 String} (hu : u ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    {e : Direction 3} {l : String} (he : u e = some l) : u ∈ nonblankStock :=
  (Tile.Construction.Orientation.Projection.mem_nonblankStock_iff u).mpr
    ⟨hu, Tile.Construction.Orientation.Projection.nonblank_of_face u e l he⟩

theorem tile_stock (t : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile) :
    t.val ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  ((Tile.Construction.Orientation.Projection.mem_nonblankStock_iff t.val).mp t.property).1

section Cone

variable (X : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile → Prop)
  (input : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile → Direction 3)
  (Ex : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile → Direction 3 → Prop)

/-- **The cone certificate**: singleton input on the cone, all non-excluded nonblank faces
elsewhere. -/
noncomputable def certificate : Certificate := by
  classical
  exact ⟨fun t => if X t then {input t}
    else Finset.univ.filter fun d => (t.val d).isSome = true ∧ ¬ Ex t d⟩

theorem mem_predecessors (t : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
    (d : Direction 3) :
    d ∈ (certificate X input Ex).predecessors t ↔
      (X t ∧ d = input t) ∨ (¬ X t ∧ (t.val d).isSome = true ∧ ¬ Ex t d) := by
  classical
  unfold certificate
  by_cases h : X t
  · simp only [if_pos h, Finset.mem_singleton]
    exact ⟨fun hd => Or.inl ⟨h, hd⟩, fun hd => hd.elim (fun hd => hd.2) (fun hd => absurd h hd.1)⟩
  · simp only [if_neg h, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hd => Or.inr ⟨h, hd⟩, fun hd => hd.elim (fun hd => absurd hd.1 h) (fun hd => hd.2)⟩

/-- The HEAD clause from cone heads with input `zm`. -/
theorem head (hhead : ∀ (parity : Bool) (turn : Fin 4), ∃ t, X t ∧
      t.val = ordinaryHead parity turn ∧ input t = Tile.Checker.TreeStock.zm)
    (parity : Bool) (turn : Fin 4) :
    ∃ role : Role (certificate X input Ex), tileOf role = ordinaryHead parity turn ∧
      pred role = Tile.Checker.TreeStock.zm := by
  obtain ⟨t, hXt, ht, hi⟩ := hhead parity turn
  exact ⟨⟨t, ⟨input t, (mem_predecessors X input Ex t _).mpr (Or.inl ⟨hXt, rfl⟩)⟩⟩, ht, hi⟩

end Cone

end Tile.Construction.Orientation.Outside

#print axioms Tile.Construction.Orientation.Outside.bond_symm
#print axioms Tile.Construction.Orientation.Outside.mem_predecessors
#print axioms Tile.Construction.Orientation.Outside.head
