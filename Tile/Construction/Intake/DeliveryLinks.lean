/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Tower.History
public import Tile.Construction.Progress.FirstMissing
public import Tile.Construction.Family.OwnedFrame
public import Tile.Construction.Intake.DeliveryLinkTypes

@[expose] public section


/-!
# Positive links of a prospective script (transport proof §2.4, `ScriptParents`)

`ScriptParents` (`docs/r5-transport-proof.md` §2.4; `docs/r5-colored-one-step-proof.md` §4.5)
asks that every entry of the delivery list have an earlier positive parent: an earlier entry,
or a tile of the actual state `G`, on a face neighbour with a positive bond.  This module fixes
the generic interface the family proofs feed:

* `SLink a b`: `a` lies on a face neighbour of `b` with a positive bond of the repaired glue
  (`b` the child);
* `Linked ctx l`: every entry of `l` links to an earlier entry of `l` or to an entry satisfying
  `ctx`; `Linked.append` composes pieces, `Serial` / `linked_of_serial` handle a serial chain;
* `parentAt_of_linked`: with `ctx a := X a.1 = some a.2`, every entry has `ParentAt` in the
  repaired simulator (temperature one);
* `frame_sLink`: a face match of two raw source tiles survives a native frame placement with
  the frozen frame of the same turn.
-/

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History

/-! ## 2. `ParentAt` in the repaired simulator -/

/-- **Linked entries have parents**: with the actual state as context, every entry of a linked
list has `ParentAt` in the repaired simulator. -/
theorem parentAt_of_linked (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (X : RawAssembly 3 (GluePort String)) (l : List Move)
    (h : Linked (fun a => X a.1 = some a.2) l) (i : Fin l.length) :
    Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) X l i := by
  have hglue : (simulator code hcode hseed).glue = Tile.Construction.Platform.TileNumbering.glue :=
    Tile.Construction.Platform.Construction.simulator_glue code hcode hseed 0 []
  have htemp : (simulator code hcode hseed).temperature = 1 :=
    Tile.Construction.Platform.Construction.simulator_temperature code hcode hseed 0 []
  rcases h i with ⟨j, hj, e, hpos, hb⟩ | ⟨a, ha, e, hpos, hb⟩
  · refine ⟨e, (l.get j).2, ?_, Or.inl ⟨j, hj, hpos.symm, rfl⟩⟩
    rw [htemp, hglue]; exact hb
  · refine ⟨e, a.2, ?_, Or.inr ?_⟩
    · rw [htemp, hglue]; exact hb
    · rw [hpos]; exact ha

end Tile.Construction.Intake.DeliveryLinks

#print axioms Tile.Construction.Intake.DeliveryLinks.sLink_of_port
#print axioms Tile.Construction.Intake.DeliveryLinks.Linked.append
#print axioms Tile.Construction.Intake.DeliveryLinks.linked_of_serial
#print axioms Tile.Construction.Intake.DeliveryLinks.Serial.append
#print axioms Tile.Construction.Intake.DeliveryLinks.Serial.take
#print axioms Tile.Construction.Intake.DeliveryLinks.parentAt_of_linked
#print axioms Tile.Construction.Intake.DeliveryLinks.place_step
#print axioms Tile.Construction.Intake.DeliveryLinks.frame_sLink
