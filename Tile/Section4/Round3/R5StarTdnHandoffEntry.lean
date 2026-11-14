/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarHandoffEntryGeometry
import Tile.Section4.Round3.R5StarReceiverInput

/-! Actual handoffs into TDN enter the original source at its entry.
The source classifier leaves exactly TDN-route and TRAVEL-route parents;
both have checked full-position entry geometry. No general handoff claim
or future registration is assumed. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarTdnHandoffEntry

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarSource R5StarOutgoingSource
open R5StarAdm0.SourceMaterial
noncomputable section

/-- Every actual source successor whose handoff target is a TDN context
is an entry source. The parent is its actual last emitted tile and the
child its actual first tile. -/
theorem tdn_handoff_entry
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1}
    (before after : Occurrence)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val + 1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0)
    {j : Fin 12} {p : Bool} (hkind : after.source.context.kind = .tdn j p) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rcases R5StarReceiverInput.handoff_tdn htarget hkind with
    ⟨w,pass,q,hs,-⟩ | ⟨w,par,mode,key,live,hs,-,-⟩
  · exact R5StarHandoffEntryGeometry.tdn_handoff_entry before after hs
      hsuccessor htarget hlast hfirst
  · exact R5StarHandoffEntryGeometry.travel_handoff_entry before after hs
      hsuccessor htarget hlast hfirst

end
end Tile.Section4.Round3.R5StarTdnHandoffEntry

#check @Tile.Section4.Round3.R5StarTdnHandoffEntry.tdn_handoff_entry
#print axioms Tile.Section4.Round3.R5StarTdnHandoffEntry.tdn_handoff_entry
