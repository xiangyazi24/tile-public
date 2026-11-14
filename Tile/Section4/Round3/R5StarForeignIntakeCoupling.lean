/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarSourceAncestry
import Tile.Section4.Round3.R5StarCaseClaimNoEntry
import Tile.Section4.Round3.R5StarSenderOutputs
import Tile.Section4.Round3.R5StarCleanRoot
import Tile.Section4.Round3.R5StarDeliveryGeometry

/-! Actual dispatch roots retain a claim context through their registered
SELECT TAKE and the C'/D' ancestor. Only the ancestor relations supplied by
source ancestry are used; the selected-root binding does not assert that
the TAKE or claim is a raw ancestor of the dispatch occurrence. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarForeignIntakeCoupling
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarOutgoingSource
noncomputable section
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section History
variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw)

/-- The actual TAKE binding of a root supplies an actual claim of the same
sender, and preserves the receiver context's SELECT side. -/
theorem selected_root_claim_side (child : history.NonseedOccurrence) (root : Dispatch.Root)
    (hbind : SelectedRootBinding ancestry.registration child root) :
    ∃ (claim : history.NonseedOccurrence) (c : ReceiverContext code),
      (ancestry.registration claim).source=.receiver c .claim ∧
      c.receiver=root.word.sender ∧ root.side=c.selectSide := by
  obtain ⟨selected,terminal,role,final,lastChoice,hselected,hearlier,hterminal,
    hselect,hreturn,htake,hword,hprefix,houtput,hextra,hlast,howner,hside,hrest⟩ := hbind
  obtain ⟨src,c,index,hanc,hcd,hwordC,hsideC,hoddC,hframeC⟩ :=
    R5StarSourceAncestry.select_station_ancestor ancestry selected role (some root.selected) hselect
  obtain ⟨claim,hclaimAnc,hclaim⟩ :=
    R5StarSourceAncestry.claim_ancestor ancestry src c (.cd index) hcd trivial
  refine ⟨claim,c,hclaim,?_,hside.symm.trans hsideC⟩
  have hsender : role.word.sender=c.receiver := congrArg WordVersion.sender hwordC
  exact hsender.symm.trans howner

/-- Every actual registered dispatch carries the precise side of its
actual sender claim context, without an added ancestry premise. -/
theorem registered_dispatch_claim_side (child : history.NonseedOccurrence)
    (dispatch : Dispatch.Occurrence)
    (hreg : (ancestry.registration child).source=.dispatch dispatch) :
    ∃ (claim : history.NonseedOccurrence) (c : ReceiverContext code),
      (ancestry.registration claim).source=.receiver c .claim ∧
      c.receiver=dispatch.source.root.word.sender ∧ dispatch.source.root.side=c.selectSide :=
  selected_root_claim_side ancestry child dispatch.source.root (ancestry.selected_root child dispatch hreg)

/-- Keep the actual registered dispatch witness when extracting an outgoing
chain root. An arbitrary root satisfying O_at is not substituted for it. -/
theorem registered_outgoing_dispatch (child : history.NonseedOccurrence)
    (x : Occurrence) (hreg : (ancestry.registration child).source=.outgoing x) :
    ∃ (src : history.NonseedOccurrence) (dispatch : Dispatch.Occurrence) (bay : Fin 3),
      (ancestry.registration src).source=.dispatch dispatch ∧
      R5StarSourceAncestry.Anc raw src child ∧ history.rank src<history.rank child ∧
      R5StarOutgoingEnvelope.O_at code hcode hseed dispatch.source.root bay x := by
  obtain ⟨ρ,bay,src,dispatch,hsrc,hroot,hanc,hlt,hO⟩ := R5StarSenderOutputs.outgoing_O
    (R5StarCleanRoot.chainFacts code hcode hseed) ancestry child x hreg
  obtain ⟨b,hbay,hO,hout⟩ := hO
  refine ⟨src,dispatch,b,hsrc,hanc,hlt,?_⟩
  rw [hroot]
  exact hO

end History

/-- Actual dispatch roots of one sender have the same side because their
registered claim contexts are equal in the same finite history. -/
theorem registered_dispatch_side_unique
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    (child₁ child₂ : (SourceHistory.finite placements run).NonseedOccurrence)
    (d₁ d₂ : Dispatch.Occurrence)
    (h₁ : (ancestry.registration child₁).source=.dispatch d₁)
    (h₂ : (ancestry.registration child₂).source=.dispatch d₂)
    (howner : d₁.source.root.word.sender=d₂.source.root.word.sender) :
    d₁.source.root.side=d₂.source.root.side := by
  obtain ⟨claim₁,c₁,hclaim₁,hreceiver₁,hside₁⟩ := registered_dispatch_claim_side ancestry child₁ d₁ h₁
  obtain ⟨claim₂,c₂,hclaim₂,hreceiver₂,hside₂⟩ := registered_dispatch_claim_side ancestry child₂ d₂ h₂
  have hc := R5StarCaseClaimNoEntry.claim_context_unique ancestry hclaim₁ hclaim₂
    (hreceiver₁.trans (howner.trans hreceiver₂.symm))
  exact hside₁.trans ((congrArg ReceiverContext.selectSide hc).trans hside₂.symm)

include hcode in
/-- Canonical inventory records identify their index under the original
code validity condition; no uniqueness of raw tile encodings is assumed. -/
theorem recTile_injective (a b : Nat)
    (ha : 1≤a ∧ a≤code.tiles.length) (hb : 1≤b ∧ b≤code.tiles.length)
    (h : CarriedWordSelection.recTile code a ha=CarriedWordSelection.recTile code b hb) : a=b := by
  have he : (code.tiles.map code.decodeTile)[a-1]'(by simp only [List.length_map]; omega) =
      (code.tiles.map code.decodeTile)[b-1]'(by simp only [List.length_map]; omega) := by
    simpa only [List.getElem_map,CarriedWordSelection.recTile,Paper.SideEncoder.tileAt] using h
  have hi := (List.Nodup.getElem_inj_iff hcode.tiles_nodup).mp he
  omega

/-- Two actual dispatch roots of one sender commit to the same target tile
in this same final state, hence select the same canonical inventory index. -/
theorem registered_dispatch_chosen_unique
    {st : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    (child₁ child₂ : history.NonseedOccurrence) (d₁ d₂ : Dispatch.Occurrence)
    (h₁ : (ancestry.registration child₁).source=.dispatch d₁)
    (h₂ : (ancestry.registration child₂).source=.dispatch d₂)
    (howner : d₁.source.root.word.sender=d₂.source.root.word.sender) :
    d₁.source.root.chosen.val=d₂.source.root.chosen.val := by
  have hi₁ := R5StarSenderPrime.inv_all (R5StarCleanRoot.chainFacts code hcode hseed) ancestry child₁
  have hi₂ := R5StarSenderPrime.inv_all (R5StarCleanRoot.chainFacts code hcode hseed) ancestry child₂
  rw [h₁] at hi₁
  rw [h₂] at hi₂
  change R5StarSenderPrime.DispatchInv raw child₁ d₁.source.root at hi₁
  change R5StarSenderPrime.DispatchInv raw child₂ d₂.source.root at hi₂
  obtain ⟨-, -,a₁,ha₁,he₁,b₁,hb₁,w₁,-⟩ := hi₁
  obtain ⟨-, -,a₂,ha₂,he₂,b₂,hb₂,w₂,-⟩ := hi₂
  have hd₁ := w₁.decode
  have hd₂ := w₂.decode
  rw [hb₁] at hd₁
  rw [hb₂,← howner] at hd₂
  have ht := Option.some.inj (hd₁.symm.trans hd₂)
  have ha := recTile_injective (hcode := hcode) a₁ a₂ ha₁ ha₂ ht
  omega

/-- Canonical roots with the same selected record and side deliver the same
final word on a bay. Initial root digits and control versions are irrelevant
because the bay fixes its digits before the counter block is spent. -/
theorem wFin_eq_of_canonical (ρ₁ ρ₂ : Dispatch.Root) (bay : Fin 3)
    (hc₁ : R5StarDispatchAnchor.CanonicalRoot code hcode ρ₁)
    (hc₂ : R5StarDispatchAnchor.CanonicalRoot code hcode ρ₂)
    (hside : ρ₁.side=ρ₂.side) (hchosen : ρ₁.chosen.val=ρ₂.chosen.val) :
    R5StarOutgoingEnvelope.wFin ρ₁ bay=R5StarOutgoingEnvelope.wFin ρ₂ bay := by
  have hm : R5StarOutgoingEnvelope.mk0 ρ₁ bay=R5StarOutgoingEnvelope.mk0 ρ₂ bay := by
    simp only [R5StarOutgoingEnvelope.mk0,CarriedWord.outMarks,R5StarOutgoingEnvelope.cK,hside,hchosen]
  unfold R5StarOutgoingEnvelope.wFin
  rw [R5StarRenderFields.render_congr (R5StarChainFactsOfEnvelope.renderedEq_spent
      (R5StarChainFactsOfEnvelope.renderedEq_cK hc₁ bay) _),
    R5StarRenderFields.render_congr (R5StarChainFactsOfEnvelope.renderedEq_spent
      (R5StarChainFactsOfEnvelope.renderedEq_cK hc₂ bay) _),hm]

/-- Final delivered words of two actual dispatch roots agree on a common
physical outgoing edge in the same finite history. This concludes exact raw
word equality, with the actual roots and choices retained. -/
theorem registered_dispatch_edge_wFin_unique
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    (child₁ child₂ : (SourceHistory.finite placements run).NonseedOccurrence)
    (d₁ d₂ : Dispatch.Occurrence) (bay₁ bay₂ : Fin 3)
    (h₁ : (ancestry.registration child₁).source=.dispatch d₁)
    (h₂ : (ancestry.registration child₂).source=.dispatch d₂)
    (hedge : (d₁.source.root.word.sender,R5ServiceInstallLayout.exitSide
        (CBPElbow.cbpFrameIndex d₁.source.root.side) bay₁)=
      (d₂.source.root.word.sender,R5ServiceInstallLayout.exitSide
        (CBPElbow.cbpFrameIndex d₂.source.root.side) bay₂)) :
    R5StarOutgoingEnvelope.wFin d₁.source.root bay₁=
      R5StarOutgoingEnvelope.wFin d₂.source.root bay₂ := by
  have howner := congrArg Prod.fst hedge
  have hside := registered_dispatch_side_unique ancestry child₁ child₂ d₁ d₂ h₁ h₂ howner
  have hchosen := registered_dispatch_chosen_unique ancestry child₁ child₂ d₁ d₂ h₁ h₂ howner
  have hface := congrArg Prod.snd hedge
  rw [hside] at hface
  have hbay := R5StarDeliveryGeometry.exitSide_injective _ hface
  subst bay₂
  have hc₁ := (R5StarSenderOutputs.rootsCanonical_of (R5StarCleanRoot.chainFacts code hcode hseed)
    ancestry child₁ d₁ h₁).2
  have hc₂ := (R5StarSenderOutputs.rootsCanonical_of (R5StarCleanRoot.chainFacts code hcode hseed)
    ancestry child₂ d₂ h₂).2
  exact wFin_eq_of_canonical _ _ _ hc₁ hc₂ hside hchosen

end
end Tile.Section4.Round3.R5StarForeignIntakeCoupling

open Tile.Section4.Round3.R5StarForeignIntakeCoupling in
#print axioms registered_dispatch_claim_side
open Tile.Section4.Round3.R5StarForeignIntakeCoupling in
#print axioms registered_dispatch_side_unique

open Tile.Section4.Round3.R5StarForeignIntakeCoupling in
#print axioms registered_dispatch_chosen_unique

open Tile.Section4.Round3.R5StarForeignIntakeCoupling in
#print axioms registered_dispatch_edge_wFin_unique

open Tile.Section4.Round3.R5StarForeignIntakeCoupling in
#print axioms registered_outgoing_dispatch
