/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.CaseHeadNoClaim

/-! # M4 §2.1: no owner-y HEAD — present gate or missing delivery

`docs/r5-m4-proof.md` §2.1 (lines 93–107), CP3 unclaimed §§2,8 and an earlier draft
`M4-NOHEAD.md` §2. There is no owner-`y` receiver material. Let `x` be a decoded
face neighbour supporting the demand. From accepted M3, retain the seed and all
actual occurrences with decoded owners: a producible `G ⊆ X` with `Adm₀(G,α)`
(`DecodedOwnerExtraction`). On the retained owner-`x` certificate and the bay
toward `y`, CP2 supplies a finite script of installed tiles with earlier positive
parents ending at `y`'s HEAD, compatible with `G`, inside `B(x) ∪ B(y)`, whose
HEAD site is vacant in `G` (`DeliveryScriptLocal`; for the seed block the script
is the HEAD on its initial gate).

## Proved here

* **Locality of omitted occupants** (`occupant_retained`): an occupant of
  `X` on `B(x) ∪ B(y)` is in `G`. Otherwise it is a noninitial occurrence with an
  undecoded owner `b`. Receiver, SELECT and dispatch material is in its owner's
  cube (`receiverCube`, `RegistrationEnvelope`); outgoing material would need an
  earlier owner-`b` SELECT return (`Tile.Construction.Progress.OwnerDescent`), hence `b` decoded
  (`NoPostSelectBeforeDecode`). So `b ∈ {x,y}`: `b = x` contradicts `x` decoded,
  `b = y` contradicts the absence of owner-`y` material (owner-`y` dispatch and
  outgoing material would need an owner-`y` SELECT).
* hence the script is compatible with `X`, its parents are present in `X`, and
  its HEAD site is vacant in `X`. This covers the present-gate branch: when the
  delivery is already complete up to the gate, the first missing entry is the
  HEAD itself;
* the first missing tile is enabled in `B(x) ∪ B(y) ⊆ E_y`.

## Residuals

```
CaseNoHead
 ├─ RegistrationEnvelope        (shared with finite_clean_and_root_ownership)
 ├─ NoPostSelectBeforeDecode    an actual owner-b SELECT return has b decoded
 │                              (M4 §1 line 76; shared with CaseEntry / first decode)
 ├─ DecodedOwnerExtraction      (PROVED from CleanAndRootOwnership + CommitAttachable:
 │                              Tile.Construction.Progress.DecodedOwnerExtraction.decodedOwnerExtraction_of)
 └─ DeliveryScriptLocal         (shared with colored_one_step)
``` -/
set_option autoImplicit false
namespace Tile.Construction.Progress.CaseNoHead
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope
open Tile.Construction.Progress.OwnerDescent
open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership
open Tile.Construction.Progress.CaseHeadNoClaim
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. The HEAD of side `side` of block `y` -/

/-- The HEAD reader site of the incoming edge on side `side` of `y`
(`ReceiverContext.headPosition` without a context). -/
def headSite (n : ℕ) (y : Position 2) (side : Fin 4) : Position 3 :=
  Tile.Construction.Intake.Lane.laneCell n (Tile.Construction.Model.ServiceInstallLayout.incoming y
      side) (Tile.Checker.TreeStock.pos (-1) 1 1)

/-- The installed odd HEAD tile of side `side` (`AuthSource.receiverHeadTile`). -/
def headTile (side : Fin 4) : TileType 3 (GluePort String) :=
  Tile.Construction.Frames.Frozen.tile (side+2) (Tile.Construction.Prefix.Spelling.physicalSpell
    (Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu))

theorem headSite_eq (c : ReceiverContext code) :
    c.headPosition = headSite code.tiles.length c.receiver c.side := rfl

theorem headTile_eq (c : ReceiverContext code) :
    AuthSource.receiverHeadTile c = headTile c.side := rfl

/-! ## 2. Residual statements -/

/-- The actual setting of §2.1: a finite actual history with authenticated
records, an undecoded `y` without owner-`y` receiver, claim or SELECT material,
and a decoded face neighbour `x = y + e`. -/
def NoHeadSetting (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (P : ∀ (st : (simulator code hcode hseed).State)
      (placements : List (simulator code hcode hseed).Placement)
      (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
        placements st)
      (raw : RawSkeleton (SourceHistory.finite placements run)),
      AuthenticatedAncestry raw → Position 2 → Position 2 → Prop) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ y : Position 2,
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
          y = none →
      ¬ReceiverPresent ancestry y → ¬ClaimPresent ancestry y → ¬SelectPresent ancestry y →
      ∀ (e : Direction 2) (u : TileType 2 (GluePort code.Label)),
        (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
            st.1
          (Position.translate e.step y) = some u →
        P st placements run raw ancestry y (Position.translate e.step y)

/-- The extraction clauses of a substate `G` of `X` (M3 extraction, as consumed
by M4 §2.1 line 101): `alpha` is the represented image of `X`, `G ⊆ X`, the seed
retained, and every omitted occurrence of `X` has an undecoded owner.

Interface note (2026-10-17, the source analysis §7): an earlier version also asked every
decoded-owner occurrence to be retained with a LITERALLY equal registration
source. M4 never used that clause (`caseNoHead_of` and
`Tile.Construction.Intake.DeliveryScript.deliveryScriptLocal_of` discard it), and the kept-history
construction cannot give it: dropping undecoded-owner occurrences compresses
birth ranks, so a retained source is the strict reindex
`AuthSource.reindex (rk cX)` of the old one, not equal to it. The clause was
removed; the four clauses kept here are exactly the ones M4 consumes. -/
def Extracts {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    (G : (simulator code hcode hseed).State) (alpha : (code.system hcode).State)
    (cert : LineageCertificate code hcode hseed G alpha) : Prop :=
  alpha.1 = (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1 ∧
  Configuration.IsSubconfiguration G.1 st.1 ∧
  (∀ p τ, (simulator code hcode hseed).seed p = some τ → G.1 p = some τ) ∧
  (∀ o : (SourceHistory.finite placements run).NonseedOccurrence,
    G.1 ((SourceHistory.finite placements run).placement o).position ≠
        some ((SourceHistory.finite placements run).placement o).tile →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        (ancestry.registration o).source.owner = none)

/-- M3 extraction as consumed by M4 §2.1 line 101: the substate retaining the
seed and all decoded-owner occurrences is producible with `Adm₀(G,α)` over the
represented image and omits only undecoded-owner occurrences. Proved from the
field premises `CleanAndRootOwnership` and `CommitAttachable` in
`Tile.Construction.Progress.DecodedOwnerExtraction.decodedOwnerExtraction_of` (kept history). -/
def DecodedOwnerExtraction (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  NoHeadSetting code hcode hseed fun _ _ _ _ ancestry _ _ =>
    ∃ (G : (simulator code hcode hseed).State) (alpha : (code.system hcode).State)
      (cert : LineageCertificate code hcode hseed G alpha), Extracts ancestry G alpha cert

/-- OPEN, shared with `colored_one_step` (CP2 same-choice delivery script,
`AmbientReserveFromAdm₀`, selected-face crossing and repaired DELAY confinement;
M4 §2.1 lines 101–105): for a demanded tile `t` of `y` that the decoded
neighbour `x = y + e` binds on face `e` (`0 < bondStrength t u e`; CP2 builds a
delivery toward `y` only then, otherwise `x`'s row halts), on the retained
owner-`x` certificate and the bay toward `y`, a finite script of installed tiles, each with a
threshold parent earlier in the script or present in `G`, compatible with `G`, inside
`B(x) ∪ B(y)`, ending at the HEAD of `y`'s side facing `x`, whose site is vacant
in `G`. -/
def DeliveryScriptLocal (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ y : Position 2,
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
          y = none →
      ¬ReceiverPresent ancestry y → ¬ClaimPresent ancestry y → ¬SelectPresent ancestry y →
      ∀ (t : TileType 2 (GluePort code.Label)), t ∈ (code.system hcode).tileSet →
      ∀ (e : Direction 2) (u : TileType 2 (GluePort code.Label)),
        (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
            st.1
          (Position.translate e.step y) = some u →
        0 < bondStrength (code.system hcode).glue.interactionLaw t u e →
    ∀ (G : (simulator code hcode hseed).State) (alpha : (code.system hcode).State)
      (cert : LineageCertificate code hcode hseed G alpha), Extracts ancestry G alpha cert →
    ∃ (script : List (Position 3 × TileType 3 (GluePort String))) (side : Fin 4),
      (Tile.Construction.Model.ServiceInstallLayout.incoming y side).1 =
          Position.translate e.step y ∧
      (∃ pre, script = pre ++ [(headSite code.tiles.length y side,headTile side)]) ∧
      G.1 (headSite code.tiles.length y side) = none ∧
      (∀ a ∈ script, a.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) ∧
      (∀ i : Fin script.length, Tile.Construction.Progress.FirstMissing.ParentAt
          (simulator code hcode hseed) G.1 script i) ∧
      Tile.Construction.Progress.FirstMissing.Compatible G.1 script ∧
      (∀ a ∈ script, InCube code (Position.translate e.step y) a.1 ∨ InCube code y a.1)

/-- OPEN (M4 §1 line 76, NoPostSelectBeforeDecode; the first-TAKE decode of
M1/M2, shared with `CaseEntry`): an actual SELECT return of owner `b` has `b`
decoded. -/
def NoPostSelectBeforeDecode (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ (o : (SourceHistory.finite placements run).NonseedOccurrence) (role : SelectReturnRole)
      (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration o).source = .selectReturn role choice →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        role.word.sender ≠ none

/-! ## 3. Proof -/

theorem parentAt_mono {S : System 3 String} {G X : RawAssembly 3 (GluePort String)}
    (hsub : Configuration.IsSubconfiguration G X)
    {script : List (Position 3 × TileType 3 (GluePort String))} {i : Fin script.length}
    (h : Tile.Construction.Progress.FirstMissing.ParentAt S G script i) :
        Tile.Construction.Progress.FirstMissing.ParentAt S X script i := by
  obtain ⟨e,nb,hb,hsrc⟩ := h
  refine ⟨e,nb,hb,?_⟩
  rcases hsrc with h | h
  · exact Or.inl h
  · exact Or.inr (hsub _ _ h)

/-- **Case §2.1** from its residuals. -/
theorem caseNoHead_of (h1 : code.temperature = 1)
    (envelope : RegistrationEnvelope code hcode hseed)
    (noPost : NoPostSelectBeforeDecode code hcode hseed)
    (extraction : DecodedOwnerExtraction code hcode hseed)
    (delivery : DeliveryScriptLocal code hcode hseed) :
    CaseNoHead code hcode hseed := by
  classical
  intro st placements run raw ancestry materials y t hdemand ⟨hnr,hnc,hns⟩
  obtain ⟨ht,hund,e,u,hx,hbond⟩ := Tile.Construction.Progress.DemandSupport.demand_support _ _ _
    (by rw [CanonicalTargetCode.system_temperature]; exact h1) hdemand
  obtain ⟨G,alpha,cert,hext⟩ :=
    extraction st placements run raw ancestry materials y hund hnr hnc hns e u hx
  obtain ⟨script,side,-,⟨pre,hpre⟩,hvacG,hstock,hpar,hcompatG,hin⟩ :=
    delivery st placements run raw ancestry materials y hund hnr hnc hns t ht e u hx hbond G alpha
        cert
      hext
  obtain ⟨-,hsub,hseedG,homit⟩ := hext
  set x := Position.translate e.step y with hxdef
  have hxdec : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1 x ≠ none := by
    rw [hx]; exact Option.some_ne_none _
  /- Locality: every occupant of X on B(x) ∪ B(y) is in G. -/
  have retained : ∀ p τ, (InCube code x p ∨ InCube code y p) → st.1 p = some τ → G.1 p =
      some τ := by
    intro p τ hp hτ
    by_contra hG
    rcases final_seed_or_occurrence (SourceHistory.finite placements run) hτ with
        hsp | ⟨o,hpos,htile⟩
    · exact hG (hseedG p τ hsp)
    · have hund' := homit o (by rw [hpos,htile]; exact hG)
      have hnode := (ancestry.registration o).node_eq
      have henv := envelope st (SourceHistory.finite placements run) raw ancestry materials o
      rw [hpos] at henv
      -- an undecoded owner sitting in its own cube, inside B(x) ∪ B(y), is y
      have own : ∀ b : Position 2, (ancestry.registration o).source.owner = b →
          Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p =
            Tile.Construction.Encoding.GridLayout.slice.embed b → b = y := by
        intro b hb hcube
        rcases hp with hpx | hpy
        · exfalso
          have hbx : b = x := embed_eq_of_cube hcube hpx
          rw [hb,hbx] at hund'
          exact hxdec hund'
        · exact embed_eq_of_cube hcube hpy
      generalize hs : (ancestry.registration o).source = s at hnode henv hund' own
      cases s with
      | receiver c' r' =>
        have hmv : r'.move.1 = p := by
          have := congrArg Prod.fst hnode
          simp only [AuthSource.move] at this
          rw [this,hpos]
        have hy' := own c'.receiver rfl (hmv ▸ Tile.Construction.Intake.ReceiverCube.receiverCube c'
            r')
        exact hnr ⟨o,c',r',hs,hy'⟩
      | selectStation sr ch =>
        rcases henv with hin' | ⟨hf,-⟩
        · exact hns ⟨o,Or.inl ⟨sr,ch,hs,own _ rfl hin'⟩⟩
        · exact hf
      | selectReturn sr ch =>
        rcases henv with hin' | ⟨hf,-⟩
        · exact hns ⟨o,Or.inr ⟨sr,ch,hs,own _ rfl hin'⟩⟩
        · exact hf
      | dispatch dr =>
        rcases henv with hin' | ⟨hf,-⟩
        · exact hns (dispatch_selectPresent hs (own _ rfl hin'))
        · exact hf
      | outgoing orr =>
        have hP : PostDescent orr.owner (ancestry.registration o).source := by
          rw [hs]; rfl
        obtain ⟨c,-,hQ⟩ := exists_ancestor (postDescent_init orr.owner) (postDescent_edge orr.owner)
          ancestry o hP
        obtain ⟨r,ch,hr,hsender⟩ := returnOf_inv hQ
        have := noPost st placements run raw ancestry materials c r ch hr
        rw [hsender] at this
        exact this hund'
  have hcompat : Tile.Construction.Progress.FirstMissing.Compatible st.1 script := by
    intro a ha
    rcases hval : st.1 a.1 with _ | τ
    · exact Or.inl rfl
    · right
      have hG := retained a.1 τ (hin a ha) hval
      rcases hcompatG a ha with h | h
      · rw [h] at hG; cases hG
      · rw [h] at hG; exact hG.symm ▸ rfl
  have hheadMem : (headSite code.tiles.length y side,headTile side) ∈ script := by
    rw [hpre]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hmissing : ∃ a ∈ script, st.1 a.1 ≠ some a.2 := by
    refine ⟨_,hheadMem,?_⟩
    intro hval
    have hG := retained _ _ (hin _ hheadMem) hval
    rw [hvacG] at hG
    cases hG
  have hstock' : ∀ a ∈ script, a.2 ∈ (simulator code hcode hseed).tileSet := by
    intro a ha
    rw [Tile.Construction.Platform.Construction.simulator_stock]
    exact hstock a ha
  obtain ⟨a,ha,-,hcan⟩ := Tile.Construction.Progress.FirstMissing.first_missing_canAttach
    (simulator code hcode hseed) st script hstock' (fun i => parentAt_mono hsub (hpar i))
    hcompat hmissing
  refine ⟨a.1,a.2,?_,hcan⟩
  rcases hin a ha with hax | hay
  · exact Tile.Construction.Progress.DemandSupport.mem_demandCells_of_blockIndex_neighbor
      Tile.Construction.Encoding.GridLayout.slice y e hax
  · exact inEnvelope_of_inCube hay

#print axioms headSite_eq
#print axioms headTile_eq
#print axioms parentAt_mono
#print axioms caseNoHead_of

end
end Tile.Construction.Progress.CaseNoHead
