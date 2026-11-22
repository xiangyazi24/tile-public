/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.CaseClaimNoEntry
import Tile.Construction.Progress.CaseNoHead
import Tile.Construction.Invariant.SourceAncestry

/-! # M4 §2.4: the actual SELECT entry is present

`docs/r5-m4-proof.md` §2.4 (lines 143–172), CP4 entry-present §§1–5. Owner-`y`
SELECT material is present, so (`selectPresent_claimPresent`) an actual claim
of a context `c` of `y` is present. The prescribed list is the literal
same-side, same-frame SELECT script `S_f` on `N(v)`: it passes every earlier
eligible flag, takes `j_f` and stops after that SA. It is a parameter
`S : ReceiverContext code → List SelectStationRole` of the reduction; its
static and actual properties are the named residuals below.

## Proved here from the actual history

* owner-`y` SELECT material belongs to `c`: an actual SELECT station descends
  from a CD occurrence of a context whose claim is the claim of `c`
  (`select_station_ancestor`, `retCd_own_claim`, `claim_context_unique`), so its
  word, side, parity and frame are those of `c` (`station_anchored`);
* no actual owner-`y` semantic TAKE, SELECT return, dispatch or outgoing
  occurrence exists while `y` is undecoded (`NoTakeBeforeDecode`,
  `NoPostSelectBeforeDecode`, `Tile.Construction.Progress.OwnerDescent.PostDescent`);
* occupant classification at every `S_f` site (seed: deep sites of a nonseed
  block; same-side receiver material: `c` itself, its roles miss `S_f`;
  other-side RET/CD/claim: impossible by one claim per receiver; other-side
  intake: losing-intake clearance; foreign SELECT/dispatch/receiver material:
  own cubes; foreign outgoing: depth at most 122 against deep `S_f` sites;
  owner-`y` non-TAKE SELECT stations: the prefix agreement) — so every `S_f`
  site is vacant or exact;
* some `S_f` tile is missing: all present, with the claim, would decode `y`;
* assembly via `first_missing_canAttach_of_absent`, inside `B(y)`.

## Residuals

```
CaseEntry
 ├─ RegistrationEnvelope, SelectCube   (shared with finite_clean_and_root_ownership)
 ├─ NoPostSelectBeforeDecode           (shared with CaseNoHead)
 ├─ NoTakeBeforeDecode                 an actual semantic TAKE station decodes its sender
 │                                     (M4 §2.4 "No actual semantic TAKE"; O1/O3)
 ├─ EntryScript      static   S_f roles anchored at c; installed; earlier positive
 │                            parents; deep sites
 ├─ ScriptForcesDecode static the claim and all of S_f decode y (forced-final SA)
 ├─ EntryRootPresent actual   the first S_f entry has its actual BGATE_SIDE parent
 ├─ OwnReceiverClear static   every receiver role of c misses S_f
 ├─ LosingIntakeSelectClear   other-side actual intake misses S_f (selected cone)
 └─ PrefixAgreement  actual   an actual non-TAKE SELECT station of c at an S_f site
                              carries the S_f tile (five-component package)
``` -/
set_option autoImplicit false
namespace Tile.Construction.Progress.CaseEntry
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope
open Tile.Construction.Progress.OwnerDescent
open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership
open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Seed.Interior
open Tile.Construction.Progress.CaseClaimNoEntry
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

/-! ## 1. The entry script -/

/-- A SELECT station role of the native SELECT of context `c`: its word,
side, even parity and frame. -/
def ScriptRole (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code)
    (role : SelectStationRole) : Prop :=
  role.word = c.selectWord ∧ role.side = c.selectSide ∧ role.odd = false ∧
    role.frame = c.selectFrame hcode hseed

/-- The prescribed list of the role script. -/
def entryScript (roles : List SelectStationRole) :
    List (Position 3 × TileType 3 (GluePort String)) :=
  roles.map fun r => (r.position,r.tile)

theorem mem_entryScript {roles : List SelectStationRole}
    {a : Position 3 × TileType 3 (GluePort String)} (h : a ∈ entryScript roles) :
    ∃ r ∈ roles, a = (r.position,r.tile) := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  exact ⟨r,hr,rfl⟩

/-! ## 2. Residual statements -/

/-- The actual setting of §2.4: a finite actual history with authenticated
records, an actual claim of context `c`, owner-`c.receiver` SELECT material,
and the receiver block undecoded. -/
def Setting4 (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (P : ∀ (st : (simulator code hcode hseed).State)
      (placements : List (simulator code hcode hseed).Placement)
      (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
        placements st)
      (raw : RawSkeleton (SourceHistory.finite placements run)),
      AuthenticatedAncestry raw → ReceiverContext code → Prop) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ (child : (SourceHistory.finite placements run).NonseedOccurrence) (c : ReceiverContext code),
      (ancestry.registration child).source = .receiver c .claim →
      SelectPresent ancestry c.receiver →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
          c.receiver = none →
      P st placements run raw ancestry c

/-- OPEN (M4 §2.4 "No actual semantic TAKE is present"; M1/M2 O1/O3 with the
centred claim and the earlier advertised PASS stores, `CommitLayout.decode_commit`
at SA's birth, then monotonicity): an actual SELECT station whose current row is
a semantic TAKE has its sender decoded. -/
def NoTakeBeforeDecode (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ (o : (SourceHistory.finite placements run).NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration o).source = .selectStation role choice → role.IsTake →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        role.word.sender ≠ none

/-- OPEN, static (§2.4 "Its installed full tiles, distinct positions and
positive parents come from the retained station certificates"): the `S_f` roles
are SELECT roles of `c`, their tiles are installed, every non-first entry has an
earlier positive parent, and every site is deeper than 122 from every face. -/
def EntryScript (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (S : ReceiverContext code → List SelectStationRole) : Prop :=
  Setting4 code hcode hseed fun _ _ _ _ _ c =>
    (∀ r ∈ S c, ScriptRole hcode hseed c r) ∧
    (∀ a ∈ entryScript (S c), a.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) ∧
    (∀ i : Fin (entryScript (S c)).length, 0 < i.val →
      Tile.Construction.Progress.FirstMissing.ScriptParent (simulator code hcode hseed)
          (entryScript (S c)) i) ∧
    ∀ r ∈ S c, Deep code.tiles.length r.position

/-- OPEN, static (§2.4 last paragraph: "If all were present, the forced-final SA
with Q and prior PASS witnesses would decode y"): any raw assembly holding the
claim of `c` and every `S_f` tile decodes `c.receiver`. -/
def ScriptForcesDecode (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (S : ReceiverContext code → List SelectStationRole) : Prop :=
  Setting4 code hcode hseed fun _ _ _ _ _ c =>
    ∀ X : RawAssembly 3 (GluePort String),
      X (ReceiverRole.claim : ReceiverRole hcode hseed c).move.1 =
        some (ReceiverRole.claim : ReceiverRole hcode hseed c).move.2 →
      (∀ a ∈ entryScript (S c), X a.1 = some a.2) →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X
          c.receiver ≠ none

/-- OPEN, actual (§2.4: the actual BGATE_SIDE root): the first `S_f` entry has
a threshold-sufficient parent present in the actual state. -/
def EntryRootPresent (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (S : ReceiverContext code → List SelectStationRole) : Prop :=
  Setting4 code hcode hseed fun st _ _ _ _ c =>
    ∀ i : Fin (entryScript (S c)).length, i.val = 0 →
      Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) st.1
          (entryScript (S c)) i

/-- OPEN, static (§2.4 same-input geometry interface: winning Q6 only meets the
opposite read guard, excluded by `N(v)`; CHAIN slices miss SELECT; PROBE/reset/APEX
lie below it; the claim misses its strict horizontal window; RET is at height at
most −2; CD/SELECT residues and endpoints are disjoint): every receiver role of
`c` misses every `S_f` site. -/
def OwnReceiverClear (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (S : ReceiverContext code → List SelectStationRole) : Prop :=
  Setting4 code hcode hseed fun _ _ _ _ _ c =>
    ∀ (r' : ReceiverRole hcode hseed c), ∀ r ∈ S c, r.position ≠ r'.move.1

/-- OPEN, actual (§2.4: losing intakes miss the winner's native selected cone):
actual intake material of another side of the same receiver misses `S_f`. -/
def LosingIntakeSelectClear (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (S : ReceiverContext code → List SelectStationRole) : Prop :=
  Setting4 code hcode hseed fun _ placements run _ ancestry c =>
    ∀ (o' : (SourceHistory.finite placements run).NonseedOccurrence)
      (c' : ReceiverContext code) (r' : ReceiverRole hcode hseed c'),
      (ancestry.registration o').source = .receiver c' r' →
      c'.receiver = c.receiver → c'.side ≠ c.side → IsIntake r' → ¬IsClaim r' →
      ∀ r ∈ S c, r.position ≠ r'.move.1

/-- OPEN, actual (§2.4 "All actual SELECT material agrees with one physical
prefix", the five-component package of CP4 entry-present §3): an actual SELECT
station of `c` that is not a semantic TAKE and sits at an `S_f` site carries the
`S_f` tile of that site. -/
def PrefixAgreement (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (S : ReceiverContext code → List SelectStationRole) : Prop :=
  Setting4 code hcode hseed fun _ placements run _ ancestry c =>
    ∀ (o : (SourceHistory.finite placements run).NonseedOccurrence) (sr : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration o).source = .selectStation sr choice →
      ScriptRole hcode hseed c sr → ¬sr.IsTake →
      ∀ r ∈ S c, sr.position = r.position → sr.tile = r.tile

/-! ## 3. Owner-`y` SELECT material is material of `c` -/

/-- **An actual SELECT station of `y` is a SELECT role of the claimed context
of `y`.** It descends from a CD occurrence of a context whose own claim is, by
one claim per receiver, the claim of `c`. -/
theorem station_anchored {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    {child o : (SourceHistory.finite placements run).NonseedOccurrence} {c : ReceiverContext code}
    (hreg : (ancestry.registration child).source = .receiver c .claim)
    {sr : SelectStationRole} {choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    (hs : (ancestry.registration o).source = .selectStation sr choice)
    (ho : sr.word.sender = c.receiver) : ScriptRole hcode hseed c sr := by
  obtain ⟨src,context,index,-,hsrc,hw,hside,hodd,hframe⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor ancestry o sr choice hs
  obtain ⟨q,hq⟩ := retCd_own_claim ancestry hsrc (Or.inl trivial)
  have hrecv : context.receiver = c.receiver := by
    rw [← ho,hw]
    rfl
  have hcc := claim_context_unique ancestry hq hreg hrecv
  subst hcc
  exact ⟨hw,hside,hodd,hframe⟩

/-- Owner-`y` dispatch or outgoing material has an actual owner-`y` SELECT
return (`Tile.Construction.Progress.OwnerDescent.PostDescent`), hence `y` is decoded. -/
theorem post_decoded (noPost : Tile.Construction.Progress.CaseNoHead.NoPostSelectBeforeDecode code
    hcode hseed)
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw) (materials :
        SourceMaterial.AuthenticatedMaterials ancestry)
    {y : Position 2} {o : (SourceHistory.finite placements run).NonseedOccurrence}
    (hP : PostDescent y (ancestry.registration o).source) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        y ≠ none := by
  obtain ⟨a,-,hQ⟩ := exists_ancestor (postDescent_init y) (postDescent_edge y) ancestry o hP
  obtain ⟨r,ch,hr,hsend⟩ := returnOf_inv hQ
  have h := noPost st placements run raw ancestry materials a r ch hr
  rw [hsend] at h
  exact h

/-! ## 4. Occupant classification and assembly -/

/-- **Case §2.4** from its residuals. -/
theorem caseEntry_of (h1 : code.temperature = 1)
    (envelope : RegistrationEnvelope code hcode hseed)
    (selectCube : Tile.Construction.Labels.EnvelopeInduction.SelectCube code hcode hseed)
    (noPost : Tile.Construction.Progress.CaseNoHead.NoPostSelectBeforeDecode code hcode hseed)
    (noTake : NoTakeBeforeDecode code hcode hseed)
    (S : ReceiverContext code → List SelectStationRole)
    (scriptR : EntryScript code hcode hseed S) (forces : ScriptForcesDecode code hcode hseed S)
    (root : EntryRootPresent code hcode hseed S) (own : OwnReceiverClear code hcode hseed S)
    (losing : LosingIntakeSelectClear code hcode hseed S)
    (agree : PrefixAgreement code hcode hseed S) :
    CaseEntry code hcode hseed := by
  classical
  intro st placements run raw ancestry materials y t hdemand hsel
  obtain ⟨child,c,hreg,hy⟩ := selectPresent_claimPresent hsel
  subst hy
  have hund : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1
      c.receiver = none :=
    (Tile.Construction.Progress.DemandSupport.demand_support _ _ _
        (by rw [CanonicalTargetCode.system_temperature]; exact h1)
      hdemand).2.1
  obtain ⟨hroles,hstock,hpar,hdeep⟩ := scriptR st placements run raw ancestry materials child c hreg
      hsel hund
  have hforces := forces st placements run raw ancestry materials child c hreg hsel hund
  have hroot := root st placements run raw ancestry materials child c hreg hsel hund
  have hown := own st placements run raw ancestry materials child c hreg hsel hund
  have hlosing := losing st placements run raw ancestry materials child c hreg hsel hund
  have hagree := agree st placements run raw ancestry materials child c hreg hsel hund
  have hnotOrigin : c.receiver ≠ (nativeSeedInput code hseed).origin :=
    ne_origin_of_undecoded (Or.inl (run.toFiniteProduces _)) hund
  have hcube : ∀ r ∈ S c, Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale
      code.tiles.length) r.position =
      Tile.Construction.Encoding.GridLayout.slice.embed c.receiver := by
    intro r hr
    obtain ⟨hw,hs,ho,hf⟩ := hroles r hr
    have := selectCube r ⟨c,hw,hs,ho,hf⟩
    rw [this,hw]
    rfl
  /- Every occupant of an `S_f` site carries the `S_f` tile of that site. -/
  have occupant : ∀ r ∈ S c, ∀ τ : TileType 3 (GluePort String),
      st.1 r.position = some τ → τ = r.tile := by
    intro r hr τ hτ
    have hcubeP := hcube r hr
    rcases final_seed_or_occurrence (SourceHistory.finite placements run) hτ with
        hsp | ⟨o,hpos,htile⟩
    · exfalso
      rw [seed_vacant_of_deep hnotOrigin hcubeP (hdeep r hr)] at hsp
      cases hsp
    · have hnode := (ancestry.registration o).node_eq
      have henv := envelope st (SourceHistory.finite placements run) raw ancestry materials o
      rw [hpos] at henv
      generalize hs : (ancestry.registration o).source = s at hnode henv
      cases s with
      | receiver c' r' =>
        exfalso
        have hmv : r'.move.1 = r.position := by
          have := congrArg Prod.fst hnode
          simp only [AuthSource.move] at this
          rw [this,hpos]
        have hrecv : c'.receiver = c.receiver :=
          embed_eq_of_cube (hmv ▸ Tile.Construction.Intake.ReceiverCube.receiverCube c' r') hcubeP
        by_cases hside : c'.side = c.side
        · have hcc := context_unique ancestry hs hreg hrecv hside
          subst hcc
          exact hown r' r hr hmv.symm
        · by_cases hrc : IsRetCd r' ∨ IsClaim r'
          · obtain ⟨q,hq⟩ := retCd_own_claim ancestry hs hrc
            have hcc := claim_context_unique ancestry hq hreg hrecv
            subst hcc
            exact hside rfl
          · have hint : IsIntake r' := by
              cases r' <;> first | trivial | exact hrc (Or.inl trivial)
            have hncl : ¬IsClaim r' := fun h => hrc (Or.inr h)
            exact hlosing o c' r' hs hrecv hside hint hncl r hr hmv.symm
      | selectStation sr ch =>
        rcases henv with hin | ⟨hf,-⟩
        · by_cases ho : sr.word.sender = c.receiver
          · by_cases ht : sr.IsTake
            · exfalso
              have h := noTake st placements run raw ancestry materials o sr ch hs ht
              rw [ho] at h
              exact h hund
            · have hanch := station_anchored ancestry hreg hs ho
              have hsp : sr.position = r.position := by
                have := congrArg Prod.fst hnode
                simp only [AuthSource.move] at this
                rw [this,hpos]
              have hst : sr.tile = τ := by
                have := congrArg Prod.snd hnode
                simp only [AuthSource.move] at this
                rw [this,htile]
              rw [← hst]
              exact hagree o sr ch hs hanch ht r hr hsp
          · exact (ho (embed_eq_of_cube hin hcubeP)).elim
        · exact hf.elim
      | selectReturn sr ch =>
        exfalso
        rcases henv with hin | ⟨hf,-⟩
        · by_cases ho : sr.word.sender = c.receiver
          · have h := noPost st placements run raw ancestry materials o sr ch hs
            rw [ho] at h
            exact h hund
          · exact ho (embed_eq_of_cube hin hcubeP)
        · exact hf
      | dispatch dr =>
        exfalso
        rcases henv with hin | ⟨hf,-⟩
        · by_cases ho : dr.owner = c.receiver
          · have hP : PostDescent c.receiver (ancestry.registration o).source := by
              rw [hs]; exact ho
            exact post_decoded noPost ancestry materials hP hund
          · exact ho (embed_eq_of_cube hin hcubeP)
        · exact hf
      | outgoing orr =>
        exfalso
        rcases henv with hin | ⟨-,f,-,hdepth⟩
        · by_cases ho : orr.owner = c.receiver
          · have hP : PostDescent c.receiver (ancestry.registration o).source := by
              rw [hs]; exact ho
            exact post_decoded noPost ancestry materials hP hund
          · exact ho (embed_eq_of_cube hin hcubeP)
        · have := hdeep r hr f
          omega
  have hclaimPresent : st.1 (ReceiverRole.claim : ReceiverRole hcode hseed c).move.1 =
      some (ReceiverRole.claim : ReceiverRole hcode hseed c).move.2 := by
    have hnode := (ancestry.registration child).node_eq
    rw [hreg] at hnode
    simp only [AuthSource.move] at hnode
    rw [hnode]
    exact (SourceHistory.finite placements run).nodeAtFinal child
  have hcompat : Tile.Construction.Progress.FirstMissing.Compatible st.1 (entryScript (S c)) := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_entryScript ha
    rcases hval : st.1 r.position with _ | τ
    · exact Or.inl rfl
    · right
      rw [occupant r hr τ hval]
  have hmissing : ∃ a ∈ entryScript (S c), st.1 a.1 ≠ some a.2 := by
    by_contra hall
    push_neg at hall
    exact hforces st.1 hclaimPresent hall hund
  have hstock' : ∀ a ∈ entryScript (S c), a.2 ∈ (simulator code hcode hseed).tileSet := by
    intro a ha
    rw [Tile.Construction.Platform.Construction.simulator_stock]
    exact hstock a ha
  have hparent : ∀ i : Fin (entryScript (S c)).length,
      st.1 ((entryScript (S c)).get i).1 ≠ some ((entryScript (S c)).get i).2 →
        Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) st.1
            (entryScript (S c)) i := by
    intro i _
    by_cases hi : i.val = 0
    · exact hroot i hi
    · exact Tile.Construction.Progress.FirstMissing.parentAt_of_scriptParent _ _ _ _
        (hpar i (Nat.pos_of_ne_zero hi))
  obtain ⟨a,ha,-,hcan⟩ := Tile.Construction.Progress.FirstMissing.first_missing_canAttach_of_absent
    (simulator code hcode hseed) st (entryScript (S c)) hstock' hparent hcompat hmissing
  refine ⟨a.1,a.2,?_,hcan⟩
  obtain ⟨r,hr,rfl⟩ := mem_entryScript ha
  exact hcube r hr

#print axioms mem_entryScript
#print axioms station_anchored
#print axioms post_decoded
#print axioms caseEntry_of

end
end Tile.Construction.Progress.CaseEntry
