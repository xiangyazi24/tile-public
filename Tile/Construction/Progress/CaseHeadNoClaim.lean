/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.ReceiverIdentity
import Tile.Construction.Intake.ReceiverCube

/-! # M4 §2.2: an actual HEAD exists, but no centre claim

`docs/r5-m4-proof.md` §2.2 (lines 109–119), CP3 unclaimed §§3–7. Choose an
actual receiver context `c` of `y`; its finite structural full-tile intake list
`I(c)` (odd Q6 on the raw word, CHAIN, PROBE and reset rows through the height,
APEX, side claim) lies in `B(y)`. Every `I(c)` site of `X` is vacant or exact,
the claim site is not exact, so the first missing tile is enabled in `B(y)`.

## What is proved here (from the actual history)

* every occupant of an `I(c)` site is classified by its registration:
  - same-side receiver material is material of `c` itself
    (`Tile.Construction.Progress.ReceiverIdentity.context_unique`), never RET/CD or a claim
    (`Tile.Construction.Progress.OwnerDescent.selectDescent_*`: RET/CD descend from a claim), hence
    an intake role of `c`, hence the prescribed tile (position injectivity);
  - receiver material of another block is in its own cube
    (`Tile.Construction.Intake.ReceiverCube.receiverCube`), hence not in `B(y)`;
  - owner-`y` SELECT/dispatch/outgoing material is absent
    (`Tile.Construction.Progress.OwnerDescent`: it would need an owner-`y` SELECT);
  - foreign SELECT/dispatch material is in its owner's cube
    (`Tile.Construction.Invariant.RootOwnership.RegistrationEnvelope`);
* the HEAD entry of `I(c)` is present (`receiver_head_root`), so it needs no parent;
* assembly through `Tile.Construction.Progress.FirstMissing.first_missing_canAttach_of_absent`.

## Residuals (exact statements below; all scoped to the case's actual setting)

```
CaseHeadNoClaim
 ├─ RegistrationEnvelope          (shared with finite_clean_and_root_ownership)
 ├─ IntakeStock      static  installed full tiles of I(c)
 ├─ IntakeFunctional static  one prescribed tile per I(c) site
 ├─ ClaimSiteUnique  static  only the claim of I(c) is at the centre
 ├─ IntakeParents    static  each non-HEAD entry has an earlier positive parent
 ├─ SidesDisjoint    static  other-side intake (non-claim) sites miss I(c)
 ├─ SeedIntake       seed residue vacant-or-exact on I(c), vacant at the centre
 └─ ForeignExportIntake  foreign outgoing material on I(c) is exact and off the centre
                          (CP3: notch localization + same raw word; depth ≥ 130 at centre)
``` -/
set_option autoImplicit false
namespace Tile.Construction.Progress.CaseHeadNoClaim
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope
open Tile.Construction.Progress.OwnerDescent
open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership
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

/-! ## 1. The intake list -/

/-- Pre-claim intake roles: every receiver role except RET and CD. -/
def IsIntake {c : ReceiverContext code} : ReceiverRole hcode hseed c → Prop
  | .ret _ => False
  | .cd _ => False
  | _ => True

/-- The centre claim role. -/
def IsClaim {c : ReceiverContext code} : ReceiverRole hcode hseed c → Prop
  | .claim => True
  | _ => False

/-- The HEAD role: first Q6 column, first tile. -/
def IsHeadRole {c : ReceiverContext code} : ReceiverRole hcode hseed c → Prop
  | .q6 column index => column.val = 0 ∧ index.val = 0
  | _ => False

/-- The reset row after PROBE row `row`, if `row` is below the height. -/
def resetRolesAt (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code)
    (row : Fin (c.height+1)) : List (ReceiverRole hcode hseed c) :=
  if h : row.val < c.height then
    (List.finRange (c.resetMoves hcode hseed ⟨row.val,h⟩).length).map
      (fun i => .reset ⟨row.val,h⟩ i)
  else []

/-- `I(c)` in birth order: Q6 columns, CHAIN, PROBE/reset rows interleaved,
APEX, claim (`docs/r5-m4-proof.md` line 111). -/
def intakeRoles (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code) :
    List (ReceiverRole hcode hseed c) :=
  ((List.finRange c.original.bits.length).flatMap fun column =>
      (List.finRange (c.q6Moves column).length).map fun i => .q6 column i) ++
  (List.finRange c.chainMoves.length).map (fun i => .chain i) ++
  ((List.finRange (c.height+1)).flatMap fun row =>
      (List.finRange (c.probeMoves hcode hseed row).length).map (fun i => .probe row i) ++
        resetRolesAt hcode hseed c row) ++
  (List.finRange 55).map (fun i => .apex i) ++
  [.claim]

/-- The prescribed full-tile script of `I(c)`. -/
def intakeScript (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code) :
    List (Position 3 × TileType 3 (GluePort String)) :=
  (intakeRoles hcode hseed c).map ReceiverRole.move

theorem mem_intakeRoles (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (h : IsIntake r) : r ∈ intakeRoles hcode hseed c := by
  unfold intakeRoles
  cases r with
  | q6 column i =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ ?_)))
    exact List.mem_flatMap.mpr ⟨column,List.mem_finRange _,
      List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩
  | chain i =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ?_)))
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  | probe row i =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    exact List.mem_flatMap.mpr ⟨row,List.mem_finRange _,
      List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)⟩
  | reset row i =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    refine List.mem_flatMap.mpr ⟨row.castSucc,List.mem_finRange _,List.mem_append_right _ ?_⟩
    unfold resetRolesAt
    rw [dif_pos (show row.castSucc.val < c.height from row.isLt)]
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  | apex i =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  | claim => exact List.mem_append_right _ (List.mem_singleton_self _)
  | ret i => exact h.elim
  | cd i => exact h.elim

/-! ## 2. Residual statements -/

/-- The common actual setting: a finite actual history with authenticated
ancestry and materials, an actual receiver context `c` with registered material,
neither a claim nor owner SELECT material of `c.receiver`, and `c.receiver`
undecoded. -/
def Setting (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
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
    ∀ (child : (SourceHistory.finite placements run).NonseedOccurrence)
      (c : ReceiverContext code) (role : ReceiverRole hcode hseed c),
      (ancestry.registration child).source = .receiver c role →
      ¬ClaimPresent ancestry c.receiver → ¬SelectPresent ancestry c.receiver →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
          c.receiver = none →
      P st placements run raw ancestry c

/-- OPEN, static (CP3 §§3–7): every `I(c)` tile is an installed full tile. -/
def IntakeStock (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting code hcode hseed fun _ _ _ _ _ c =>
    ∀ a ∈ intakeScript hcode hseed c, a.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock

/-- OPEN, static: one prescribed full tile per `I(c)` site (equal sites of
two entries, e.g. a shared LO occurrence, carry equal tiles). -/
def IntakeFunctional (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting code hcode hseed fun _ _ _ _ _ c =>
    ∀ r ∈ intakeRoles hcode hseed c, ∀ r' ∈ intakeRoles hcode hseed c,
      r.move.1 = r'.move.1 → r.move.2 = r'.move.2

/-- OPEN, static: the claim is the only `I(c)` entry at the centre. -/
def ClaimSiteUnique (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting code hcode hseed fun _ _ _ _ _ c =>
    ∀ r ∈ intakeRoles hcode hseed c,
      r.move.1 = (ReceiverRole.claim : ReceiverRole hcode hseed c).move.1 → IsClaim r

/-- OPEN, static (CP3 §§3–7 "every tile has an earlier prescribed positive
parent or the actual gate root"): every non-HEAD entry of `I(c)` has an earlier
entry at a face neighbour with a positive bond. -/
def IntakeParents (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting code hcode hseed fun _ _ _ _ _ c =>
    ∀ i : Fin (intakeRoles hcode hseed c).length,
      IsHeadRole ((intakeRoles hcode hseed c).get i) ∨
      ∃ (e : Direction 3) (j : Fin (intakeRoles hcode hseed c).length), j.val < i.val ∧
        ((intakeRoles hcode hseed c).get j).move.1 =
          Position.translate e.step ((intakeRoles hcode hseed c).get i).move.1 ∧
        0 < bondStrength (simulator code hcode hseed).glue.interactionLaw
          ((intakeRoles hcode hseed c).get i).move.2 ((intakeRoles hcode hseed c).get j).move.2 e

/-- OPEN, static (§2.2 line 117, disjoint half-open quadrants): intake
material of another side of the same receiver, other than its claim, misses
every `I(c)` site. -/
def SidesDisjoint (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting code hcode hseed fun _ placements run _ ancestry c =>
    ∀ (o' : (SourceHistory.finite placements run).NonseedOccurrence)
      (c' : ReceiverContext code) (r' : ReceiverRole hcode hseed c'),
      (ancestry.registration o').source = .receiver c' r' →
      c'.receiver = c.receiver → c'.side ≠ c.side → IsIntake r' → ¬IsClaim r' →
      ∀ r ∈ intakeRoles hcode hseed c, r.move.1 ≠ r'.move.1

/-- OPEN (§2.2 lines 113, 117: literal seed residue, nonseed interior): the
initial seed is vacant or exact on `I(c)` and vacant at the claim site. -/
def SeedIntake (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting code hcode hseed fun _ _ _ _ _ c =>
    ∀ r ∈ intakeRoles hcode hseed c,
      (simulator code hcode hseed).seed r.move.1 = none ∨
        (¬IsClaim r ∧ (simulator code hcode hseed).seed r.move.1 = some r.move.2)

/-- OPEN (§2.2 line 117: deep intake sites exclude foreign exports; at the
shallow Q6/CHAIN interface notch localization identifies the same incoming edge
and exact raw word, and the same-word residue comparison excludes a conflicting
exporter): actual foreign outgoing material on an `I(c)` site is the prescribed
tile and not at the claim site. -/
def ForeignExportIntake (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting code hcode hseed fun _ placements run _ ancestry c =>
    ∀ (o : (SourceHistory.finite placements run).NonseedOccurrence)
      (role : Tile.Construction.Passes.Out.OutgoingSource.Occurrence),
      (ancestry.registration o).source = .outgoing role → role.owner ≠ c.receiver →
      ∀ r ∈ intakeRoles hcode hseed c,
        ((SourceHistory.finite placements run).placement o).position = r.move.1 →
        ¬IsClaim r ∧ ((SourceHistory.finite placements run).placement o).tile = r.move.2

/-! ## 3. Occupant classification and assembly -/

/-- Owner-`y` RET/CD material forces an actual claim of `y`. -/
theorem claimPresent_of_retCd {source : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {o : history.NonseedOccurrence}
    {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (hreg : (ancestry.registration o).source = .receiver c r) (hr : ¬IsIntake r ∨ IsClaim r) :
    ClaimPresent ancestry c.receiver := by
  have hP : SelectDescent c.receiver (ancestry.registration o).source := by
    rw [hreg]
    cases r <;> first | rfl | exact (hr.elim (fun h => h trivial) (fun h => h.elim))
  obtain ⟨a,-,hQ⟩ := exists_ancestor (selectDescent_init c.receiver)
    (selectDescent_edge c.receiver) ancestry o hP
  obtain ⟨context,ha,hy⟩ := claimOf_inv hQ
  exact ⟨a,context,ha,hy⟩

theorem embed_eq_of_cube {n : ℕ} {p : Position 3} {a b : Position 2}
    (ha : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n) p =
        Tile.Construction.Encoding.GridLayout.slice.embed a)
    (hb : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n) p =
        Tile.Construction.Encoding.GridLayout.slice.embed b) : a = b :=
  embed_injective (ha.symm.trans hb)

/-- **Case §2.2** from its residuals. -/
theorem caseHeadNoClaim_of (h1 : code.temperature = 1)
    (envelope : RegistrationEnvelope code hcode hseed)
    (stock : IntakeStock code hcode hseed) (functional : IntakeFunctional code hcode hseed)
    (claimSite : ClaimSiteUnique code hcode hseed)
    (parents : IntakeParents code hcode hseed) (sides : SidesDisjoint code hcode hseed)
    (seedR : SeedIntake code hcode hseed) (exportR : ForeignExportIntake code hcode hseed) :
    CaseHeadNoClaim code hcode hseed := by
  classical
  intro st placements run raw ancestry materials y t hdemand
      ⟨⟨child,c,role,hreg,hy⟩,hnoclaim,hnosel⟩
  subst hy
  have hund : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1
      c.receiver = none :=
    (Tile.Construction.Progress.DemandSupport.demand_support _ _ _
        (by rw [CanonicalTargetCode.system_temperature]; exact h1)
      hdemand).2.1
  have hstock := stock st placements run raw ancestry materials child c role hreg hnoclaim hnosel
      hund
  have hfun := functional st placements run raw ancestry materials child c role hreg hnoclaim hnosel
      hund
  have hclaimSite := claimSite st placements run raw ancestry materials child c role hreg hnoclaim
      hnosel hund
  have hpar := parents st placements run raw ancestry materials child c role hreg hnoclaim hnosel
      hund
  have hsides := sides st placements run raw ancestry materials child c role hreg hnoclaim hnosel
      hund
  have hseedR := seedR st placements run raw ancestry materials child c role hreg hnoclaim hnosel
      hund
  have hexport := exportR st placements run raw ancestry materials child c role hreg hnoclaim hnosel
      hund
  -- every intake site is in B(c.receiver)
  have hcubeR : ∀ r : ReceiverRole hcode hseed c,
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) r.move.1 =
        Tile.Construction.Encoding.GridLayout.slice.embed c.receiver :=
    fun r => Tile.Construction.Intake.ReceiverCube.receiverCube c r
  -- the occupant classification
  have occupant : ∀ r ∈ intakeRoles hcode hseed c, ∀ τ, st.1 r.move.1 = some τ →
      τ = r.move.2 ∧ ¬IsClaim r := by
    intro r hr τ hτ
    rcases final_seed_or_occurrence (SourceHistory.finite placements run) hτ with
        hsp | ⟨o,hpos,htile⟩
    · rcases hseedR r hr with hn | ⟨hnc,hs⟩
      · rw [hn] at hsp; cases hsp
      · rw [hs] at hsp
        exact ⟨(Option.some.inj hsp).symm,hnc⟩
    · have hnode := (ancestry.registration o).node_eq
      have henv := envelope st (SourceHistory.finite placements run) raw ancestry materials o
      have hcubeP : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          ((SourceHistory.finite placements run).placement o).position =
            Tile.Construction.Encoding.GridLayout.slice.embed c.receiver := by
        rw [hpos]; exact hcubeR r
      generalize hs : (ancestry.registration o).source = s at hnode henv
      cases s with
      | receiver c' r' =>
        have hmv : r'.move.1 = r.move.1 := by
          have := congrArg Prod.fst hnode
          simp only [AuthSource.move] at this
          rw [this,hpos]
        have hrecv : c'.receiver = c.receiver :=
          embed_eq_of_cube (hmv ▸ Tile.Construction.Intake.ReceiverCube.receiverCube c' r')
              (hcubeR r)
        have hnotclaim : IsIntake r' ∧ ¬IsClaim r' := by
          by_contra hbad
          apply hnoclaim
          rw [← hrecv]
          refine claimPresent_of_retCd ancestry hs ?_
          by_cases hi : IsIntake r'
          · exact Or.inr (by by_contra hc; exact hbad ⟨hi,hc⟩)
          · exact Or.inl hi
        by_cases hside : c'.side = c.side
        · have hcc := context_unique ancestry hs hreg hrecv hside
          subst hcc
          have hr'mem := mem_intakeRoles c' r' hnotclaim.1
          have htt : r'.move.2 = r.move.2 := hfun r' hr'mem r hr hmv
          have ht := congrArg Prod.snd hnode
          simp only [AuthSource.move] at ht
          rw [htile] at ht
          refine ⟨ht.symm.trans htt,?_⟩
          intro hrc
          have hsite : r'.move.1 = (ReceiverRole.claim : ReceiverRole hcode hseed c').move.1 := by
            rw [hmv]
            cases r <;> first | exact hrc.elim | rfl
          exact hnotclaim.2 (hclaimSite r' hr'mem hsite)
        · exact absurd hmv.symm (hsides o c' r' hs hrecv hside hnotclaim.1 hnotclaim.2 r hr)
      | selectStation sr ch =>
        exfalso
        rcases henv with hin | ⟨hf,-⟩
        · by_cases ho : sr.word.sender = c.receiver
          · exact hnosel ⟨o,Or.inl ⟨sr,ch,hs,ho⟩⟩
          · exact ho (embed_eq_of_cube hin hcubeP)
        · exact hf
      | selectReturn sr ch =>
        exfalso
        rcases henv with hin | ⟨hf,-⟩
        · by_cases ho : sr.word.sender = c.receiver
          · exact hnosel ⟨o,Or.inr ⟨sr,ch,hs,ho⟩⟩
          · exact ho (embed_eq_of_cube hin hcubeP)
        · exact hf
      | dispatch dr =>
        exfalso
        rcases henv with hin | ⟨hf,-⟩
        · by_cases ho : dr.owner = c.receiver
          · exact hnosel (dispatch_selectPresent hs ho)
          · exact ho (embed_eq_of_cube hin hcubeP)
        · exact hf
      | outgoing orr =>
        by_cases ho : orr.owner = c.receiver
        · exact (hnosel (outgoing_selectPresent hs ho)).elim
        · obtain ⟨hnc,ht⟩ := hexport o orr hs ho r hr hpos
          rw [htile] at ht
          exact ⟨ht,hnc⟩
  -- compatibility, the missing claim, and absent-entry parents
  have hcompat : Tile.Construction.Progress.FirstMissing.Compatible st.1
      (intakeScript hcode hseed c) := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    rcases hval : st.1 r.move.1 with _ | τ
    · exact Or.inl rfl
    · exact Or.inr (by rw [(occupant r hr τ hval).1])
  have hmissing : ∃ a ∈ intakeScript hcode hseed c, st.1 a.1 ≠ some a.2 := by
    have hcm := mem_intakeRoles c (.claim : ReceiverRole hcode hseed c) trivial
    refine ⟨(ReceiverRole.claim : ReceiverRole hcode hseed c).move,List.mem_map_of_mem hcm,?_⟩
    intro hpresent
    exact (occupant _ hcm _ hpresent).2 trivial
  have hstock' : ∀ a ∈ intakeScript hcode hseed c, a.2 ∈ (simulator code hcode hseed).tileSet := by
    intro a ha
    rw [Tile.Construction.Platform.Construction.simulator_stock]
    exact hstock a ha
  -- the HEAD entry is present
  have hheadPresent : ∀ r : ReceiverRole hcode hseed c, IsHeadRole r →
      st.1 r.move.1 = some r.move.2 := by
    intro r hhr
    obtain ⟨h,-,⟨col,idx,hq,hcol,hidx⟩,-⟩ := receiver_head_root ancestry hreg
    have hnode := (ancestry.registration h).node_eq
    rw [hq] at hnode
    have hpres := (SourceHistory.finite placements run).nodeAtFinal h
    cases r with
    | q6 col' idx' =>
      obtain ⟨hc',hi'⟩ := hhr
      have hcc : col' = col := Fin.ext (hc'.trans hcol.symm)
      subst hcc
      have hii : idx' = idx := Fin.ext (hi'.trans hidx.symm)
      subst hii
      simp only [AuthSource.move] at hnode
      rw [hnode]
      exact hpres
    | chain => exact hhr.elim
    | probe => exact hhr.elim
    | reset => exact hhr.elim
    | apex => exact hhr.elim
    | claim => exact hhr.elim
    | ret => exact hhr.elim
    | cd => exact hhr.elim
  have hlen : (intakeScript hcode hseed c).length = (intakeRoles hcode hseed c).length :=
    List.length_map _
  have hget : ∀ (i : Fin (intakeScript hcode hseed c).length),
      (intakeScript hcode hseed c).get i = ((intakeRoles hcode hseed c).get
          (Fin.cast hlen i)).move := by
    intro i
    unfold intakeScript
    first
      | (rw [List.get_map]; rfl)
      | (show (List.map ReceiverRole.move (intakeRoles hcode hseed c))[i.val] = _
         simp only [List.getElem_map]; rfl)
      | simp
  have hparent : ∀ i : Fin (intakeScript hcode hseed c).length,
      st.1 ((intakeScript hcode hseed c).get i).1 ≠ some ((intakeScript hcode hseed c).get i).2 →
        Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) st.1
            (intakeScript hcode hseed c) i := by
    intro i hne
    rcases hpar (Fin.cast hlen i) with hh | ⟨e,j,hj,hpos,hbond⟩
    · rw [hget i] at hne
      exact (hne (hheadPresent _ hh)).elim
    · apply Tile.Construction.Progress.FirstMissing.parentAt_of_scriptParent
      refine ⟨e,Fin.cast hlen.symm j,hj,?_,?_⟩
      · rw [hget,hget]
        simpa using hpos
      · rw [hget,hget,Tile.Construction.Platform.Construction.simulator_temperature]
        exact hbond
  obtain ⟨a,ha,-,hcan⟩ := Tile.Construction.Progress.FirstMissing.first_missing_canAttach_of_absent
    (simulator code hcode hseed) st (intakeScript hcode hseed c) hstock' hparent hcompat hmissing
  obtain ⟨r,-,rfl⟩ := List.mem_map.mp ha
  exact ⟨r.move.1,r.move.2,hcubeR r,hcan⟩

#print axioms mem_intakeRoles
#print axioms claimPresent_of_retCd
#print axioms caseHeadNoClaim_of

end
end Tile.Construction.Progress.CaseHeadNoClaim
