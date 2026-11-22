/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.CaseHeadNoClaim
import Tile.Construction.Labels.EnvelopeInduction
import Tile.Construction.Seed.Interior

/-! # M4 §2.3: a claim exists, but its SELECT entry has not been born

`docs/r5-m4-proof.md` §2.3 (lines 121–141), an earlier draft `M4-CLAIMED-PREENTRY.md`.
Keep the actual claim `Q` of context `c`. The prescribed list is the claim,
the RET walk, the C'/D' (CD) route and the SELECT entry LU (an anchored SELECT
station of column 0, slot 0, exactly the target of the `receiverSelect` edge).
Every list site of `X` is vacant or exact and the LU site is not exact, so the
first missing tile is enabled in `B(y)`.

## Proved here from the actual history

* one claim per receiver: the claim sits at the receiver's centre, run sites are
  distinct, so every actual claim of `y` is the claim of `c`
  (`claim_context_unique`); RET/CD/claim material of a context descends from
  that context's own claim (`retCd_own_claim`), so all actual RET/CD/claim
  material of `y` is material of `c`;
* occupant classification at every list site (same context: RET/CD exact by
  functionality, intake and claim excluded statically; other sides: only
  intake, excluded statically; other receivers: own cubes; owner-`y` SELECT
  absent by the case, owner-`y` dispatch/outgoing absent by
  `Tile.Construction.Progress.OwnerDescent`; foreign SELECT/dispatch: own cubes; foreign outgoing:
  depth ≤ 122 against the deep list sites);
* the claim entry is present; the LU entry is missing (an exact LU occupant
  would be owner-`y` SELECT material);
* assembly via `first_missing_canAttach_of_absent`.

## Residuals

```
CaseClaimNoEntry
 ├─ RegistrationEnvelope, SelectCube      (shared with finite_clean_and_root_ownership)
 ├─ PreEntryScript   static  an LU entry role; installed tiles; earlier positive parents
 ├─ RetCdFunctional  static  one tile per RET/CD site; no RET/CD role at an LU site
 ├─ OwnIntakeClear   static  own intake/claim roles miss RET/CD/LU sites (the source analysis geometry)
 ├─ LosingIntakeClear        other-side actual intake misses RET/CD/LU (selected cone)
 └─ PreEntryDeep     static  RET/CD/LU sites deeper than 122 from every face
```

The seed is vacant on the deep RET/CD/LU sites of the undecoded `y`
(`Tile.Construction.Seed.Interior.seed_vacant_of_deep`), so no seed residual remains.
```
``` -/
set_option autoImplicit false
namespace Tile.Construction.Progress.CaseClaimNoEntry
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope
open Tile.Construction.Progress.OwnerDescent
open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership
open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Seed.Interior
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

/-! ## 1. The pre-entry list -/

/-- RET and CD roles. -/
def IsRetCd {c : ReceiverContext code} : ReceiverRole hcode hseed c → Prop
  | .ret _ => True
  | .cd _ => True
  | _ => False

/-- The SELECT entry LU of context `c`: the anchored station of column 0,
slot 0 (the target data of `AuthSourceEdge.receiverSelect`). -/
def IsEntryRole (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code)
    (role : SelectStationRole) : Prop :=
  role.word = c.selectWord ∧ role.side = c.selectSide ∧ role.odd = false ∧
    role.frame = c.selectFrame hcode hseed ∧ role.column.val = 0 ∧ role.slot.val = 0

/-- Claim, RET walk, CD route, in birth order. -/
def preEntryRoles (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code) :
    List (ReceiverRole hcode hseed c) :=
  .claim :: ((List.finRange (c.retMoves hcode hseed).length).map (fun i => .ret i) ++
    (List.finRange (c.cdMoves hcode hseed).length).map (fun i => .cd i))

/-- The full prescribed list ending in the LU tile. -/
def preEntryScript (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code)
    (lu : SelectStationRole) : List (Position 3 × TileType 3 (GluePort String)) :=
  (preEntryRoles hcode hseed c).map ReceiverRole.move ++ [(lu.position,lu.tile)]

theorem preEntryRoles_cases {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (h : r ∈ preEntryRoles hcode hseed c) : IsClaim r ∨ IsRetCd r := by
  unfold preEntryRoles at h
  rcases List.mem_cons.mp h with rfl | h
  · exact Or.inl trivial
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i,-,rfl⟩ := List.mem_map.mp h; exact Or.inr trivial
    · obtain ⟨i,-,rfl⟩ := List.mem_map.mp h; exact Or.inr trivial

/-! ## 2. Residual statements -/

/-- The actual setting of §2.3: a finite actual history with authenticated
records, an actual claim of context `c`, no owner SELECT material, and the
receiver block undecoded. -/
def Setting3 (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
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
      ¬SelectPresent ancestry c.receiver →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
          c.receiver = none →
      P st placements run raw ancestry c

/-- OPEN, static (§2.3 lines 127–133): an LU entry role exists, every list tile
is installed, and every non-claim entry has an earlier positive parent
(literal route certificates; C' once as RET's unplaced successor). -/
def PreEntryScript (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting3 code hcode hseed fun _ _ _ _ _ c =>
    ∃ lu : SelectStationRole, IsEntryRole hcode hseed c lu ∧
      (∀ a ∈ preEntryScript hcode hseed c lu, a.2 ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) ∧
      ∀ i : Fin (preEntryScript hcode hseed c lu).length, 0 < i.val →
        Tile.Construction.Progress.FirstMissing.ScriptParent (simulator code hcode hseed)
            (preEntryScript hcode hseed c lu) i

/-- OPEN, static: one tile per RET/CD site of `c`, and no RET/CD role of `c`
at an LU site. -/
def RetCdFunctional (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting3 code hcode hseed fun _ _ _ _ _ c =>
    (∀ r r' : ReceiverRole hcode hseed c, IsRetCd r → IsRetCd r' →
      r.move.1 = r'.move.1 → r.move.2 = r'.move.2) ∧
    ∀ (lu : SelectStationRole), IsEntryRole hcode hseed c lu →
      ∀ r : ReceiverRole hcode hseed c, IsRetCd r → r.move.1 ≠ lu.position

/-- OPEN, static (§2.3 line 137, winning intake separation; claim window):
the own intake roles and the claim of `c` miss every RET/CD site and LU site. -/
def OwnIntakeClear (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting3 code hcode hseed fun _ _ _ _ _ c =>
    ∀ r' : ReceiverRole hcode hseed c, ¬IsRetCd r' →
      (∀ r : ReceiverRole hcode hseed c, IsRetCd r → r.move.1 ≠ r'.move.1) ∧
      ∀ lu : SelectStationRole, IsEntryRole hcode hseed c lu → lu.position ≠ r'.move.1

/-- OPEN (§2.3 line 137: losing intakes miss the winner's native selected
cone): actual intake material of another side misses RET/CD/LU sites. -/
def LosingIntakeClear (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting3 code hcode hseed fun _ placements run _ ancestry c =>
    ∀ (o' : (SourceHistory.finite placements run).NonseedOccurrence)
      (c' : ReceiverContext code) (r' : ReceiverRole hcode hseed c'),
      (ancestry.registration o').source = .receiver c' r' →
      c'.receiver = c.receiver → c'.side ≠ c.side → IsIntake r' → ¬IsClaim r' →
      (∀ r : ReceiverRole hcode hseed c, IsRetCd r → r.move.1 ≠ r'.move.1) ∧
      ∀ lu : SelectStationRole, IsEntryRole hcode hseed c lu → lu.position ≠ r'.move.1

/-- OPEN, static (§2.3 line 137: foreign outgoing material has depth at most
122 while this region is deeper): RET/CD and LU sites are deep. -/
def PreEntryDeep (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Setting3 code hcode hseed fun _ _ _ _ _ c =>
    (∀ r : ReceiverRole hcode hseed c, IsRetCd r → Deep code.tiles.length r.move.1) ∧
    ∀ lu : SelectStationRole, IsEntryRole hcode hseed c lu → Deep code.tiles.length lu.position

/-! ## 3. One claim per receiver -/

/-- RET/CD/claim material of a context, and that context's claim. -/
def OwnRetCd (c : ReceiverContext code) (s : AuthSource code hcode hseed) : Prop :=
  ∃ r : ReceiverRole hcode hseed c, (IsRetCd r ∨ IsClaim r) ∧ s = .receiver c r

def OwnClaim (c : ReceiverContext code) (s : AuthSource code hcode hseed) : Prop :=
  s = .receiver c .claim

theorem ownRetCd_init (c : ReceiverContext code) (s : AuthSource code hcode hseed)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (h : s.Initial parent self)
    (hP : OwnRetCd c s) : OwnClaim c s := by
  obtain ⟨r,hr,rfl⟩ := hP
  cases r with
  | claim => rfl
  | q6 => exact (hr.elim id id).elim
  | chain => exact h.elim
  | probe => exact h.elim
  | reset => exact h.elim
  | apex => exact h.elim
  | ret => exact h.elim
  | cd => exact h.elim

theorem ownRetCd_edge (c : ReceiverContext code) (ref :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (s t : AuthSource code hcode hseed) (hedge : AuthSourceEdge ref s t)
    (hP : OwnRetCd c t) : OwnClaim c t ∨ OwnRetCd c s := by
  obtain ⟨r,hr,hrole⟩ := hP
  cases hedge with
  | receiver context before after edge =>
    simp only [AuthSource.receiver.injEq] at hrole
    obtain ⟨rfl,hheq⟩ := hrole
    cases hheq
    cases edge with
    | claim i tip => exact Or.inl rfl
    | claimRet i first => exact Or.inr ⟨.claim,Or.inr trivial,rfl⟩
    | ret i j next => exact Or.inr ⟨.ret i,Or.inl trivial,rfl⟩
    | retCd i j last first => exact Or.inr ⟨.ret i,Or.inl trivial,rfl⟩
    | cd i j next => exact Or.inr ⟨.cd i,Or.inl trivial,rfl⟩
    | q6 => exact (hr.elim id id).elim
    | q6Column => exact (hr.elim id id).elim
    | q6Chain => exact (hr.elim id id).elim
    | chain => exact (hr.elim id id).elim
    | chainProbe => exact (hr.elim id id).elim
    | probe => exact (hr.elim id id).elim
    | probeReset => exact (hr.elim id id).elim
    | reset => exact (hr.elim id id).elim
    | resetProbe => exact (hr.elim id id).elim
    | probeApex => exact (hr.elim id id).elim
    | apex => exact (hr.elim id id).elim
  | outgoingReceiver before context column index =>
    simp only [AuthSource.receiver.injEq] at hrole
    obtain ⟨rfl,hheq⟩ := hrole
    cases hheq
    exact (hr.elim id id).elim
  | receiverSelect => cases hrole
  | selectStation => cases hrole
  | selectReset => cases hrole
  | selectReturn => cases hrole
  | selectDispatch => cases hrole
  | dispatch => cases hrole
  | dispatchOutgoing => cases hrole
  | outgoing => cases hrole

/-- RET/CD/claim material of a context has an actual claim of that same context. -/
theorem retCd_own_claim {source : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {o : history.NonseedOccurrence}
    {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (hreg : (ancestry.registration o).source = .receiver c r) (hr : IsRetCd r ∨ IsClaim r) :
    ∃ q : history.NonseedOccurrence, (ancestry.registration q).source = .receiver c .claim := by
  obtain ⟨q,-,hq⟩ := exists_ancestor (ownRetCd_init c) (ownRetCd_edge c) ancestry o ⟨r,hr,hreg⟩
  exact ⟨q,hq⟩

/-- The centre depends only on the receiver block. -/
theorem centre_eq {c₁ c₂ : ReceiverContext code} (h : c₁.receiver = c₂.receiver) :
    c₁.centre hcode hseed = c₂.centre hcode hseed := by
  unfold ReceiverContext.centre
  rw [h]

/-- **One claim per receiver** in a finite actual history. -/
theorem claim_context_unique {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    {q₁ q₂ : (SourceHistory.finite placements run).NonseedOccurrence}
    {c₁ c₂ : ReceiverContext code}
    (h₁ : (ancestry.registration q₁).source = .receiver c₁ .claim)
    (h₂ : (ancestry.registration q₂).source = .receiver c₂ .claim)
    (hr : c₁.receiver = c₂.receiver) : c₁ = c₂ := by
  have n₁ := (ancestry.registration q₁).node_eq
  have n₂ := (ancestry.registration q₂).node_eq
  rw [h₁] at n₁
  rw [h₂] at n₂
  have p₁ := congrArg Prod.fst n₁
  have p₂ := congrArg Prod.fst n₂
  simp only [AuthSource.move,ReceiverRole.move] at p₁ p₂
  have hq : q₁ = q₂ := finite_occurrence_eq_of_position
    (p₁.symm.trans ((centre_eq hr).trans p₂))
  subst hq
  rw [h₁] at h₂
  simp only [AuthSource.receiver.injEq] at h₂
  exact h₂.1

/-! ## 4. Occupant classification and assembly -/

/-- **Case §2.3** from its residuals. -/
theorem caseClaimNoEntry_of (h1 : code.temperature = 1)
    (envelope : RegistrationEnvelope code hcode hseed)
    (selectCube : Tile.Construction.Labels.EnvelopeInduction.SelectCube code hcode hseed)
    (scriptR : PreEntryScript code hcode hseed) (functional : RetCdFunctional code hcode hseed)
    (own : OwnIntakeClear code hcode hseed) (losing : LosingIntakeClear code hcode hseed)
    (deep : PreEntryDeep code hcode hseed) :
    CaseClaimNoEntry code hcode hseed := by
  classical
  intro st placements run raw ancestry materials y t hdemand ⟨⟨child,c,hreg,hy⟩,hnosel⟩
  subst hy
  have hund : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1
      c.receiver = none :=
    (Tile.Construction.Progress.DemandSupport.demand_support _ _ _
        (by rw [CanonicalTargetCode.system_temperature]; exact h1)
      hdemand).2.1
  obtain ⟨lu,hlu,hstock,hpar⟩ := scriptR st placements run raw ancestry materials child c hreg
      hnosel hund
  obtain ⟨hfun,hfunLu⟩ := functional st placements run raw ancestry materials child c hreg hnosel
      hund
  have hown := own st placements run raw ancestry materials child c hreg hnosel hund
  have hlosing := losing st placements run raw ancestry materials child c hreg hnosel hund
  obtain ⟨hdeep,hdeepLu⟩ := deep st placements run raw ancestry materials child c hreg hnosel hund
  have hnotOrigin : c.receiver ≠ (nativeSeedInput code hseed).origin :=
    ne_origin_of_undecoded (Or.inl (run.toFiniteProduces _)) hund
  have hcubeR : ∀ r : ReceiverRole hcode hseed c,
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) r.move.1 =
        Tile.Construction.Encoding.GridLayout.slice.embed c.receiver :=
    fun r => Tile.Construction.Intake.ReceiverCube.receiverCube c r
  have hcubeLu : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      lu.position =
      Tile.Construction.Encoding.GridLayout.slice.embed c.receiver := by
    obtain ⟨hw,hs,ho,hf,-⟩ := hlu
    have := selectCube lu ⟨c,hw,hs,ho,hf⟩
    rw [this,hw]
    rfl
  /- A generic occupant at a deep site `p` of `B(c.receiver)` that is a RET/CD
  site or the LU site: it is RET/CD material of `c` at a RET/CD site. -/
  have occupant : ∀ (p : Position 3) (τ : TileType 3 (GluePort String)),
      ((∃ r : ReceiverRole hcode hseed c, IsRetCd r ∧ r.move.1 = p) ∨ p = lu.position) →
      st.1 p = some τ →
      ∃ r : ReceiverRole hcode hseed c, IsRetCd r ∧ r.move.1 = p ∧ r.move.2 = τ := by
    intro p τ hsite hτ
    have hcubeP : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p =
        Tile.Construction.Encoding.GridLayout.slice.embed c.receiver := by
      rcases hsite with ⟨r,-,rfl⟩ | rfl
      · exact hcubeR r
      · exact hcubeLu
    have hdeepP : Deep code.tiles.length p := by
      rcases hsite with ⟨r,hr,rfl⟩ | rfl
      · exact hdeep r hr
      · exact hdeepLu lu hlu
    rcases final_seed_or_occurrence (SourceHistory.finite placements run) hτ with
        hsp | ⟨o,hpos,htile⟩
    · exfalso
      rw [seed_vacant_of_deep hnotOrigin hcubeP hdeepP] at hsp
      cases hsp
    · have hnode := (ancestry.registration o).node_eq
      have henv := envelope st (SourceHistory.finite placements run) raw ancestry materials o
      rw [hpos] at henv
      generalize hs : (ancestry.registration o).source = s at hnode henv
      cases s with
      | receiver c' r' =>
        have hmv : r'.move.1 = p := by
          have := congrArg Prod.fst hnode
          simp only [AuthSource.move] at this
          rw [this,hpos]
        have hrecv : c'.receiver = c.receiver :=
          embed_eq_of_cube (hmv ▸ Tile.Construction.Intake.ReceiverCube.receiverCube c' r') hcubeP
        by_cases hrc : IsRetCd r' ∨ IsClaim r'
        · -- RET/CD/claim material of y is material of c
          obtain ⟨q,hq⟩ := retCd_own_claim ancestry hs hrc
          have hcc := claim_context_unique ancestry hq hreg hrecv
          subst hcc
          rcases hrc with hrd | hcl
          · refine ⟨r',hrd,hmv,?_⟩
            have ht := congrArg Prod.snd hnode
            simp only [AuthSource.move] at ht
            rw [ht,htile]
          · exfalso
            cases r' <;> try exact hcl.elim
            rcases hsite with ⟨r,hr,hrp⟩ | rfl
            · exact (hown .claim id).1 r hr (hrp.trans hmv.symm)
            · exact (hown .claim id).2 lu hlu hmv.symm
        · exfalso
          have hint : IsIntake r' := by
            cases r' <;> first | trivial | exact hrc (Or.inl trivial)
          have hncl : ¬IsClaim r' := fun h => hrc (Or.inr h)
          by_cases hside : c'.side = c.side
          · have hcc := context_unique ancestry hs hreg hrecv hside
            subst hcc
            rcases hsite with ⟨r,hr,hrp⟩ | rfl
            · exact (hown r' (fun h => hrc (Or.inl h))).1 r hr (hrp.trans hmv.symm)
            · exact (hown r' (fun h => hrc (Or.inl h))).2 lu hlu hmv.symm
          · rcases hsite with ⟨r,hr,hrp⟩ | rfl
            · exact (hlosing o c' r' hs hrecv hside hint hncl).1 r hr (hrp.trans hmv.symm)
            · exact (hlosing o c' r' hs hrecv hside hint hncl).2 lu hlu hmv.symm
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
        exfalso
        rcases henv with hin | ⟨-,f,-,hdepth⟩
        · by_cases ho : orr.owner = c.receiver
          · exact hnosel (outgoing_selectPresent hs ho)
          · exact ho (embed_eq_of_cube hin hcubeP)
        · have := hdeepP f
          omega
  have hlen : (preEntryScript hcode hseed c lu).length =
      (preEntryRoles hcode hseed c).length + 1 := by
    simp [preEntryScript]
  -- script membership
  have hmemScript : ∀ a ∈ preEntryScript hcode hseed c lu,
      (∃ r ∈ preEntryRoles hcode hseed c, r.move = a) ∨ a = (lu.position,lu.tile) := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨r,hr,rfl⟩
    · exact Or.inr (List.mem_singleton.mp h)
  have hclaimPresent : st.1 (ReceiverRole.claim : ReceiverRole hcode hseed c).move.1 =
      some (ReceiverRole.claim : ReceiverRole hcode hseed c).move.2 := by
    have hnode := (ancestry.registration child).node_eq
    rw [hreg] at hnode
    simp only [AuthSource.move] at hnode
    rw [hnode]
    exact (SourceHistory.finite placements run).nodeAtFinal child
  have hcompat : Tile.Construction.Progress.FirstMissing.Compatible st.1
      (preEntryScript hcode hseed c lu) := by
    intro a ha
    rcases hval : st.1 a.1 with _ | τ
    · exact Or.inl rfl
    · right
      rcases hmemScript a ha with ⟨r,hr,rfl⟩ | rfl
      · rcases preEntryRoles_cases hr with hcl | hrd
        · cases r <;> try exact hcl.elim
          rw [hclaimPresent] at hval
          exact hval.symm
        · obtain ⟨r',hrd',hp,ht⟩ := occupant r.move.1 τ (Or.inl ⟨r,hrd,rfl⟩) hval
          rw [← ht,hfun r r' hrd hrd' hp.symm]
      · exfalso
        obtain ⟨r',hrd',hp,-⟩ := occupant lu.position τ (Or.inr rfl) hval
        exact hfunLu lu hlu r' hrd' hp
  have hmissing : ∃ a ∈ preEntryScript hcode hseed c lu, st.1 a.1 ≠ some a.2 := by
    refine ⟨(lu.position,lu.tile),List.mem_append_right _ (List.mem_singleton_self _),?_⟩
    intro hval
    obtain ⟨r',hrd',hp,-⟩ := occupant lu.position lu.tile (Or.inr rfl) hval
    exact hfunLu lu hlu r' hrd' hp
  have hstock' : ∀ a ∈ preEntryScript hcode hseed c lu, a.2 ∈
      (simulator code hcode hseed).tileSet := by
    intro a ha
    rw [Tile.Construction.Platform.Construction.simulator_stock]
    exact hstock a ha
  have hparent : ∀ i : Fin (preEntryScript hcode hseed c lu).length,
      st.1 ((preEntryScript hcode hseed c lu).get i).1 ≠
          some ((preEntryScript hcode hseed c lu).get i).2 →
        Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) st.1
            (preEntryScript hcode hseed c lu) i := by
    intro i hne
    by_cases hi : i.val = 0
    · exfalso
      apply hne
      have h0 : (preEntryScript hcode hseed c lu).get i =
          (ReceiverRole.claim : ReceiverRole hcode hseed c).move := by
        rw [List.get_eq_getElem]
        simp only [hi]
        rfl
      rw [h0]
      exact hclaimPresent
    · exact Tile.Construction.Progress.FirstMissing.parentAt_of_scriptParent _ _ _ _
        (hpar i (Nat.pos_of_ne_zero hi))
  obtain ⟨a,ha,-,hcan⟩ := Tile.Construction.Progress.FirstMissing.first_missing_canAttach_of_absent
    (simulator code hcode hseed) st (preEntryScript hcode hseed c lu) hstock' hparent hcompat
        hmissing
  refine ⟨a.1,a.2,?_,hcan⟩
  rcases hmemScript a ha with ⟨r,-,rfl⟩ | rfl
  · exact hcubeR r
  · exact hcubeLu

#print axioms preEntryRoles_cases
#print axioms ownRetCd_edge
#print axioms retCd_own_claim
#print axioms claim_context_unique
#print axioms caseClaimNoEntry_of

end
end Tile.Construction.Progress.CaseClaimNoEntry
