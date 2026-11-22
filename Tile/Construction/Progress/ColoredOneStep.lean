/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.FiniteEnvelope

/-! # `colored_one_step` reduced to one colored-script residual

`docs/r5-colored-one-step-proof.md` §§1–2 (M3 §6, M4 §2.1).

* `finiteProduces_of_between` (Lemma A): a production sandwiched inside a finite
  extension is finite (an omega run adds a fresh site at every step).
* `colored_one_step_of`: `CertifiedSteps.Step` from `FiniteDecodeLift` and the
  field's own HSE premise; HSE supplies the endpoint certificate and its
  embedding. `RelativeExtension` is not used.
* `realize_script` (Lemma B): a compatible, site-consistent script of installed
  tiles with parents is realized by a finite production that changes only its
  sites.
* `represented_after_script` (Lemma C): a production confined to `B(x) ∪ B(y)`
  that decodes `y` to `t` represents exactly `α + (y ↦ t)`.
* `finiteDecodeLift_of`: `FiniteDecodeLift` from `ColoredScript`.
* `colored_one_step_field`: the ledger field `colored_one_step`, with the single
  residual `ColoredScript`. -/
set_option autoImplicit false
namespace Tile.Construction.Progress.ColoredOneStep
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Progress.FiniteEnvelope Tile.Construction.Platform.Semantics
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

/-! ## 1. Lemma A: a production inside a finite extension is finite -/

section Generic
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Sites occupied in `X` and vacant in `base`. -/
def NewSites (base X : RawAssembly d (GluePort Label)) : Set (Position d) :=
  {p | X p ≠ none ∧ base p = none}

theorem newSites_finite (S : System d Label) {A B : S.State} (h : S.FiniteProduces A B) :
    (NewSites A.1 B.1).Finite := by
  change Relation.ReflTransGen S.OneStep A B at h
  induction h with
  | refl => exact Set.finite_empty.subset (fun p hp => hp.1 hp.2)
  | @tail M B _ hstep ih =>
    obtain ⟨q,tile,-,-,hB⟩ := hstep
    refine (ih.insert q).subset ?_
    intro p ⟨hp,hA⟩
    by_cases hpq : p = q
    · exact Or.inl hpq
    · right
      refine ⟨?_,hA⟩
      rw [hB,Configuration.place_of_ne _ _ hpq] at hp
      exact hp

theorem omega_base_le (S : System d Label) {G : S.State} (run : S.OmegaSequence G) :
    ∀ n, Configuration.IsSubconfiguration G.1 (run.state n).1
  | 0 => by rw [run.start]; exact Configuration.isSubconfiguration_refl _
  | n+1 => (omega_base_le S run n).trans ((run.step n).isSubconfiguration S)

theorem omega_newSites (S : System d Label) {G : S.State} (run : S.OmegaSequence G) :
    ∀ n, (NewSites G.1 (run.state n).1).Finite ∧ (NewSites G.1 (run.state n).1).ncard = n
  | 0 => by
    have h : NewSites G.1 (run.state 0).1 = ∅ := by
      ext p
      simp only [NewSites, run.start, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro h1 h2
      exact h1 h2
    rw [h]
    exact ⟨Set.finite_empty,Set.ncard_empty _⟩
  | n+1 => by
    obtain ⟨hfin,hcard⟩ := omega_newSites S run n
    obtain ⟨q,tile,-,hfree,hB⟩ := run.step n
    have hGq : G.1 q = none := by
      rcases hg : G.1 q with _ | τ
      · rfl
      · have := omega_base_le S run n q τ hg
        rw [hfree] at this
        cases this
    have heq : NewSites G.1 (run.state (n+1)).1 = insert q (NewSites G.1 (run.state n).1) := by
      ext p
      simp only [NewSites, Set.mem_setOf_eq, Set.mem_insert_iff]
      by_cases hpq : p = q
      · subst hpq
        simp only [hB,Configuration.place_same,ne_eq,reduceCtorEq,not_false_eq_true,true_and,
          true_or,hGq]
      · rw [hB,Configuration.place_of_ne _ _ hpq]
        simp only [hpq,false_or]
    have hnot : q ∉ NewSites G.1 (run.state n).1 := fun h => h.1 hfree
    rw [heq]
    exact ⟨hfin.insert q,by rw [Set.ncard_insert_of_notMem hnot hfin,hcard]⟩

/-- **Lemma A.** A production `G ⇒ C` with `C ⇒ Z` and a finite `G ⇒ Z` is finite. -/
theorem finiteProduces_of_between (S : System d Label) {G C Z : S.State}
    (hGC : S.Produces G C) (hCZ : S.Produces C Z) (hGZ : S.FiniteProduces G Z) :
    S.FiniteProduces G C := by
  rcases hGC with h | ⟨run,hrun⟩
  · exact h
  · exfalso
    have hZfin := newSites_finite S hGZ
    have hCZ' := hCZ.isSubconfiguration S
    have hle : ∀ n, n ≤ (NewSites G.1 Z.1).ncard := by
      intro n
      obtain ⟨-,hcard⟩ := omega_newSites S run n
      rw [← hcard]
      apply Set.ncard_le_ncard _ hZfin
      intro p ⟨hp,hG⟩
      refine ⟨?_,hG⟩
      rcases hs : (run.state n).1 p with _ | τ
      · exact (hp hs).elim
      · have hC : C.1 p = some τ := by
          rw [← hrun,System.OmegaSequence.limitState_val]
          exact run.stage_le_limitRaw S n p τ hs
        rw [hCZ' p τ hC]
        exact Option.some_ne_none τ
    have := hle ((NewSites G.1 Z.1).ncard+1)
    omega

/-! ## 2. Lemma B: realizing a compatible script -/

/-- Entries of one script at one site carry one tile. -/
def SiteConsistent (script : List (Position d × TileType d (GluePort Label))) : Prop :=
  ∀ a ∈ script, ∀ b ∈ script, a.1 = b.1 → a.2 = b.2

theorem parentAt_mono (S : System d Label) {X Y : RawAssembly d (GluePort Label)}
    (hsub : Configuration.IsSubconfiguration X Y)
    {script : List (Position d × TileType d (GluePort Label))} {i : Fin script.length}
    (h : Tile.Construction.Progress.FirstMissing.ParentAt S X script i) :
        Tile.Construction.Progress.FirstMissing.ParentAt S Y script i := by
  obtain ⟨e,nb,hb,hsrc⟩ := h
  refine ⟨e,nb,hb,?_⟩
  rcases hsrc with h | h
  · exact Or.inl h
  · exact Or.inr (hsub _ _ h)

private theorem countP_lt {α : Type*} (p q : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, q a = true → p a = true) →
      (∃ a ∈ l, p a = true ∧ q a = false) → l.countP q < l.countP p
  | [], _, ⟨a,ha,_⟩ => absurd ha List.not_mem_nil
  | b :: l, himp, ⟨a,ha,hpa,hqa⟩ => by
    have himp' : ∀ x ∈ l, q x = true → p x = true :=
      fun x hx => himp x (List.mem_cons_of_mem _ hx)
    have hle : l.countP q ≤ l.countP p := List.countP_mono_left himp'
    rw [List.countP_cons,List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rw [hpa,hqa]
      simp only [if_true,Bool.false_eq_true,if_false]
      omega
    · have ih := countP_lt p q l himp' ⟨a,ha',hpa,hqa⟩
      by_cases hqb : q b = true
      · rw [hqb,himp b List.mem_cons_self hqb]
        simp only [if_true]
        omega
      · simp only [hqb,Bool.false_eq_true,if_false]
        split <;> omega

/-- **Lemma B.** A compatible, site-consistent script of installed tiles whose
entries have parents (earlier in the script or present) is realized by a finite
production that places every entry and changes only script sites. -/
theorem realize_script (S : System d Label) (X : S.State)
    (script : List (Position d × TileType d (GluePort Label)))
    (stock : ∀ a ∈ script, a.2 ∈ S.tileSet)
    (parent : ∀ i : Fin script.length, Tile.Construction.Progress.FirstMissing.ParentAt S X.1 script
        i)
    (compatible : Tile.Construction.Progress.FirstMissing.Compatible X.1 script)
    (consistent : SiteConsistent script) :
    ∃ Z : S.State, S.FiniteProduces X Z ∧ Configuration.IsSubconfiguration X.1 Z.1 ∧
      (∀ a ∈ script, Z.1 a.1 = some a.2) ∧ (∀ p, Z.1 p ≠ X.1 p → ∃ a ∈ script, a.1 = p) := by
  classical
  let miss : S.State → Nat := fun Y => script.countP fun a => decide (Y.1 a.1 ≠ some a.2)
  suffices H : ∀ (k : Nat) (Y : S.State), miss Y ≤ k →
      (∀ i : Fin script.length, Tile.Construction.Progress.FirstMissing.ParentAt S Y.1 script i) →
      Tile.Construction.Progress.FirstMissing.Compatible Y.1 script →
      ∃ Z : S.State, S.FiniteProduces Y Z ∧ Configuration.IsSubconfiguration Y.1 Z.1 ∧
        (∀ a ∈ script, Z.1 a.1 = some a.2) ∧ (∀ p, Z.1 p ≠ Y.1 p → ∃ a ∈ script, a.1 = p) from
    H _ X le_rfl parent compatible
  intro k
  induction k with
  | zero =>
    intro Y hk hpar hcomp
    refine ⟨Y,Relation.ReflTransGen.refl,Configuration.isSubconfiguration_refl _,?_,
      fun p h => (h rfl).elim⟩
    intro a ha
    have h0 : miss Y = 0 := Nat.le_zero.mp hk
    have := List.countP_eq_zero.mp h0 a ha
    simpa using this
  | succ k ih =>
    intro Y hk hpar hcomp
    by_cases hmiss : ∃ a ∈ script, Y.1 a.1 ≠ some a.2
    · obtain ⟨a,ha,hvac,hcan⟩ :=
        Tile.Construction.Progress.FirstMissing.first_missing_canAttach S Y script stock hpar hcomp
            hmiss
      let Y' := S.attachState Y a.1 a.2 hcan
      have hY' : Y'.1 = Y.1.place a.1 a.2 := S.attachState_val Y a.1 a.2 hcan
      have hstep : S.OneStep Y Y' := S.canAttach_oneStep Y a.1 a.2 hcan
      have hsub : Configuration.IsSubconfiguration Y.1 Y'.1 := hstep.isSubconfiguration S
      have hcomp' : Tile.Construction.Progress.FirstMissing.Compatible Y'.1 script := by
        intro b hb
        by_cases hba : b.1 = a.1
        · right
          rw [hY',hba,Configuration.place_same,consistent a ha b hb hba.symm]
        · rw [hY',Configuration.place_of_ne _ _ hba]
          exact hcomp b hb
      have hlt : miss Y' < miss Y := by
        apply countP_lt
        · intro b _ hb
          simp only [decide_eq_true_eq] at hb ⊢
          intro hYb
          exact hb (hsub _ _ hYb)
        · refine ⟨a,ha,?_,?_⟩
          · simp only [decide_eq_true_eq]
            rw [hvac]
            simp
          · simp only [decide_eq_false_iff_not, not_not]
            rw [hY',Configuration.place_same]
      obtain ⟨Z,hYZ,hsubZ,hall,hchg⟩ := ih Y' (by omega)
        (fun i => parentAt_mono S hsub (hpar i)) hcomp'
      refine ⟨Z,Relation.ReflTransGen.head hstep hYZ,hsub.trans hsubZ,hall,?_⟩
      intro p hp
      by_cases hp' : Z.1 p = Y'.1 p
      · refine ⟨a,ha,?_⟩
        by_contra hne
        apply hp
        rw [hp',hY',Configuration.place_of_ne _ _ (Ne.symm hne)]
      · exact hchg p hp'
    · simp only [not_exists, not_and, not_not] at hmiss
      exact ⟨Y,Relation.ReflTransGen.refl,Configuration.isSubconfiguration_refl _,hmiss,
        fun p h => (h rfl).elim⟩

end Generic

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 3. Lemma C: the endpoint decodes to `α + (y ↦ t)` -/

/-- **Lemma C.** If `Z ⊇ G` changes only cells of `B(x) ∪ B(y)`, `x` is decoded,
`x ≠ y`, and `Z` decodes `y` to `t`, then `Z` represents `ρ(G).place y t`. -/
theorem represented_after_script {G Z : RawAssembly 3 (GluePort String)}
    {alpha : RawAssembly 2 (GluePort code.Label)} {x y : Position 2}
    {u t : TileType 2 (GluePort code.Label)}
    (hdecG : (representation code hcode hseed).represented
        Tile.Construction.Encoding.GridLayout.slice G = alpha)
    (hxy : x ≠ y) (hx : alpha x = some u)
    (hsub : Configuration.IsSubconfiguration G Z)
    (hnew : ∀ p, Z p ≠ G p → InCube code x p ∨ InCube code y p)
    (hy : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        Z y = some t) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice Z =
        alpha.place y t := by
  funext q
  by_cases hqy : q = y
  · subst hqy
    rw [Configuration.place_same]
    exact hy
  rw [Configuration.place_of_ne _ _ hqy]
  by_cases hqx : q = x
  · subst hqx
    have hG : (representation code hcode hseed).represented
        Tile.Construction.Encoding.GridLayout.slice G q = some u := by
      rw [hdecG]; exact hx
    rw [Blocks.Representation.represented_mono _ _ hsub q u hG,hx]
  · rw [← hdecG,Blocks.Representation.represented_apply,Blocks.Representation.represented_apply]
    congr 1
    apply Blocks.extract_eq_of_eq_on_cells
    intro p hp
    have hblock := (Blocks.mem_cells_iff _ _ _).mp hp
    by_contra hne
    have hinj := Tile.Construction.Encoding.GridLayout.slice.project_embed.injective
    rcases hnew p hne with h | h
    · exact hqx (hinj (hblock.symm.trans h))
    · exact hqy (hinj (hblock.symm.trans h))

/-! ## 4. The residuals -/

/-- `docs/r5-colored-one-step-proof.md` §1.2: from every Adm₀ certificate and every
legal target step, a finite simulator production representing exactly the new
target state. -/
def FiniteDecodeLift (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ {source : (simulator code hcode hseed).State} {alpha beta : (code.system hcode).State},
    (code.system hcode).Producible alpha → (code.system hcode).OneStep alpha beta →
    LineageCertificate code hcode hseed source alpha →
    ∃ finish : (simulator code hcode hseed).State,
      (simulator code hcode hseed).FiniteProduces source finish ∧
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
          finish.1 = beta.1

/-- OPEN (`docs/r5-colored-one-step-proof.md` §2.4; M3 §6 CP2 delivery followed by
the M3 receiver lift; shared with M4 CaseNoHead through `DeliveryScript`): for an
Adm₀ certificate, an undecoded `y` and a decoded face neighbour `x = y + e` whose
tile `u` binds the target tile `t`, a finite script of installed tiles with
parents, compatible with `G`, site-consistent, inside `B(x) ∪ B(y)`, whose
presence decodes `y` to `t`. -/
def ColoredScript (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (G : (simulator code hcode hseed).State) (alpha : (code.system hcode).State),
    LineageCertificate code hcode hseed G alpha →
    ∀ (y : Position 2) (e : Direction 2) (u t : TileType 2 (GluePort code.Label)),
      alpha.1 y = none → alpha.1 (Position.translate e.step y) = some u →
      t ∈ (code.system hcode).tileSet →
      0 < bondStrength (code.system hcode).glue.interactionLaw t u e →
      ∃ script : List (Position 3 × TileType 3 (GluePort String)),
        (∀ a ∈ script, a.2 ∈
            Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) ∧
        (∀ i : Fin script.length,
          Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) G.1 script
              i) ∧
        Tile.Construction.Progress.FirstMissing.Compatible G.1 script ∧ SiteConsistent script ∧
        (∀ a ∈ script, InCube code (Position.translate e.step y) a.1 ∨ InCube code y a.1) ∧
        ∀ X : RawAssembly 3 (GluePort String), Configuration.IsSubconfiguration G.1 X →
          (∀ a ∈ script, X a.1 = some a.2) →
          (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
              X y = some t

/-! ## 5. Reductions -/

/-- §1.4: `Step` from the finite lift and HSE. -/
theorem colored_one_step_of (lift : FiniteDecodeLift code hcode hseed)
    (hse : CertifiedSteps.HSE (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed)) :
    CertifiedSteps.Step (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) := by
  intro source alpha beta hprod hstep certificate
  obtain ⟨Z,hfin,hdec⟩ := lift hprod hstep certificate
  obtain ⟨core⟩ := hse hprod certificate (Or.inl (Relation.ReflTransGen.single hstep))
    (Or.inl hfin) hdec
  exact ⟨⟨core.core,core.coreCertificate,
    finiteProduces_of_between _ core.before core.after hfin,core.preserves⟩⟩

/-- §2.4: the finite lift from the colored script, at temperature one. -/
theorem finiteDecodeLift_of (h1 : code.temperature = 1)
    (hcol : ColoredScript code hcode hseed) : FiniteDecodeLift code hcode hseed := by
  intro source alpha beta _hprod hstep cert
  obtain ⟨y,t,ht,hfree,hbeta⟩ := hstep
  have hstr : (code.system hcode).temperature ≤
      attachmentStrength (code.system hcode).glue.interactionLaw alpha.1 y t := by
    apply (stable_place_iff_attachmentStrength alpha.2.2.2 alpha.2.2.1.nonempty hfree).mp
    rw [← hbeta]
    exact beta.2.2.2
  have hen : EnabledAt 1 (code.system hcode).glue.interactionLaw alpha.1 y t := by
    refine ⟨hfree,?_⟩
    rw [CanonicalTargetCode.system_temperature,h1] at hstr
    exact hstr
  obtain ⟨-,e,hside⟩ := (enabledAt_one_iff _ _ _ _).mp hen
  unfold SupportingSide contribution at hside
  rcases hxval : alpha.1 (Position.translate e.step y) with _ | u
  · rw [hxval] at hside
    exact (Nat.lt_irrefl 0 hside).elim
  rw [hxval] at hside
  obtain ⟨script,hstock,hpar,hcomp,hcons,hin,hdecy⟩ :=
    hcol source alpha cert y e u t hfree hxval ht hside
  have hstock' : ∀ a ∈ script, a.2 ∈ (simulator code hcode hseed).tileSet := by
    intro a ha
    rw [Tile.Construction.Platform.Construction.simulator_stock]
    exact hstock a ha
  obtain ⟨Z,hfin,hsub,hall,hchg⟩ :=
    realize_script (simulator code hcode hseed) source script hstock' hpar hcomp hcons
  refine ⟨Z,hfin,?_⟩
  have hxy : Position.translate e.step y ≠ y := by
    intro h
    rw [h] at hxval
    rw [hfree] at hxval
    cases hxval
  rw [hbeta]
  apply represented_after_script cert.decode_eq hxy hxval hsub
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := hchg p hp
    exact hin a ha
  · exact hdecy Z.1 hsub hall

/-- **The ledger field `colored_one_step`**
(`Tile.Construction.Platform.PointwiseUniversalReduction.lean` lines 130–145) from its single
residual `ColoredScript`. -/
theorem colored_one_step_field
    (hcolored : ∀ (certificate :
        Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      ColoredScript code hcode hseed) :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      RelativeExtension code hcode hseed →
      CertifiedSteps.HSE (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) →
      CertifiedSteps.Step (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) := by
  intro certificate valid hprefix hheader hkeys hclosures hresidue hlft htrv code hcode h1 hseed
    _ hse
  exact colored_one_step_of
    (finiteDecodeLift_of h1
      (hcolored certificate valid hprefix hheader hkeys hclosures hresidue hlft htrv
        code hcode h1 hseed)) hse

#print axioms newSites_finite
#print axioms omega_newSites
#print axioms finiteProduces_of_between
#print axioms parentAt_mono
#print axioms realize_script
#print axioms represented_after_script
#print axioms FiniteDecodeLift
#print axioms ColoredScript
#print axioms colored_one_step_of
#print axioms finiteDecodeLift_of
#print axioms colored_one_step_field

end
end Tile.Construction.Progress.ColoredOneStep
