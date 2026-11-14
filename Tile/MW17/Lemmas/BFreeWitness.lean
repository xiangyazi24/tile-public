/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Alive
import Tile.MW17.Lemmas.CeilingReplay
import Tile.MW17.Definitions.Def_Tile_ATAM_Ancestry_r3
import Tile.MW17.Definitions.Def_Tile_ATAM_Replay_r3
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
Original-source finite B-free witness reconstruction iff.
All positions, original tile types and positive original ports are retained.
No new ATAM semantics, axioms, sorry, admit, unsafe or code execution.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe v
variable {Label : Type v} [DecidableEq Label]

private def bFreeCeiling (S : System 2 Label)
    (gamma : S.State) (B : Finset Pos) :
    RawAssembly 2 (GluePort Label) :=
  fun p => if p ∈ B then none else gamma.1 p

private theorem bFreeCeiling_le_gamma
    (S : System 2 Label) (gamma : S.State) (B : Finset Pos) :
    Configuration.IsSubconfiguration
      (bFreeCeiling S gamma B) gamma.1 := by
  intro p t ht
  by_cases hb : p ∈ B
  · simp [bFreeCeiling, hb] at ht
  · simpa [bFreeCeiling, hb] using ht

private theorem seed_le_bFreeCeiling
    (S : System 2 Label) (gamma : S.State) (B : Finset Pos)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (havoid : ∀ p ∈ B, S.seed p = none) :
    Configuration.IsSubconfiguration S.seedState.1
      (bFreeCeiling S gamma B) := by
  have hs := hgamma.isSubconfiguration S
  intro p t hp
  have hnot : p ∉ B := by
    intro hb
    have hn := havoid p hb
    change S.seed p = some t at hp
    rw [hn] at hp
    cases hp
  simpa [bFreeCeiling, hnot] using hs p t hp

private def BFreeEdge
    (S : System 2 Label) (gamma : S.State) (B : Finset Pos) :
    Pos → Pos → Prop :=
  Geometry.RestrictedEdge
    (Bonded S.glue.interactionLaw gamma.1)
    (bFreeCeiling S gamma B).support

def BFreeSeedReachable
    (S : System 2 Label) (gamma : S.State) (B : Finset Pos)
    (p : Pos) : Prop :=
  ∃ root, root ∈ S.seed.support ∧
    Relation.ReflTransGen (BFreeEdge S gamma B) root p

private theorem ceiling_value_of_support
    (S : System 2 Label) (gamma : S.State) (B : Finset Pos)
    {p : Pos} (hp : p ∈ (bFreeCeiling S gamma B).support) :
    ∃ t, bFreeCeiling S gamma B p = some t := by
  cases h : bFreeCeiling S gamma B p with
  | none =>
      have hn : bFreeCeiling S gamma B p ≠ none := hp
      exact (hn h).elim
  | some t => exact ⟨t, rfl⟩

/-- Realize an actual B-free positive graph walk as a finite original
source production. Every graph step is a real matching original face
pair. Vacant targets attach; equal occupied targets are skipped. -/
private theorem realize_BFree_walk
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (gamma : S.State) (B : Finset Pos)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (havoid : ∀ p ∈ B, S.seed p = none)
    (root p : Pos)
    (hroot : root ∈ S.seed.support)
    (hwalk : Relation.ReflTransGen (BFreeEdge S gamma B)
      root p) :
    ∃ kappa : S.State,
      S.FiniteProduces S.seedState kappa ∧
      Configuration.IsSubconfiguration kappa.1
        (bFreeCeiling S gamma B) ∧
      kappa.1 p = bFreeCeiling S gamma B p ∧
      p ∈ (bFreeCeiling S gamma B).support := by
  have hseed :=
    seed_le_bFreeCeiling S gamma B hgamma havoid
  induction hwalk with
  | refl =>
      cases hr : S.seed root with
      | none =>
          have hs : S.seed root ≠ none := hroot
          exact (hs hr).elim
      | some t =>
          have hc : bFreeCeiling S gamma B root = some t :=
            hseed root t hr
          refine ⟨S.seedState, S.seed_finitelyProduces_self,
            hseed, ?_, ?_⟩
          · change S.seed root = bFreeCeiling S gamma B root
            rw [hr, hc]
          · change bFreeCeiling S gamma B root ≠ none
            rw [hc]
            simp
  | @tail x y hprefix hedge ih =>
      obtain ⟨kappa, hrun, hkceil, hxEq, _⟩ := ih
      obtain ⟨tx, hcx⟩ :=
        ceiling_value_of_support S gamma B hedge.1
      obtain ⟨ty, hcy⟩ :=
        ceiling_value_of_support S gamma B hedge.2.1
      have hparent : kappa.1 x = some tx := by
        rw [hxEq, hcx]
      have hgammax : gamma.1 x = some tx :=
        (bFreeCeiling_le_gamma S gamma B) x tx hcx
      have hgammay : gamma.1 y = some ty :=
        (bFreeCeiling_le_gamma S gamma B) y ty hcy
      have hpositive :
          PositiveRouteStep S.glue.interactionLaw
            (x, tx) (y, ty) :=
        PositiveRouteStep.of_bonded hgammax hgammay
          hedge.2.2
      cases hy : kappa.1 y with
      | none =>
          have hinventory : ty ∈ S.tileSet :=
            gamma.2.1 y ty hgammay
          have hattach : S.CanAttach kappa y ty :=
            System.CanAttach.of_positiveRouteStep
              S htemp kappa (parent := (x, tx)) (child := (y, ty))
                hparent hinventory hy hpositive
          let next := S.attachState kappa y ty hattach
          have hone : S.OneStep kappa next :=
            S.canAttach_oneStep kappa y ty hattach
          have hnextCeil :
              Configuration.IsSubconfiguration next.1
                (bFreeCeiling S gamma B) := by
            rw [S.attachState_val]
            exact Configuration.place_le_of_le_of_value
              hkceil y ty hcy
          refine ⟨next, hrun.tail hone, hnextCeil, ?_,
            hedge.2.1⟩
          change (S.attachState kappa y ty hattach).1 y =
            bFreeCeiling S gamma B y
          rw [S.attachState_val, Configuration.place_same, hcy]
      | some old =>
          have hco : bFreeCeiling S gamma B y = some old :=
            hkceil y old hy
          have heq : old = ty :=
            Configuration.value_unique hco hcy
          refine ⟨kappa, hrun, hkceil, ?_, hedge.2.1⟩
          rw [hy, heq, hcy]

/-- Finite simultaneously installed full-typed witnesses, with no
pre-supplied witness productions. Paths are extracted from reachability. -/
theorem finite_BFree_witness_core
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (gamma : S.State) (B : Finset Pos)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (havoid : ∀ p ∈ B, S.seed p = none)
    (targets : List (PTile Label))
    (htyped : ∀ w ∈ targets, gamma.1 w.1 = some w.2)
    (hreaches : ∀ w ∈ targets,
      BFreeSeedReachable S gamma B w.1) :
    ∃ kappa : S.State,
      S.FiniteProduces S.seedState kappa ∧
      Configuration.IsSubconfiguration kappa.1
        (bFreeCeiling S gamma B) ∧
      ∀ w ∈ targets, kappa.1 w.1 = some w.2 := by
  have hseed :=
    seed_le_bFreeCeiling S gamma B hgamma havoid
  induction targets with
  | nil =>
      refine ⟨S.seedState, S.seed_finitelyProduces_self,
        hseed, ?_⟩
      intro w hw
      simp at hw
  | cons w rest ih =>
      have htypedRest : ∀ z ∈ rest,
          gamma.1 z.1 = some z.2 := by
        intro z hz
        exact htyped z (List.mem_cons_of_mem w hz)
      have hreachRest : ∀ z ∈ rest,
          BFreeSeedReachable S gamma B z.1 := by
        intro z hz
        exact hreaches z (List.mem_cons_of_mem w hz)
      obtain ⟨kappa, hk, hkceil, hretained⟩ :=
        ih htypedRest hreachRest
      obtain ⟨root, hroot, hpath⟩ :=
        hreaches w (by simp)
      obtain ⟨routeState, hroute, hrouteCeil, hrouteEq,
          hrouteSupport⟩ :=
        realize_BFree_walk S htemp gamma B hgamma
          havoid root w.1 hroot hpath
      obtain ⟨value, hcv⟩ :=
        ceiling_value_of_support S gamma B hrouteSupport
      have hgv : gamma.1 w.1 = some value :=
        (bFreeCeiling_le_gamma S gamma B) w.1 value hcv
      have hvalue : value = w.2 :=
        Configuration.value_unique hgv (htyped w (by simp))
      have hceilW : bFreeCeiling S gamma B w.1 =
          some w.2 := by
        simpa [hvalue] using hcv
      have hrouteW : routeState.1 w.1 = some w.2 := by
        rw [hrouteEq]
        exact hceilW
      obtain ⟨placements, history⟩ :=
        System.PlacementRun.exists_of_finiteProduces S hroute
      obtain ⟨merged, hmerged, hrouteMerged, hmergedCeil⟩ :=
        finite_history_replay_below S
          (bFreeCeiling S gamma B) history
          kappa (hk.isSubconfiguration S) hkceil hrouteCeil
      refine ⟨merged, hk.trans hmerged, hmergedCeil, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with heq | hmem
      · subst z
        exact hrouteMerged w.1 w.2 hrouteW
      · exact (hmerged.isSubconfiguration S) z.1 z.2
          (hretained z hmem)

/-- True finite source-birth ancestry is necessary inside the very
same gamma induced graph; no assertion about external histories. -/
theorem BFree_reachable_of_reconstructed
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (gamma : S.State) (B : Finset Pos)
    (kappa : S.State)
    (hk : S.FiniteProduces S.seedState kappa)
    (hkceil : Configuration.IsSubconfiguration kappa.1
      (bFreeCeiling S gamma B))
    {p : Pos} (hp : p ∈ kappa.1.support) :
    BFreeSeedReachable S gamma B p := by
  obtain ⟨root, hroot, hpath⟩ :=
    (hk.seedBondReachable S htemp) hp
  have hkgamma :
      Configuration.IsSubconfiguration kappa.1 gamma.1 :=
    hkceil.trans (bFreeCeiling_le_gamma S gamma B)
  have hrel :
      Geometry.RestrictedEdge
        (Bonded S.glue.interactionLaw kappa.1)
        kappa.1.support ≤
      BFreeEdge S gamma B := by
    intro x y hxy
    have hm :=
      restrictedBonded_mono (law := S.glue.interactionLaw)
        hkgamma x y hxy
    exact ⟨hkceil.support_mono hxy.1,
      hkceil.support_mono hxy.2.1, hm.2.2⟩
  exact ⟨root, hroot, Relation.ReflTransGen.mono hrel root p hpath⟩

/-- Exact graph-cut iff for finitely many actual complete-type terminals. -/
theorem BFree_witness_reconstruction_iff
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (gamma : S.State) (B : Finset Pos)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (havoid : ∀ p ∈ B, S.seed p = none)
    (targets : List (PTile Label))
    (htyped : ∀ w ∈ targets, gamma.1 w.1 = some w.2) :
    (∃ kappa : S.State,
      S.FiniteProduces S.seedState kappa ∧
      Configuration.IsSubconfiguration kappa.1
        (bFreeCeiling S gamma B) ∧
      ∀ w ∈ targets, kappa.1 w.1 = some w.2)
    ↔
    (∀ w ∈ targets,
      BFreeSeedReachable S gamma B w.1) := by
  constructor
  · rintro ⟨kappa, hk, hkceil, hwitness⟩ w hw
    have ht := hwitness w hw
    have hs : w.1 ∈ kappa.1.support := by
      change kappa.1 w.1 ≠ none
      rw [ht]
      simp
    exact BFree_reachable_of_reconstructed
      S htemp gamma B kappa hk hkceil hs
  · intro hreaches
    exact finite_BFree_witness_core S htemp gamma B
      hgamma havoid targets htyped hreaches

end MW17

#print axioms MW17.finite_BFree_witness_core
#print axioms MW17.BFree_reachable_of_reconstructed
#print axioms MW17.BFree_witness_reconstruction_iff
