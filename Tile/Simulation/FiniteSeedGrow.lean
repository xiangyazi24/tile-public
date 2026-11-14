/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.SeedListSearch
import Tile.Simulation.CanonicalMinimalSeed
import Tile.Simulation.Reseed

/-!
# Finite target seeds by a least growth search

Let `Sim` be an initialized simulator whose seed is the decoded placement list
`root`, simulating a target `T` with a canonical certificate (fibers and their
reseeding invariant).  Let `alpha` be a producible target state, `E` a finite
envelope of cells containing every simulator realization of `alpha`, and
`accept` a Boolean test that recognizes, on finitely produced states, exactly the
realizations of `alpha`.

`grow index root E accept |E|` (from `SeedListSearch`) is then a placement list
whose decoded state `G` is a cardinality-minimal realization of `alpha` inside
`E`.  `CanonicalMinimalSeed.tailBasis` makes `G` a canonical tail basis, so
reseeding preserves simulation.  `grow_simulates` packages the result for any
program whose serialized seed is the grown list: the program is seed-valid and
its initialized system simulates `T` reseeded at `alpha`.

The existence of a realization comes from the simulation itself (producible
images and the envelope hypothesis) and the finite-window lemma; no clean-mapping
or search bound is assumed beyond `E`.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation
namespace FiniteSeedGrow

open ATAM Geometry SeedListReplay SeedListSearch

universe u v

noncomputable section

/-! ## 1. Envelopes and supports -/

/-- The cells of an envelope, as positions. -/
def envFinset (d : ℕ) (E : List (List ℤ)) : Finset (Position d) :=
  (E.map fun l => (⟨l, 0⟩ : SeedPlacementCode).position d).toFinset

theorem mem_envFinset_of_posCode {d : ℕ} {E : List (List ℤ)} {p : Position d}
    (hp : posCode p ∈ E) : p ∈ envFinset d E := by
  unfold envFinset
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨posCode p, hp, position_posCode p 0⟩

theorem posCode_position {d : ℕ} {l : List ℤ} (hl : l.length = d) :
    posCode ((⟨l, 0⟩ : SeedPlacementCode).position d) = l := by
  unfold posCode SeedPlacementCode.position
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  rw [List.getElem_ofFn]
  show l.getD i 0 = l[i]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rfl

theorem posCode_mem_of_mem_envFinset {d : ℕ} {E : List (List ℤ)}
    (hElen : ∀ l ∈ E, l.length = d) {p : Position d} (hp : p ∈ envFinset d E) :
    posCode p ∈ E := by
  unfold envFinset at hp
  rw [List.mem_toFinset, List.mem_map] at hp
  obtain ⟨l, hl, rfl⟩ := hp
  rw [posCode_position (hElen l hl)]
  exact hl

variable {d t : ℕ} {Label : Type v} [DecidableEq Label] {TL : Type u} [DecidableEq TL]
  {platform : TilePlatform d Label}

theorem mem_support_cfg (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (p : Position d) :
    p ∈ (cfg index L).support ↔ ∃ e ∈ L, e.position d = p := by
  rw [Configuration.mem_support, cfg_apply]
  constructor
  · intro h
    cases hf : L.find? (fun e : SeedPlacementCode => decide (e.position d = p)) with
    | none => rw [hf] at h; exact absurd rfl h
    | some e =>
        have hp : decide (e.position d = p) = true :=
          List.find?_some (p := fun e : SeedPlacementCode => decide (e.position d = p)) hf
        exact ⟨e, List.mem_of_find?_eq_some hf, of_decide_eq_true hp⟩
  · rintro ⟨e, he, hep⟩
    cases hf : L.find? (fun e : SeedPlacementCode => decide (e.position d = p)) with
    | none =>
        have := (List.find?_eq_none.mp hf) e he
        exact absurd (decide_eq_true hep) this
    | some e' => simp

theorem support_cfg_eq (index : PlatformTileIndex platform) (L : List SeedPlacementCode) :
    (cfg index L).support = ↑((L.map fun e => e.position d).toFinset) := by
  ext p
  rw [mem_support_cfg, Finset.mem_coe, List.mem_toFinset, List.mem_map]

/-- A list of distinct positions with codes in an envelope is no longer than it. -/
theorem length_le_of_codes {E : List (List ℤ)} (h : List SeedPlacementCode)
    (hnd : (h.map fun e => e.position d).Nodup) (hE : ∀ c ∈ h, c.coords ∈ E) :
    h.length ≤ E.length := by
  have hcoords : (h.map SeedPlacementCode.coords).Nodup := by
    have : (h.map fun e => e.position d) =
        (h.map SeedPlacementCode.coords).map
          (fun l => (⟨l, 0⟩ : SeedPlacementCode).position d) := by
      rw [List.map_map]
      rfl
    rw [this] at hnd
    exact hnd.of_map _
  have hsub : (h.map SeedPlacementCode.coords).toFinset ⊆ E.toFinset := by
    intro l hl
    rw [List.mem_toFinset, List.mem_map] at hl
    obtain ⟨c, hc, rfl⟩ := hl
    exact List.mem_toFinset.mpr (hE c hc)
  calc h.length = (h.map SeedPlacementCode.coords).length := (List.length_map _).symm
    _ = (h.map SeedPlacementCode.coords).toFinset.card :=
        (List.toFinset_card_of_nodup hcoords).symm
    _ ≤ E.toFinset.card := Finset.card_le_card hsub
    _ ≤ E.length := List.toFinset_card_le _

/-! ## 2. The grown realization is a canonical tail basis -/

variable {scale : ℕ+}
  {R : Blocks.Representation d t scale (TileType d (GluePort Label)) (TileType t (GluePort TL))}
  {slice : Blocks.SliceEmbedding t d}
  {Sim : System d Label} {T : System t TL}

section Main

variable (index : PlatformTileIndex platform)
  (hglue : Sim.glue = platform.glue) (htiles : Sim.tileSet = platform.tileSet)
  (htemp : Sim.temperature = 1)
  (root : List SeedPlacementCode) (hroot : Sim.seed = cfg index root)
  (hrootNodup : (root.map fun e => e.position d).Nodup)
  (hsim : Simulates R slice Sim T)
  (fibers : CanonicalFiberFamily R slice Sim T)
  (invariant : CanonicalReseedInvariant R slice Sim T fibers)
  (alpha : T.State) (halpha : T.Producible alpha)
  (E : List (List ℤ)) (hElen : ∀ l ∈ E, l.length = d)
  (hE : ∀ G : Sim.State, Sim.Producible G → R.represented slice G.1 = alpha.1 →
    ∀ p ∈ G.1.support, posCode p ∈ E)
  (accept : List SeedPlacementCode → Bool)
  (haccept : ∀ (L : List SeedPlacementCode) (G : Sim.State), G.1 = cfg index L →
    Sim.FiniteProduces Sim.seedState G →
      (accept L = true ↔ R.represented slice G.1 = alpha.1))

include hglue htiles htemp hroot hrootNodup hE haccept in
/-- Every finitely produced realization of `alpha` is the replay of a valid accepted
history inside the envelope, of length at most `|E|`. -/
theorem history_of_realization (H : Sim.State)
    (hH : Sim.FiniteProduces Sim.seedState H) (hrep : R.represented slice H.1 = alpha.1) :
    ∃ h : List SeedPlacementCode, valid index root h = true ∧ accept (root ++ h) = true ∧
      cfg index (root ++ h) = H.1 ∧
      (∀ c ∈ h, c.coords ∈ E ∧ c.tileId < index.tileCount) ∧ h.length ≤ E.length ∧
      ((root ++ h).map fun e => e.position d).Nodup := by
  obtain ⟨pls, run⟩ := System.PlacementRun.exists_of_finiteProduces Sim hH
  obtain ⟨h, -, hv, hcfg, hcodes⟩ :=
    valid_of_run Sim hglue htiles htemp index run root hroot
  have hHprod : Sim.Producible H := System.FiniteProduces.toProduces Sim hH
  have hmemE : ∀ c ∈ h, c.coords ∈ E ∧ c.tileId < index.tileCount := by
    intro c hc
    obtain ⟨⟨pl, hpl, hcp⟩, hlt⟩ := hcodes c hc
    refine ⟨?_, hlt⟩
    rw [hcp]
    apply hE H hHprod hrep
    rw [System.PlacementRun.support_eq Sim run]
    exact Or.inr ⟨pl, hpl, rfl⟩
  have hnd := (valid_invariant index h root hv).1 hrootNodup
  have hnd2 : (h.map fun e => e.position d).Nodup := by
    have hnd' := hnd
    rw [List.map_append] at hnd'
    exact (List.nodup_append.mp hnd').2.1
  have hlen : h.length ≤ E.length := length_le_of_codes h hnd2 (fun c hc => (hmemE c hc).1)
  refine ⟨h, hv, (haccept (root ++ h) H hcfg.symm hH).2 hrep, hcfg, hmemE, hlen, hnd⟩

include hglue htiles htemp hroot hrootNodup hsim fibers invariant halpha hE haccept in
/-- **The grown list decodes to a minimal realization carrying a canonical tail basis.** -/
theorem grow_correct :
    ∃ G : Sim.State, G.1 = cfg index (grow index root E accept E.length) ∧
      Sim.FiniteProduces Sim.seedState G ∧ R.represented slice G.1 = alpha.1 ∧
      Nonempty (CanonicalTailBasis R slice Sim T alpha G) ∧
      ((grow index root E accept E.length).map fun e => e.position d).Nodup ∧
      ∃ h : List SeedPlacementCode, grow index root E accept E.length = root ++ h ∧
        ∀ c ∈ h, c.coords.length = d ∧ c.tileId < index.tileCount := by
  -- A realization exists, and it is finitely produced inside the envelope.
  have hmemP : alpha.1 ∈ T.producibleAssemblies := ⟨alpha, halpha, rfl⟩
  rw [← hsim.equivalentProductions.producible_images] at hmemP
  obtain ⟨G₀, hG₀prod, hG₀rep⟩ := hmemP
  obtain ⟨fin, hfin, hfinSub, hagree⟩ := Sim.finite_window (envFinset d E) hG₀prod
  have hfinEq : fin = G₀ := by
    apply Subtype.ext
    apply hfinSub.antisymm
    intro p tile htile
    have hp : p ∈ G₀.1.support := by
      simp only [Configuration.mem_support, htile, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hagree p (mem_envFinset_of_posCode (hE G₀ hG₀prod hG₀rep p hp))]
    exact htile
  rw [hfinEq] at hfin
  obtain ⟨h₀, hv₀, ha₀, -, hE₀, hlen₀, -⟩ :=
    history_of_realization index hglue htiles htemp root hroot hrootNodup alpha E hE accept
      haccept G₀ hfin hG₀rep
  -- The least history.
  obtain ⟨h, hgrow, hv, ha, hmemE, hmin⟩ :=
    grow_spec index root E accept E.length h₀ hv₀ ha₀ hE₀ hlen₀
  have hst : Sim.seedState.1 = cfg index root := hroot
  obtain ⟨G, hrun, hGcfg⟩ := run_of_valid Sim hglue htiles htemp index h root Sim.seedState hst hv
  have hG : Sim.FiniteProduces Sim.seedState G := System.PlacementRun.toFiniteProduces Sim hrun
  have hGrep : R.represented slice G.1 = alpha.1 := (haccept (root ++ h) G hGcfg hG).1 ha
  have hnd := (valid_invariant index h root hv).1 hrootNodup
  have hGprod : Sim.Producible G := System.FiniteProduces.toProduces Sim hG
  -- The canonical tail basis at the minimal realization.
  let F : Finset (Position d) := ((root ++ h).map fun e => e.position d).toFinset
  have hsupport : G.1.support = ↑F := by
    rw [hGcfg, support_cfg_eq]
  have hFE : F ⊆ envFinset d E := by
    intro p hp
    have hpG : p ∈ G.1.support := by rw [hsupport]; exact hp
    exact mem_envFinset_of_posCode (hE G hGprod hGrep p hpG)
  have hcardF : F.card = root.length + h.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_append]
  have hmin' : ∀ (H : Sim.State) (K : Finset (Position d)),
      Sim.FiniteProduces Sim.seedState H → R.represented slice H.1 = alpha.1 →
      H.1.support = (K : Set (Position d)) → K ⊆ envFinset d E → F.card ≤ K.card := by
    intro H K hH hHrep hK hKE
    obtain ⟨h', hv', ha', hcfg', hmem', hlen', hnd'⟩ :=
      history_of_realization index hglue htiles htemp root hroot hrootNodup alpha E
        (fun G' hG' hrep' p hp => by
          exact hE G' hG' hrep' p hp) accept haccept H hH hHrep
    have hle := hmin h' hv' ha' hmem' hlen'
    have hKeq : K = ((root ++ h').map fun e => e.position d).toFinset := by
      apply Finset.coe_injective
      rw [← hK, ← hcfg', support_cfg_eq]
    rw [hcardF, hKeq, List.toFinset_card_of_nodup hnd', List.length_map, List.length_append]
    omega
  refine ⟨G, by rw [hgrow]; exact hGcfg, hG, hGrep,
    ⟨CanonicalMinimalSeed.tailBasis fibers invariant halpha hG hGrep (envFinset d E) F hsupport
      hFE hmin'⟩, by rw [hgrow]; exact hnd, h, hgrow, ?_⟩
  intro c hc
  obtain ⟨hlenc, hltc⟩ := (valid_invariant index h root hv).2 c hc
  exact ⟨hlenc, hltc⟩

end Main

/-! ## 3. Programs with the grown seed -/

/-- A program's initialized system is the simulator reseeded at a state with the
program's decoded seed. -/
theorem program_system_eq (index : PlatformTileIndex platform)
    (hglue : Sim.glue = platform.glue) (htiles : Sim.tileSet = platform.tileSet)
    (htemp : Sim.temperature = 1) (program : ProgramData)
    (hv : program.SeedValid index 1) (G : Sim.State)
    (hG : G.1 = program.decodeSeed index) (hf : G.1.support.Finite) :
    program.system index 1 Nat.one_pos hv = Sim.reseed G hf := by
  simp only [ProgramData.system, System.reseed, System.mk.injEq]
  exact ⟨hglue.symm, htiles.symm, hG.symm, htemp.symm⟩

/-- **Correctness of the grown program.** -/
theorem grow_simulates (index : PlatformTileIndex platform)
    (hglue : Sim.glue = platform.glue) (htiles : Sim.tileSet = platform.tileSet)
    (htemp : Sim.temperature = 1)
    (root : List SeedPlacementCode) (hroot : Sim.seed = cfg index root)
    (hrootNodup : (root.map fun e => e.position d).Nodup)
    (hrootValid : ∀ e ∈ root, e.coords.length = d ∧ e.tileId < index.tileCount)
    (hsim : Simulates R slice Sim T)
    (fibers : CanonicalFiberFamily R slice Sim T)
    (invariant : CanonicalReseedInvariant R slice Sim T fibers)
    (alpha : T.State) (halpha : T.Producible alpha) (halphaFinite : alpha.1.support.Finite)
    (E : List (List ℤ))
    (hE : ∀ G : Sim.State, Sim.Producible G → R.represented slice G.1 = alpha.1 →
      ∀ p ∈ G.1.support, posCode p ∈ E)
    (accept : List SeedPlacementCode → Bool)
    (haccept : ∀ (L : List SeedPlacementCode) (G : Sim.State), G.1 = cfg index L →
      Sim.FiniteProduces Sim.seedState G →
        (accept L = true ↔ R.represented slice G.1 = alpha.1))
    (program : ProgramData) (hseed : program.seed = grow index root E accept E.length) :
    ∃ hv : program.SeedValid index 1,
      Simulates R slice (program.system index 1 Nat.one_pos hv) (T.reseed alpha halphaFinite) := by
  obtain ⟨G, hGcfg, -, -, ⟨basis⟩, hnd, h, hgrow, hh⟩ :=
    grow_correct index hglue htiles htemp root hroot hrootNodup hsim fibers invariant alpha
      halpha E hE accept haccept
  have hdec : program.decodeSeed index = G.1 := by
    rw [decodeSeed_eq_cfg, hseed, hGcfg]
  have hmem : ∀ e ∈ program.seed, e.coords.length = d ∧ e.tileId < index.tileCount := by
    intro e he
    rw [hseed, hgrow, List.mem_append] at he
    rcases he with he | he
    · exact hrootValid e he
    · exact hh e he
  have hv : program.SeedValid index 1 :=
    { coords_length := fun e he => (hmem e he).1
      tileId_lt := fun e he => (hmem e he).2
      positions_nodup := by rw [hseed]; exact hnd
      isAssembly := by rw [hdec]; exact G.2.2.1
      stable := by
        rw [hdec]
        have hs := G.2.2.2
        rw [htemp, hglue] at hs
        exact hs }
  refine ⟨hv, ?_⟩
  have hsimR := CanonicalTailBasis.Simulates.reseed_of_canonicalTail hsim basis halphaFinite
  rw [program_system_eq index hglue htiles htemp program hv G hdec.symm
    (basis.source_finite hsim halphaFinite)]
  exact hsimR

#print axioms history_of_realization
#print axioms grow_correct
#print axioms program_system_eq
#print axioms grow_simulates

end

end FiniteSeedGrow
end Simulation
end Tile
