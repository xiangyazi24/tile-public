/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Native.SingletonCompiler
import Tile.Construction.Platform.ExecutableCoverage
import Tile.Simulation.BlockEnvelopePrimrec

/-!
# Theorem 1.3, computable form: the executable compiler for the R5Star platform

For a temperature-one target code the compiler emits

* the native scale (`Tile.Construction.Platform.ExecutableScale.scalePred`);
* the seed list `grow index root E accept |E|`: the native seed of the
  singleton-rooted code `rootCode code`, extended by the least valid
  temperature-one growth history inside the block envelope `E` of the target
  seed whose result represents the target seed (`SeedListSearch.grow`,
  `BlockEnvelope.envC`, `BlockEnvelope.accept`);
* the decoder table of the rooted code
  (`Tile.Construction.Native.ProgramSerialization.decoderRows`).

All three are primitive recursive in the code (`compile_primrec`).  Correctness
(`compile_correct`): the rooted installed simulator simulates the rooted target
with a canonical certificate; the grown seed is a minimal realization of the
original target seed, hence a canonical tail basis (`FiniteSeedGrow`), and
reseeding there simulates the original target (`rootCode_recovery`); the table
decodes as the rooted installed decoder (`adequate_of_rooted`).

`thm_1_3_computable`: an executable compiler exists, and the platform is
pointwise intrinsically universal for finite-seed temperature-one aTAM systems.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.ExecutableCompiler

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Simulation.CanonicalSingletonRoot
open Tile.Simulation.SeedListReplay Tile.Simulation.SeedListSearch
open Tile.Simulation.BlockEnvelope Tile.Simulation.FiniteSeedGrow
open Tile.Construction.Native.ProgramSerialization (decoderRows decoderRows_primrec
  adequate_of_rooted row_rootCode_lt)
open Tile.Construction.Native.SeedRaw (nativeSeedRaw)
open Tile.Construction.Native.SeedPrimrec (nativeSeedRaw_primrec)
open Tile.Construction.Native.SingletonCompiler (compileSingleton)

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-! ## 1. The compiler -/

/-- The block side of the native scale. -/
def sideOf (code : CanonicalTargetCode 2) : ℕ := Tile.Construction.Model.Scale.scaleR5
    code.tiles.length

/-- The rank decoder of the rooted code. -/
def rowR (code : CanonicalTargetCode 2) (rank : ℕ) : Option ℕ :=
  Tile.Construction.Native.ExecutableDecoder.row (rootCode code) rank

/-- The envelope of the target seed. -/
def envR (code : CanonicalTargetCode 2) : List (List ℤ) := envC (sideOf code) code.seed

/-- The realization test for the target seed. -/
def acceptR (code : CanonicalTargetCode 2) (L : List SeedPlacementCode) : Bool :=
  accept Tile.Construction.Platform.Platform.tileIndex (sideOf code) (rowR code) code L

/-- The emitted seed list. -/
def compileSeed (code : CanonicalTargetCode 2) : List SeedPlacementCode :=
  grow Tile.Construction.Platform.Platform.tileIndex (nativeSeedRaw (rootCode code)) (envR code)
      (acceptR code)
    (envR code).length

/-- **The compiler.** -/
def compile (code : CanonicalTargetCode 2) : ProgramData :=
  ⟨Tile.Construction.Platform.ExecutableScale.scalePred code, compileSeed code,
      decoderRows (rootCode code)⟩

/-! ## 2. Primitive recursion -/

theorem sideOf_primrec : Primrec sideOf :=
  Tile.Construction.Platform.ExecutableScale.scaleR5_primrec.comp
      Tile.Construction.Platform.ExecutableScale.tilesLength_primrec

theorem rowR_primrec : Primrec (fun x : CanonicalTargetCode 2 × ℕ => rowR x.1 x.2) :=
  Tile.Construction.Native.ExecutableDecoder.row_primrec.comp (rootCode_primrec.comp Primrec.fst)
      Primrec.snd

theorem envR_primrec : Primrec envR :=
  envC_primrec.comp (Primrec.pair sideOf_primrec codeSeed_primrec)

theorem acceptR_primrec : Primrec₂ acceptR :=
  accept_primrec Tile.Construction.Platform.Platform.tileIndex sideOf_primrec rowR_primrec

theorem compileSeed_primrec : Primrec compileSeed :=
  grow_primrec Tile.Construction.Platform.Platform.tileIndex
      (nativeSeedRaw_primrec.comp rootCode_primrec)
    envR_primrec acceptR_primrec (Primrec.list_length.comp envR_primrec)

theorem compile_primrec : Primrec compile := by
  have h : Primrec (fun p : ℕ × List SeedPlacementCode × List (Option ℕ) =>
      (⟨p.1, p.2.1, p.2.2⟩ : ProgramData)) :=
    Primrec.of_equiv_symm (e := ProgramData.equivData)
  exact (h.comp (Primrec.pair Tile.Construction.Platform.ExecutableScale.scalePred_primrec
    (Primrec.pair compileSeed_primrec (decoderRows_primrec.comp rootCode_primrec)))).of_eq
      fun _ => rfl

theorem compile_computable : Computable compile := compile_primrec.to_comp

/-! ## 3. Correctness -/

/-- The rank decoder reads nothing from the empty block. -/
theorem row_zero (code : CanonicalTargetCode 2) : Tile.Construction.Native.ExecutableDecoder.row
    code 0 = none := by
  unfold Tile.Construction.Native.ExecutableDecoder.row
      Tile.Construction.Native.ExecutableDecoder.decodeRank
    Tile.Construction.Native.ExecutableDecoder.centreAt
        Tile.Construction.Native.ExecutableDecoder.sideAt
  simp [PlatformTileIndex.symbolAt]

theorem slice_embed (q : Position 2) : Tile.Construction.Encoding.GridLayout.slice.embed q =
    ![q 0, q 1, 0] := rfl

/-- **Adequacy of the emitted program for every valid temperature-one target.** -/
theorem compile_correct (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) :
    ProgramAdequate Tile.Construction.Platform.Platform.platform
        Tile.Construction.Platform.Platform.tileIndex 1 Nat.one_pos
      Tile.Construction.Encoding.GridLayout.slice code hcode (compile code) := by
  have hv' : (rootCode code).Valid := rootCode_valid code hcode h1
  have hs' : (rootCode code).seed.length = 1 := rootCode_singleton code
  have h1' : (rootCode code).temperature = 1 := h1
  -- The rooted installed simulator and its native seed list.
  have hseedEq : (Tile.Construction.Platform.Construction.codeData (rootCode code) hv' hs' 0
      []).program.seed =
      (compileSingleton (rootCode code)).seed :=
    Tile.Construction.Native.SeedRaw.program_seed_eq_raw (rootCode code) hv' hs' 0 []
  have hvalid0 : (compileSingleton (rootCode code)).SeedValid
      Tile.Construction.Platform.Platform.tileIndex 1 :=
    ProgramData.SeedValid.transport Tile.Construction.Platform.Platform.tileIndex
      (Tile.Construction.Platform.Construction.seed_valid (rootCode code) hv' hs' 0 []) hseedEq
      (ProgramData.decodeSeed_eq_of_seed_eq Tile.Construction.Platform.Platform.tileIndex hseedEq)
  have hsys : (compileSingleton (rootCode code)).system
      Tile.Construction.Platform.Platform.tileIndex 1 Nat.one_pos
      hvalid0 = Tile.Construction.Tower.History.simulator (rootCode code) hv' hs' :=
    Tile.Construction.Native.ProgramSerialization.system_eq_of_seed_eq 1 Nat.one_pos hvalid0
      (Tile.Construction.Platform.Construction.seed_valid (rootCode code) hv' hs' 0 []) hseedEq.symm
  have hglue : (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').glue =
      Tile.Construction.Platform.Platform.platform.glue := by rw [← hsys]; rfl
  have htiles : (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').tileSet =
      Tile.Construction.Platform.Platform.platform.tileSet := by rw [← hsys]; rfl
  have htemp : (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').temperature =
      1 := by
    rw [← hsys]; rfl
  have hroot : (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').seed =
      cfg Tile.Construction.Platform.Platform.tileIndex (nativeSeedRaw (rootCode code)) := by
          rw [← hsys]; rfl
  have hrootNodup : ((nativeSeedRaw (rootCode code)).map fun e => e.position 3).Nodup :=
    hvalid0.positions_nodup
  have hrootValid : ∀ e ∈ nativeSeedRaw (rootCode code),
      e.coords.length = 3 ∧ e.tileId < Tile.Construction.Platform.Platform.tileIndex.tileCount :=
    fun e he => ⟨hvalid0.coords_length e he, hvalid0.tileId_lt e he⟩
  -- The canonical certificate of the rooted simulation.
  have hsim := (Tile.Construction.Platform.CanonicalCertificate.certificate (rootCode code) hv' h1'
      hs').simulates
  -- The original seed as a state reachable from the root.
  obtain ⟨a, ha1, hafp, hf, hres⟩ := rootCode_recovery code hcode h1
  have halpha := ATAM.System.FiniteProduces.toProduces _ hafp
  -- The envelope contains every realization.
  have hE : ∀ G : (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').State,
      (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').Producible G →
      (Tile.Construction.Tower.History.representation (rootCode code) hv' hs').represented
        Tile.Construction.Encoding.GridLayout.slice G.1 = a.1 →
      ∀ p ∈ G.1.support, posCode p ∈ envR code := by
    intro G hG hrep p hp
    exact support_mem_env Tile.Construction.Encoding.GridLayout.slice slice_embed
      (Tile.Construction.Model.Repr.blockScale code.tiles.length) code
      (Tile.Construction.Tower.History.representation (rootCode code) hv' hs') G.1
      (hsim.equivalentProductions.clean G hG) (hrep.trans ha1) p hp
  -- The test recognizes realizations.
  have haccept : ∀ (L : List SeedPlacementCode)
      (G : (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').State),
      G.1 = cfg Tile.Construction.Platform.Platform.tileIndex L →
      (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').FiniteProduces
        (Tile.Construction.Tower.History.simulator (rootCode code) hv' hs').seedState G →
      (acceptR code L = true ↔
        (Tile.Construction.Tower.History.representation (rootCode code) hv' hs').represented
          Tile.Construction.Encoding.GridLayout.slice G.1 = a.1) := by
    intro L G hG hfp
    have hprod := ATAM.System.FiniteProduces.toProduces _ hfp
    have huses : UsesOnly Tile.Construction.Platform.Platform.platform.tileSet
        (cfg Tile.Construction.Platform.Platform.tileIndex L) := by
      rw [← hG, ← htiles]
      exact G.2.1
    have hclean : (Tile.Construction.Tower.History.representation (rootCode code) hv'
        hs').MapsCleanly
        Tile.Construction.Encoding.GridLayout.slice
            (cfg Tile.Construction.Platform.Platform.tileIndex L) := by
      rw [← hG]
      exact hsim.equivalentProductions.clean G hprod
    rw [hG, ha1]
    exact accept_iff Tile.Construction.Encoding.GridLayout.slice slice_embed
        Tile.Construction.Platform.Platform.tileIndex
      (Tile.Construction.Model.Repr.blockScale code.tiles.length) code hcode (rowR code)
      (Tile.Construction.Tower.History.representation (rootCode code) hv' hs')
      (fun B hB => (Tile.Construction.Native.ExecutableDecoder.decodeRank_native (rootCode code) B
                      hB hv' hs').symm)
      (row_zero (rootCode code)) (fun r i h => row_rootCode_lt code hcode h1 r i h) L huses hclean
  -- The grown program simulates the original target.
  obtain ⟨hv, hsimP⟩ := grow_simulates Tile.Construction.Platform.Platform.tileIndex hglue htiles
      htemp
    (nativeSeedRaw (rootCode code)) hroot hrootNodup hrootValid hsim
    (Tile.Construction.Platform.CanonicalCertificate.certificate (rootCode code) hv' h1' hs').fibers
    (Tile.Construction.Platform.CanonicalCertificate.reseedInvariant (rootCode code) hv' h1' hs')
    a halpha hf (envR code) hE (acceptR code) haccept (compile code) rfl
  rw [hres] at hsimP
  exact adequate_of_rooted code hcode h1 (compile code) rfl rfl hv hsimP

/-! ## 4. Theorem 1.3, computable form -/

/-- **The executable compiler for all temperature-one targets.** -/
def compiler :
    ExecutableCompiler Tile.Construction.Platform.Platform.platform
        Tile.Construction.Platform.Platform.tileIndex 1 Nat.one_pos
      Tile.Construction.Encoding.GridLayout.slice (fun code => code.temperature = 1) where
  compile := compile
  compile_computable := compile_computable
  correct := fun code h1 hcode => compile_correct code hcode h1

/-- **Theorem 1.3 (computable form).** The fixed R5Star platform has an
executable compiler for every temperature-one target code, and it is pointwise
intrinsically universal for finite-seed temperature-one aTAM systems. -/
theorem thm_1_3_computable :
    Nonempty (ExecutableCompiler Tile.Construction.Platform.Platform.platform
        Tile.Construction.Platform.Platform.tileIndex 1 Nat.one_pos
      Tile.Construction.Encoding.GridLayout.slice (fun code => code.temperature = 1)) ∧
    PointwiseUniversalAt Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice
      (FiniteSeedTemperatureOneATAM.{u} (d := 2)) :=
  ⟨⟨compiler⟩,
    Tile.Construction.Platform.ExecutableCoverage.pointwiseUniversalAt_of_compiler compiler⟩

#print axioms compile_primrec
#print axioms compile_correct
#print axioms compiler
#print axioms thm_1_3_computable

end

end Tile.Construction.Native.ExecutableCompiler
