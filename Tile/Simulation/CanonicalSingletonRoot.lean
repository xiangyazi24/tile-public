/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.CanonicalSeedSerialization

@[expose] public section


/-!
# A singleton root computed from the supplied canonical seed syntax

The root is the first supplied seed entry, with an explicit fallback on an
empty list. Only the seed field changes. The existing singleton-root theorem
reconstructs the original finite temperature-one seed and recovers its system
by reseeding. Primitive recursiveness concerns the literal record update.
-/

set_option autoImplicit false

namespace Tile.Simulation.CanonicalSingletonRoot

open Tile.ATAM

attribute [local irreducible] CanonicalTargetCode.tileFinset
  CanonicalTargetCode.decodeSeed

/-- The first supplied seed entry, with an explicit total fallback. -/
def rootEntry (code : CanonicalTargetCode 2) : PositionCode × ℕ :=
  code.seed.headD (⟨[0, 0]⟩, 0)

/-- Change only the seed syntax, retaining its first supplied entry. -/
def rootCode (code : CanonicalTargetCode 2) : CanonicalTargetCode 2 :=
  { code with seed := [code.seed.headD (⟨[0, 0]⟩, 0)] }

theorem rootCode_glueStrengths (code : CanonicalTargetCode 2) :
    (rootCode code).glueStrengths = code.glueStrengths := rfl

theorem rootCode_tiles (code : CanonicalTargetCode 2) :
    (rootCode code).tiles = code.tiles := rfl

theorem rootCode_temperature (code : CanonicalTargetCode 2) :
    (rootCode code).temperature = code.temperature := rfl

theorem rootCode_seed (code : CanonicalTargetCode 2) :
    (rootCode code).seed = [rootEntry code] := rfl

theorem rootCode_singleton (code : CanonicalTargetCode 2) :
    (rootCode code).seed.length = 1 := rfl

private theorem rootEntry_mem (code : CanonicalTargetCode 2)
    (hcode : code.Valid) :
    rootEntry code ∈ code.seed := by
  cases hs : code.seed with
  | nil =>
      exact (CanonicalTargetCode.seed_ne_nil_of_valid hcode hs).elim
  | cons entry tail =>
      simp [rootEntry, hs]

/-- The first supplied entry is literally present in the decoded seed. -/
theorem seed_rootEntry (code : CanonicalTargetCode 2)
    (hcode : code.Valid) :
    code.decodeSeed ((rootEntry code).1.decode 2) =
      some (code.tileOfId (rootEntry code).2) := by
  cases hs : code.seed with
  | nil =>
      exact (CanonicalTargetCode.seed_ne_nil_of_valid hcode hs).elim
  | cons entry tail =>
      simp [rootEntry, CanonicalTargetCode.decodeSeed, hs]

/-- The decoded singleton contains the original full tile at its root. -/
theorem rootCode_decodeSeed (code : CanonicalTargetCode 2) :
    (rootCode code).decodeSeed =
      System.SingletonRoot.raw
        ((rootEntry code).1.decode 2)
        (code.tileOfId (rootEntry code).2) :=
  code.withSeed_singleton_decodeSeed_eq_raw (rootEntry code)

/-- Literal seed replacement preserves the decoded inventory. -/
theorem rootCode_tileFinset (code : CanonicalTargetCode 2) :
    (rootCode code).tileFinset = code.tileFinset :=
  code.withSeed_tileFinset [rootEntry code]

theorem rootCode_valid (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (h1 : code.temperature = 1) :
    (rootCode code).Valid := by
  have hroot : rootEntry code ∈ code.seed := rootEntry_mem code hcode
  refine
    { faces_length := ?_
      glue_lt := ?_
      coords_length := ?_
      tileId_lt := ?_
      tiles_nodup := ?_
      seed_positions_nodup := ?_
      temperature_pos := ?_
      seed_isAssembly := ?_
      seed_stable := ?_ }
  · simpa [rootCode] using hcode.faces_length
  · simpa [rootCode] using hcode.glue_lt
  · intro entry hentry
    have heq : entry = rootEntry code := by
      simpa [rootCode, rootEntry] using hentry
    subst entry
    exact hcode.coords_length _ hroot
  · intro entry hentry
    have heq : entry = rootEntry code := by
      simpa [rootCode, rootEntry] using hentry
    subst entry
    exact hcode.tileId_lt _ hroot
  · change (code.tiles.map code.decodeTile).Nodup
    exact hcode.tiles_nodup
  · simp [rootCode]
  · exact hcode.temperature_pos
  · rw [rootCode_decodeSeed]
    exact System.SingletonRoot.raw_isAssembly _ _
  · rw [rootCode_decodeSeed]
    rw [show (rootCode code).temperature = 1 from h1]
    exact stable_one_of_bindingConnected
      (System.SingletonRoot.raw_bindingConnected
        (rootCode code).gluePhysics.interactionLaw
        ((rootEntry code).1.decode 2)
        (code.tileOfId (rootEntry code).2))

private theorem system_eq_of_fields
    {Label : Type*} [DecidableEq Label]
    (first second : System 2 Label)
    (hglue : first.glue = second.glue)
    (htiles : first.tileSet = second.tileSet)
    (hseed : first.seed = second.seed)
    (htemperature : first.temperature = second.temperature) :
    first = second := by
  cases first
  cases second
  simp only [System.mk.injEq]
  exact ⟨hglue, htiles, hseed, htemperature⟩

/-- The syntax-built root is the semantic singleton root at the actual head. -/
theorem rootCode_system (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (h1 : code.temperature = 1) :
    (rootCode code).system (rootCode_valid code hcode h1) =
      System.SingletonRoot.system (code.system hcode)
        (show (code.system hcode).TemperatureOne from h1)
        (root := (rootEntry code).1.decode 2)
        (rootTile := code.tileOfId (rootEntry code).2)
        (seed_rootEntry code hcode) := by
  apply system_eq_of_fields
  · rfl
  · change (rootCode code).tileFinset = code.tileFinset
    exact rootCode_tileFinset code
  · exact rootCode_decodeSeed code
  · rfl

theorem rootCode_recovery (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (h1 : code.temperature = 1) :
    ∃ a :
        ((rootCode code).system
          (rootCode_valid code hcode h1)).State,
      a.1 = code.decodeSeed ∧
      ((rootCode code).system
        (rootCode_valid code hcode h1)).FiniteProduces
        ((rootCode code).system
          (rootCode_valid code hcode h1)).seedState a ∧
      ∃ hf : a.1.support.Finite,
        ((rootCode code).system
          (rootCode_valid code hcode h1)).reseed a hf =
          code.system hcode := by
  let P : System 2 code.Label → Prop := fun T =>
    ∃ a : T.State,
      a.1 = code.decodeSeed ∧
      T.FiniteProduces T.seedState a ∧
      ∃ hf : a.1.support.Finite, T.reseed a hf = code.system hcode
  change P ((rootCode code).system (rootCode_valid code hcode h1))
  rw [rootCode_system code hcode h1]
  exact ⟨
    System.SingletonRoot.originalSeedState
      (code.system hcode)
      (show (code.system hcode).TemperatureOne from h1)
      (root := (rootEntry code).1.decode 2)
      (rootTile := code.tileOfId (rootEntry code).2)
      (seed_rootEntry code hcode),
    rfl,
    System.SingletonRoot.system_finiteProduces_originalSeed
      (code.system hcode)
      (show (code.system hcode).TemperatureOne from h1)
      (root := (rootEntry code).1.decode 2)
      (rootTile := code.tileOfId (rootEntry code).2)
      (seed_rootEntry code hcode),
    code.decodeSeed_support_finite,
    System.SingletonRoot.reseed_originalSeed_eq
      (code.system hcode)
      (show (code.system hcode).TemperatureOne from h1)
      (root := (rootEntry code).1.decode 2)
      (rootTile := code.tileOfId (rootEntry code).2)
      (seed_rootEntry code hcode)
      code.decodeSeed_support_finite⟩

/-- The literal singleton-root code transformation is primitive recursive. -/
theorem rootCode_primrec : Primrec rootCode := by
  have hdata : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  have hseed : Primrec (fun code : CanonicalTargetCode 2 => code.seed) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hdata))
  have hhead : Primrec (fun code : CanonicalTargetCode 2 =>
      code.seed.headD ((⟨[0, 0]⟩ : PositionCode), 0)) := by
    refine (Primrec.option_getD.comp (Primrec.list_head?.comp hseed)
      (Primrec.const ((⟨[0, 0]⟩ : PositionCode), 0))).of_eq ?_
    intro code
    cases code.seed <;> rfl
  have hsingle : Primrec (fun code : CanonicalTargetCode 2 =>
      [code.seed.headD ((⟨[0, 0]⟩ : PositionCode), 0)]) :=
    Primrec.list_cons.comp hhead (Primrec.const [])
  exact (CanonicalTargetCode.withSeedPair_primrec (d := 2)).comp
    (Primrec.id.pair hsingle)

theorem rootCode_computable : Computable rootCode :=
  rootCode_primrec.to_comp

#print axioms rootCode_glueStrengths
#print axioms rootCode_tiles
#print axioms rootCode_temperature
#print axioms rootCode_seed
#print axioms rootCode_singleton
#print axioms rootEntry_mem
#print axioms seed_rootEntry
#print axioms rootCode_decodeSeed
#print axioms rootCode_tileFinset
#print axioms rootCode_valid
#print axioms system_eq_of_fields
#print axioms rootCode_system
#print axioms rootCode_recovery
#print axioms rootCode_primrec
#print axioms rootCode_computable

end Tile.Simulation.CanonicalSingletonRoot
