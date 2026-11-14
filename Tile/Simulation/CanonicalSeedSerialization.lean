/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.CanonicalTarget
public import Tile.ATAM.SingletonRoot
public import Mathlib.Computability.Partrec
public import Mathlib.Data.List.Sort
import all Init.Prelude
import all Init.Data.List.Basic
import all Mathlib.Data.List.Sort
import all Init.Core

@[expose] public section


/-!
# Canonical finite target-seed serialization

This file fixes an executable ordering of the literal seed entries in a
`CanonicalTargetCode`.  Sorting uses the injective canonical `Primcodable`
encoding, so it is deterministic first-order data rather than a proof-selected
enumeration.  A valid code has a computable canonical root entry belonging to
its original seed.  Replacing the seed by that singleton yields a valid
temperature-one target code whose decoded seed is exactly the standard
`ATAM.System.SingletonRoot.raw` assembly.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation
namespace CanonicalTargetCode

open ATAM

variable {d : ℕ}

abbrev SeedEntry := PositionCode × ℕ

/-- Fixed total order inherited from the canonical `Primcodable` encoding. -/
def seedEntryLE (a b : SeedEntry) : Prop :=
  Encodable.encode a ≤ Encodable.encode b

instance : DecidableRel seedEntryLE := fun a b => by
  unfold seedEntryLE
  infer_instance

instance : Std.Total seedEntryLE where
  total a b := Nat.le_total (Encodable.encode a) (Encodable.encode b)

instance : IsTrans SeedEntry seedEntryLE where
  trans _ _ _ := Nat.le_trans

theorem seedEntryLE_antisymm {a b : SeedEntry}
    (hab : seedEntryLE a b) (hba : seedEntryLE b a) : a = b :=
  Encodable.encode_injective (Nat.le_antisymm hab hba)

/-- Primitive recursive insertion into the fixed encoding order. -/
def seedEntryInsert (a : SeedEntry) : List SeedEntry → List SeedEntry
  | [] => [a]
  | b :: tail =>
      if seedEntryLE a b then a :: b :: tail
      else b :: seedEntryInsert a tail

theorem seedEntryInsert_eq_orderedInsert (a : SeedEntry)
    (entries : List SeedEntry) :
    seedEntryInsert a entries = entries.orderedInsert seedEntryLE a := by
  induction entries with
  | nil => rfl
  | cons b tail ih =>
      simp only [seedEntryInsert, List.orderedInsert_cons]
      split <;> simp_all

theorem seedEntryInsert_primrec : Primrec₂ seedEntryInsert := by
  let StepData := SeedEntry × List SeedEntry × List SeedEntry
  have hbase : Primrec (fun input : SeedEntry × List SeedEntry => [input.1]) :=
    Primrec.list_cons.comp Primrec.fst (Primrec.const [])
  have hstep : Primrec₂ (fun (input : SeedEntry × List SeedEntry)
      (data : StepData) =>
      if seedEntryLE input.1 data.1 then
        input.1 :: data.1 :: data.2.1
      else data.1 :: data.2.2) := by
    have ha : Primrec (fun input : (SeedEntry × List SeedEntry) × StepData =>
        input.1.1) := Primrec.fst.comp Primrec.fst
    have hb : Primrec (fun input : (SeedEntry × List SeedEntry) × StepData =>
        input.2.1) := Primrec.fst.comp Primrec.snd
    have htail : Primrec (fun input : (SeedEntry × List SeedEntry) × StepData =>
        input.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hih : Primrec (fun input : (SeedEntry × List SeedEntry) × StepData =>
        input.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hcond : PrimrecPred (fun input :
        (SeedEntry × List SeedEntry) × StepData =>
        seedEntryLE input.1.1 input.2.1) :=
      Primrec.nat_le.comp (Primrec.encode.comp ha) (Primrec.encode.comp hb)
    exact (Primrec.ite hcond
      (Primrec.list_cons.comp ha (Primrec.list_cons.comp hb htail))
      (Primrec.list_cons.comp hb hih)).to₂
  have hrec : Primrec (fun input : SeedEntry × List SeedEntry =>
      List.recOn (motive := fun _ => List SeedEntry) input.2 [input.1]
        fun b tail ih =>
        if seedEntryLE input.1 b then input.1 :: b :: tail
        else b :: ih) :=
    Primrec.list_rec Primrec.snd hbase hstep
  exact hrec.to₂.of_eq fun a entries => by
    induction entries with
    | nil => rfl
    | cons b tail ih => simp [seedEntryInsert, ih]

/-- Canonical insertion serialization of a literal seed list. -/
def canonicalSeedEntries : List SeedEntry → List SeedEntry
  | [] => []
  | entry :: tail => seedEntryInsert entry (canonicalSeedEntries tail)

theorem canonicalSeedEntries_eq_insertionSort (entries : List SeedEntry) :
    canonicalSeedEntries entries = entries.insertionSort seedEntryLE := by
  induction entries with
  | nil => rfl
  | cons entry tail ih =>
      simp [canonicalSeedEntries, seedEntryInsert_eq_orderedInsert, ih]

theorem canonicalSeedEntries_primrec : Primrec canonicalSeedEntries := by
  let StepData := SeedEntry × List SeedEntry × List SeedEntry
  have hstep : Primrec₂ (fun (_entries : List SeedEntry) (data : StepData) =>
      seedEntryInsert data.1 data.2.2) := by
    exact (seedEntryInsert_primrec.comp
      (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
  have hrec : Primrec (fun entries : List SeedEntry =>
      List.recOn (motive := fun _ => List SeedEntry) entries []
        fun entry _tail ih => seedEntryInsert entry ih) :=
    Primrec.list_rec Primrec.id (Primrec.const []) hstep
  exact hrec.of_eq fun entries => by
    induction entries with
    | nil => rfl
    | cons entry tail ih => simp [canonicalSeedEntries, ih]

/-- Canonical serialization of a code's literal seed entries. -/
def canonicalSeed (code : CanonicalTargetCode d) : List SeedEntry :=
  canonicalSeedEntries code.seed

theorem canonicalSeed_primrec : Primrec (canonicalSeed (d := d)) := by
  have hto : Primrec (CanonicalTargetCode.equivData d) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  have hseed : Primrec (fun code : CanonicalTargetCode d =>
      (CanonicalTargetCode.equivData d code).2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hto))
  exact canonicalSeedEntries_primrec.comp hseed

theorem canonicalSeed_computable : Computable (canonicalSeed (d := d)) :=
  canonicalSeed_primrec.to_comp

theorem canonicalSeed_perm (code : CanonicalTargetCode d) :
    code.canonicalSeed.Perm code.seed := by
  rw [canonicalSeed, canonicalSeedEntries_eq_insertionSort]
  exact List.perm_insertionSort seedEntryLE code.seed

@[simp] theorem mem_canonicalSeed {code : CanonicalTargetCode d}
    {entry : SeedEntry} :
    entry ∈ code.canonicalSeed ↔ entry ∈ code.seed :=
  code.canonicalSeed_perm.mem_iff

theorem canonicalSeed_pairwise (code : CanonicalTargetCode d) :
    code.canonicalSeed.Pairwise seedEntryLE := by
  rw [canonicalSeed, canonicalSeedEntries_eq_insertionSort]
  exact List.pairwise_insertionSort seedEntryLE code.seed

/-- Total default used only for malformed empty seeds. -/
def defaultSeedEntry : SeedEntry := (⟨[]⟩, 0)

/-- The deterministic first entry of the canonical seed serialization. -/
def canonicalRootEntry (code : CanonicalTargetCode d) : SeedEntry :=
  code.canonicalSeed.head?.getD defaultSeedEntry

theorem canonicalRootEntry_primrec :
    Primrec (canonicalRootEntry (d := d)) := by
  have hhead : Primrec (fun entries : List SeedEntry =>
      entries.head?.getD defaultSeedEntry) :=
    Primrec.option_getD.comp Primrec.list_head? (Primrec.const defaultSeedEntry)
  exact hhead.comp canonicalSeed_primrec

theorem canonicalRootEntry_computable :
    Computable (canonicalRootEntry (d := d)) :=
  canonicalRootEntry_primrec.to_comp

theorem canonicalRootEntry_mem (code : CanonicalTargetCode d)
    (hne : code.seed ≠ []) :
    code.canonicalRootEntry ∈ code.seed := by
  have hcanonical : code.canonicalSeed ≠ [] := by
    intro hnil
    have hlength := code.canonicalSeed_perm.length_eq
    rw [hnil] at hlength
    cases hseed : code.seed with
    | nil => exact hne hseed
    | cons entry tail => simp [hseed] at hlength
  have hmemCanonical : code.canonicalRootEntry ∈ code.canonicalSeed := by
    cases hseed : code.canonicalSeed with
    | nil => exact absurd hseed hcanonical
    | cons entry tail =>
        simp [canonicalRootEntry, hseed]
  exact mem_canonicalSeed.mp hmemCanonical

theorem seed_ne_nil_of_valid {code : CanonicalTargetCode d}
    (hvalid : code.Valid) : code.seed ≠ [] := by
  intro hnil
  rcases hvalid.seed_isAssembly.nonempty with ⟨p, hp⟩
  have hpvalue : code.decodeSeed p ≠ none := hp
  simp [decodeSeed, hnil] at hpvalue

theorem canonicalRootEntry_mem_of_valid {code : CanonicalTargetCode d}
    (hvalid : code.Valid) :
    code.canonicalRootEntry ∈ code.seed :=
  code.canonicalRootEntry_mem (seed_ne_nil_of_valid hvalid)

private theorem find?_position_eq_some_of_mem
    (entries : List SeedEntry)
    (hnodup : (entries.map fun entry => entry.1.decode d).Nodup)
    {entry : SeedEntry} (hmem : entry ∈ entries) :
    entries.find? (fun candidate =>
      decide (candidate.1.decode d = entry.1.decode d)) = some entry := by
  induction entries with
  | nil => simp at hmem
  | cons head tail ih =>
      simp only [List.map, List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hmem with heq | hmem
      · subst entry
        simp
      · have hne : head.1.decode d ≠ entry.1.decode d := by
          intro heq
          apply hnodup.1
          rw [heq]
          exact List.mem_map.mpr ⟨entry, hmem, rfl⟩
        simp [hne, ih hnodup.2 hmem]

/-- The selected canonical root is an actual tile of the original valid seed. -/
theorem decodeSeed_canonicalRoot {code : CanonicalTargetCode d}
    (hvalid : code.Valid) :
    code.decodeSeed (code.canonicalRootEntry.1.decode d) =
      some (code.tileOfId code.canonicalRootEntry.2) := by
  unfold decodeSeed
  rw [find?_position_eq_some_of_mem code.seed hvalid.seed_positions_nodup
    (canonicalRootEntry_mem_of_valid hvalid)]

/-- Replace only the literal target seed syntax. -/
def withSeed (code : CanonicalTargetCode d)
    (seed : List SeedEntry) : CanonicalTargetCode d :=
  { code with seed := seed }

@[simp] theorem withSeed_glueStrengths (code : CanonicalTargetCode d)
    (seed : List SeedEntry) :
    (code.withSeed seed).glueStrengths = code.glueStrengths := rfl

@[simp] theorem withSeed_tiles (code : CanonicalTargetCode d)
    (seed : List SeedEntry) :
    (code.withSeed seed).tiles = code.tiles := rfl

@[simp] theorem withSeed_seed (code : CanonicalTargetCode d)
    (seed : List SeedEntry) :
    (code.withSeed seed).seed = seed := rfl

@[simp] theorem withSeed_temperature (code : CanonicalTargetCode d)
    (seed : List SeedEntry) :
    (code.withSeed seed).temperature = code.temperature := rfl

@[simp] theorem withSeed_decodeTile (code : CanonicalTargetCode d)
    (seed : List SeedEntry) (tile : TileCode) :
    (code.withSeed seed).decodeTile tile = code.decodeTile tile := rfl

@[simp] theorem withSeed_tileOfId (code : CanonicalTargetCode d)
    (seed : List SeedEntry) (tileId : ℕ) :
    (code.withSeed seed).tileOfId tileId = code.tileOfId tileId := rfl

@[simp] theorem withSeed_tileFinset (code : CanonicalTargetCode d)
    (seed : List SeedEntry) :
    (code.withSeed seed).tileFinset = code.tileFinset := rfl

/-- Pair form of literal target-seed replacement. -/
def withSeedPair (input : CanonicalTargetCode d × List SeedEntry) :
    CanonicalTargetCode d :=
  input.1.withSeed input.2

theorem withSeedPair_primrec : Primrec (withSeedPair (d := d)) := by
  have hto : Primrec (CanonicalTargetCode.equivData d) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  have hfrom : Primrec (CanonicalTargetCode.equivData d).symm := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  have hdata : Primrec (fun input : CanonicalTargetCode d × List SeedEntry =>
      CanonicalTargetCode.equivData d input.1) :=
    hto.comp Primrec.fst
  have hglues : Primrec (fun input : CanonicalTargetCode d × List SeedEntry =>
      (CanonicalTargetCode.equivData d input.1).1) :=
    Primrec.fst.comp hdata
  have htiles : Primrec (fun input : CanonicalTargetCode d × List SeedEntry =>
      (CanonicalTargetCode.equivData d input.1).2.1) :=
    Primrec.fst.comp (Primrec.snd.comp hdata)
  have htemperature : Primrec
      (fun input : CanonicalTargetCode d × List SeedEntry =>
        (CanonicalTargetCode.equivData d input.1).2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hdata))
  have htuple : Primrec (fun input : CanonicalTargetCode d × List SeedEntry =>
      ((CanonicalTargetCode.equivData d input.1).1,
        (CanonicalTargetCode.equivData d input.1).2.1,
        input.2,
        (CanonicalTargetCode.equivData d input.1).2.2.2)) := by
    exact hglues.pair (htiles.pair (Primrec.snd.pair htemperature))
  exact (hfrom.comp htuple).of_eq fun input => rfl

theorem withSeedPair_computable : Computable (withSeedPair (d := d)) :=
  withSeedPair_primrec.to_comp

/-- Replace a code's seed by its canonical permutation. -/
def canonicalizeSeed (code : CanonicalTargetCode d) :
    CanonicalTargetCode d :=
  code.withSeed code.canonicalSeed

theorem canonicalizeSeed_primrec :
    Primrec (canonicalizeSeed (d := d)) :=
  withSeedPair_primrec.comp (Primrec.id.pair canonicalSeed_primrec)

theorem canonicalizeSeed_computable :
    Computable (canonicalizeSeed (d := d)) :=
  canonicalizeSeed_primrec.to_comp

@[simp] theorem canonicalizeSeed_seed (code : CanonicalTargetCode d) :
    code.canonicalizeSeed.seed = code.canonicalSeed := rfl

theorem canonicalizeSeed_perm (code : CanonicalTargetCode d) :
    code.canonicalizeSeed.seed.Perm code.seed :=
  code.canonicalSeed_perm

/-- Deterministic singleton-root syntax, total even on malformed empty codes. -/
def singletonRootCode (code : CanonicalTargetCode d) :
    CanonicalTargetCode d :=
  code.withSeed [code.canonicalRootEntry]

theorem singletonRootCode_primrec :
    Primrec (singletonRootCode (d := d)) := by
  have hsingleton : Primrec (fun code : CanonicalTargetCode d =>
      [code.canonicalRootEntry]) :=
    Primrec.list_cons.comp canonicalRootEntry_primrec (Primrec.const [])
  exact withSeedPair_primrec.comp (Primrec.id.pair hsingleton)

theorem singletonRootCode_computable :
    Computable (singletonRootCode (d := d)) :=
  singletonRootCode_primrec.to_comp

theorem withSeed_singleton_decodeSeed_eq_raw
    (code : CanonicalTargetCode d) (entry : SeedEntry) :
    (code.withSeed [entry]).decodeSeed =
      ATAM.System.SingletonRoot.raw
        (entry.1.decode d) (code.tileOfId entry.2) := by
  funext p
  by_cases hposition : entry.1.decode d = p
  · subst p
    simp [decodeSeed, ATAM.System.SingletonRoot.raw,
      Configuration.place]
    rfl
  · simp [decodeSeed, ATAM.System.SingletonRoot.raw,
      Configuration.place, hposition, Ne.symm hposition]
    rfl

theorem singletonRootCode_decodeSeed_eq_raw
    (code : CanonicalTargetCode d) :
    code.singletonRootCode.decodeSeed =
      ATAM.System.SingletonRoot.raw
        (code.canonicalRootEntry.1.decode d)
        (code.tileOfId code.canonicalRootEntry.2) := by
  exact code.withSeed_singleton_decodeSeed_eq_raw code.canonicalRootEntry

@[simp] theorem singletonRootCode_decodeSeed_root
    (code : CanonicalTargetCode d) :
    code.singletonRootCode.decodeSeed
        (code.canonicalRootEntry.1.decode d) =
      some (code.tileOfId code.canonicalRootEntry.2) := by
  rw [singletonRootCode_decodeSeed_eq_raw]
  exact ATAM.System.SingletonRoot.raw_root _ _

theorem singletonRootCode_valid {code : CanonicalTargetCode d}
    (hvalid : code.Valid) (htemperature : code.temperature = 1) :
    code.singletonRootCode.Valid := by
  have hroot : code.canonicalRootEntry ∈ code.seed :=
    canonicalRootEntry_mem_of_valid hvalid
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
  · simpa [singletonRootCode, withSeed] using hvalid.faces_length
  · simpa [singletonRootCode, withSeed] using hvalid.glue_lt
  · intro entry hentry
    have heq : entry = code.canonicalRootEntry := by
      simpa [singletonRootCode, withSeed] using hentry
    subst entry
    exact hvalid.coords_length _ hroot
  · intro entry hentry
    have heq : entry = code.canonicalRootEntry := by
      simpa [singletonRootCode, withSeed] using hentry
    subst entry
    exact hvalid.tileId_lt _ hroot
  · change (code.tiles.map code.decodeTile).Nodup
    exact hvalid.tiles_nodup
  · simp [singletonRootCode, withSeed]
  · simp [singletonRootCode, withSeed, htemperature]
  · rw [singletonRootCode_decodeSeed_eq_raw]
    exact ATAM.System.SingletonRoot.raw_isAssembly _ _
  · rw [singletonRootCode_decodeSeed_eq_raw]
    rw [show code.singletonRootCode.temperature = 1 by
      exact htemperature]
    exact stable_one_of_bindingConnected
      (ATAM.System.SingletonRoot.raw_bindingConnected
        code.singletonRootCode.gluePhysics.interactionLaw
        (code.canonicalRootEntry.1.decode d)
        (code.tileOfId code.canonicalRootEntry.2))

/-- The exact initialized system of the valid singleton-root code. -/
def singletonRootSystem (code : CanonicalTargetCode d)
    (hvalid : code.Valid) (htemperature : code.temperature = 1) :
    ATAM.System d code.Label :=
  code.singletonRootCode.system
    (singletonRootCode_valid hvalid htemperature)

@[simp] theorem singletonRootSystem_temperature
    (code : CanonicalTargetCode d)
    (hvalid : code.Valid) (htemperature : code.temperature = 1) :
    (code.singletonRootSystem hvalid htemperature).temperature = 1 := by
  change (code.singletonRootCode.system
    (singletonRootCode_valid hvalid htemperature)).temperature = 1
  exact (system_temperature code.singletonRootCode
    (singletonRootCode_valid hvalid htemperature)).trans htemperature

theorem singletonRootSystem_temperatureOne
    (code : CanonicalTargetCode d)
    (hvalid : code.Valid) (htemperature : code.temperature = 1) :
    (code.singletonRootSystem hvalid htemperature).TemperatureOne :=
  code.singletonRootSystem_temperature hvalid htemperature

@[simp] theorem singletonRootSystem_seed
    (code : CanonicalTargetCode d)
    (hvalid : code.Valid) (htemperature : code.temperature = 1) :
    (code.singletonRootSystem hvalid htemperature).seed =
      ATAM.System.SingletonRoot.raw
        (code.canonicalRootEntry.1.decode d)
        (code.tileOfId code.canonicalRootEntry.2) := by
  rw [singletonRootSystem, system_seed,
    singletonRootCode_decodeSeed_eq_raw]

private theorem system_ext
    {Label : Type*} [DecidableEq Label]
    (first second : ATAM.System d Label)
    (hglue : first.glue = second.glue)
    (htiles : first.tileSet = second.tileSet)
    (hseed : first.seed = second.seed)
    (htemperature : first.temperature = second.temperature) :
    first = second := by
  cases first
  cases second
  simp only [ATAM.System.mk.injEq]
  exact ⟨hglue, htiles, hseed, htemperature⟩

set_option backward.isDefEq.respectTransparency false in
/-- The target code's rooted system is the existing semantic singleton-root
construction on its original initialized system. -/
theorem rootedSystem_eq
    (code : CanonicalTargetCode d) (hvalid : code.Valid)
    (htemperature : code.temperature = 1) :
    code.singletonRootSystem hvalid htemperature =
      ATAM.System.SingletonRoot.system (code.system hvalid)
        (show (code.system hvalid).TemperatureOne from htemperature)
        (decodeSeed_canonicalRoot hvalid) := by
  apply system_ext
  · rfl
  · rfl
  · exact singletonRootSystem_seed code hvalid htemperature
  · rw [ATAM.System.SingletonRoot.system_temperature]
    exact (singletonRootSystem_temperature code hvalid htemperature).trans
      htemperature.symm

/-- The original finite seed as a legal state of the computed rooted system. -/
def completedSeedState
    (code : CanonicalTargetCode d) (hvalid : code.Valid)
    (htemperature : code.temperature = 1) :
    (code.singletonRootSystem hvalid htemperature).State :=
  ATAM.System.SingletonRoot.originalSeedState
    (code.system hvalid)
    (show (code.system hvalid).TemperatureOne from htemperature)
    (decodeSeed_canonicalRoot hvalid)

@[simp] theorem completedSeedState_val
    (code : CanonicalTargetCode d) (hvalid : code.Valid)
    (htemperature : code.temperature = 1) :
    (code.completedSeedState hvalid htemperature).1 = code.decodeSeed := by
  exact ATAM.System.SingletonRoot.originalSeedState_val
    (code.system hvalid)
    (show (code.system hvalid).TemperatureOne from htemperature)
    (decodeSeed_canonicalRoot hvalid)

theorem completedSeedState_finite
    (code : CanonicalTargetCode d) (hvalid : code.Valid)
    (htemperature : code.temperature = 1) :
    (code.completedSeedState hvalid htemperature).1.support.Finite := by
  rw [completedSeedState_val]
  exact code.decodeSeed_support_finite

theorem completedSeedState_producible
    (code : CanonicalTargetCode d) (hvalid : code.Valid)
    (htemperature : code.temperature = 1) :
    (code.singletonRootSystem hvalid htemperature).Producible
      (code.completedSeedState hvalid htemperature) := by
  have hfinite := ATAM.System.SingletonRoot.system_finiteProduces_originalSeed
    (code.system hvalid)
    (show (code.system hvalid).TemperatureOne from htemperature)
    (decodeSeed_canonicalRoot hvalid)
  have hseedState :
      (code.singletonRootSystem hvalid htemperature).seedState =
        (ATAM.System.SingletonRoot.system (code.system hvalid)
          (show (code.system hvalid).TemperatureOne from htemperature)
          (decodeSeed_canonicalRoot hvalid)).seedState := by
    apply Subtype.ext
    exact singletonRootSystem_seed code hvalid htemperature
  unfold ATAM.System.Producible
  rw [hseedState]
  exact hfinite.toProduces _

theorem completedSeedState_reseed_eq
    (code : CanonicalTargetCode d) (hvalid : code.Valid)
    (htemperature : code.temperature = 1) :
    (code.singletonRootSystem hvalid htemperature).reseed
      (code.completedSeedState hvalid htemperature)
      (code.completedSeedState_finite hvalid htemperature) =
        code.system hvalid := by
  apply system_ext
  · rfl
  · rfl
  · exact code.completedSeedState_val hvalid htemperature
  · rfl

/-- Complete target-side data needed by the executable finite-seed lift. -/
structure CanonicalRooting (code : CanonicalTargetCode d)
    (hvalid : code.Valid) (htemperature : code.temperature = 1) where
  rootedValid : code.singletonRootCode.Valid
  alpha : (code.singletonRootCode.system rootedValid).State
  alpha_producible :
    (code.singletonRootCode.system rootedValid).Producible alpha
  alpha_finite : alpha.1.support.Finite
  alpha_val : alpha.1 = code.decodeSeed
  reseed_eq :
    (code.singletonRootCode.system rootedValid).reseed alpha alpha_finite =
      code.system hvalid

/-- Canonical rooting is completely derived from the computed root and the
existing singleton-root reconstruction theorem. -/
def canonicalRooting
    (code : CanonicalTargetCode d) (hvalid : code.Valid)
    (htemperature : code.temperature = 1) :
    CanonicalRooting code hvalid htemperature where
  rootedValid := singletonRootCode_valid hvalid htemperature
  alpha := code.completedSeedState hvalid htemperature
  alpha_producible := code.completedSeedState_producible hvalid htemperature
  alpha_finite := code.completedSeedState_finite hvalid htemperature
  alpha_val := code.completedSeedState_val hvalid htemperature
  reseed_eq := code.completedSeedState_reseed_eq hvalid htemperature

#check canonicalSeed_perm
#check canonicalSeed_pairwise
#check canonicalRootEntry_mem_of_valid
#check decodeSeed_canonicalRoot
#check canonicalizeSeed_computable
#check singletonRootCode_computable
#check singletonRootCode_decodeSeed_eq_raw
#check singletonRootCode_valid
#check singletonRootSystem_temperatureOne
#check singletonRootSystem_seed
#check rootedSystem_eq
#check completedSeedState_producible
#check completedSeedState_reseed_eq
#check canonicalRooting

#print axioms canonicalSeed_perm
#print axioms canonicalSeed_pairwise
#print axioms canonicalRootEntry_mem_of_valid
#print axioms decodeSeed_canonicalRoot
#print axioms canonicalizeSeed_computable
#print axioms singletonRootCode_computable
#print axioms singletonRootCode_decodeSeed_eq_raw
#print axioms singletonRootCode_valid
#print axioms singletonRootSystem_temperatureOne
#print axioms singletonRootSystem_seed
#print axioms rootedSystem_eq
#print axioms completedSeedState_producible
#print axioms completedSeedState_reseed_eq
#print axioms canonicalRooting

end CanonicalTargetCode
end Simulation
end Tile
