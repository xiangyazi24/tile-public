/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5TakePrime
public import Tile.Section4.Round3.R5NativeDecodeTables
public import Tile.Section4.Round3.R5TakeLastNative

@[expose] public section


/-! Additive native prime tables, code data and representation. The installed
platform, raw seed, geometry and positional candidate reader are preserved. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5PrimeLayout
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.Round3.R5CodeBuilderTables
open Tile.Section4.Round3.R5Witness
open Tile.Section4.Round3.CommitDecoder

/-- The native table with only TAKE narrowed, at the source index sideIdx d. -/
noncomputable def primeDecodeTables (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) :
    R5DecodeTables (L := String) code hcode :=
  { R5NativeDecodeTables.nativeDecodeTables code hcode hseed with
    IsTake := fun d k τ => R5TakePrime.TakePrime (MacroSeedR5Lane.sideIdx d) k τ
    take_not_pass := fun d k τ =>
      R5TakePrime.takePrime_not_pass (MacroSeedR5Lane.sideIdx d) k τ }

/-- Keep the actual native seed data and geometry, replacing only TAKE. -/
noncomputable def primeCodeData (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1)
    (scalePred : ℕ) (decoder : List (Option ℕ)) :
    R5CodeData Tile.Section4.U4.R5Platform.platform
      Tile.Section4.U4.R5Platform.tileIndex code hcode :=
  { R5TakeLastNative.ND code hcode hseed scalePred decoder with
    IsTake := (primeDecodeTables code hcode hseed).IsTake
    take_not_pass := (primeDecodeTables code hcode hseed).take_not_pass }

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))

/-- The paper's L', on the unchanged native block offsets. -/
noncomputable def primeLayout :=
  (primeCodeData code hcode hseed scalePred decoder).layout

/-- The paper's R', with validity on all raw block contents. -/
noncomputable def primeRepresentation :=
  (primeCodeData code hcode hseed scalePred decoder).representation

/-- Range validity uses the same seed names and positional candidate table. -/
theorem prime_rangeIn :
    (primeRepresentation code hcode hseed scalePred decoder).RangeIn
      (code.system hcode).tileSet :=
  (primeCodeData code hcode hseed scalePred decoder).rangeIn

/-- The empty block has no centre and remains undefined. -/
theorem prime_emptyUndefined :
    (primeRepresentation code hcode hseed scalePred decoder).EmptyUndefined :=
  (primeLayout code hcode hseed scalePred decoder).toRepresentation_emptyUndefined

/-- The two objects share the actual native raw simulator seed. -/
theorem prime_seed_eq :
    (primeCodeData code hcode hseed scalePred decoder).simulator.seed =
      (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.seed := rfl

/-- Every prime commit is an old commit on the identical raw content. -/
theorem prime_commit_old (d : Fin 4) (k : ℕ)
    (c : Configuration
      (Blocks.Offset 3 (ReprR5.blockScale code.tiles.length))
      (TileType 3 (GluePort String))) :
    (primeLayout code hcode hseed scalePred decoder).Commit d k c →
      (R5TakeLastNative.ND code hcode hseed scalePred decoder).layout.Commit d k c := by
  rintro ⟨hk, ⟨τ, hτ, ht⟩, hp⟩
  exact ⟨hk, ⟨τ, hτ,
    R5TakePrime.takePrime_sourceWrite (MacroSeedR5Lane.sideIdx d) k τ ht⟩, hp⟩

/-- Narrowing TAKE can only remove decoded values, pointwise on the same content. -/
theorem prime_decode_old
    (c : Configuration
      (Blocks.Offset 3 (ReprR5.blockScale code.tiles.length))
      (TileType 3 (GluePort String)))
    (t : TileType 2 (GluePort code.Label))
    (h : (primeLayout code hcode hseed scalePred decoder).decode c = some t) :
    (R5TakeLastNative.ND code hcode hseed scalePred decoder).layout.decode c = some t := by
  obtain ⟨τ, hc, hs | ⟨hs, d, k, hd, hk, he⟩⟩ :=
    ((primeLayout code hcode hseed scalePred decoder).decode_eq_some_iff c t).mp h
  · exact (R5TakeLastNative.ND code hcode hseed scalePred decoder).layout.decode_seed hc hs
  · exact (R5TakeLastNative.ND code hcode hseed scalePred decoder).layout.decode_commit
      hc hs hd (prime_commit_old code hcode hseed scalePred decoder d k c hk) he

/-- On the actual native seed, no old commit branch exists: every advertised
station is vacant. The shared seed branch therefore gives exactly the old image. -/
theorem prime_seed_decode_iff (b : Position 3) (t : TileType 2 (GluePort code.Label)) :
    (primeLayout code hcode hseed scalePred decoder).decode
      (Blocks.extract (ReprR5.blockScale code.tiles.length)
        (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.seed b) = some t ↔
    (R5TakeLastNative.ND code hcode hseed scalePred decoder).layout.decode
      (Blocks.extract (ReprR5.blockScale code.tiles.length)
        (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.seed b) = some t := by
  constructor
  · exact prime_decode_old code hcode hseed scalePred decoder _ t
  · intro h
    obtain ⟨τ, hc, hs | ⟨_, d, k, _, hk, _⟩⟩ :=
      ((R5TakeLastNative.ND code hcode hseed scalePred decoder).layout.decode_eq_some_iff _ t).mp h
    · exact (primeLayout code hcode hseed scalePred decoder).decode_seed hc hs
    · obtain ⟨σ, hσ, _⟩ := hk.2.1
      have hv := R5TakeLastNative.native_seed_station_vacant
        code hcode hseed scalePred decoder b d hk.1
      change (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.seed
        (Blocks.cellOf (ReprR5.blockScale code.tiles.length) b
          (R5SelectSites.station code.tiles.length d k)) = some σ at hσ
      rw [hv] at hσ
      cases hσ

/-- Exact target seed image on the common native raw seed, for R'. -/
theorem prime_seed_represented :
    (primeRepresentation code hcode hseed scalePred decoder).represented
      Paper.GridLayout.slice
      (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.seed =
        (code.system hcode).seed := by
  have hold := R5NativeSeedFieldsAllCode.nativeSeedRepresented code hcode hseed scalePred decoder
  funext y
  have heq :
      (primeRepresentation code hcode hseed scalePred decoder).represented
        Paper.GridLayout.slice
        (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.seed y =
      (R5TakeLastNative.ND code hcode hseed scalePred decoder).representation.represented
        Paper.GridLayout.slice
        (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.seed y := by
    apply Option.ext
    intro t
    exact prime_seed_decode_iff code hcode hseed scalePred decoder _ t
  exact heq.trans (congrFun hold y)

#check primeDecodeTables
#check primeLayout
#check primeRepresentation
#check prime_seed_represented
#print axioms primeDecodeTables
#print axioms primeCodeData
#print axioms primeLayout
#print axioms primeRepresentation
#print axioms prime_rangeIn
#print axioms prime_emptyUndefined
#print axioms prime_seed_eq
#print axioms prime_commit_old
#print axioms prime_decode_old
#print axioms prime_seed_decode_iff
#print axioms prime_seed_represented
end Tile.Section4.Round3.R5PrimeLayout
