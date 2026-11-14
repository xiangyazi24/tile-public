/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.FiniteSeedGrow
import Tile.Simulation.ProgramDecoderCertificate
import Tile.Blocks.Clean

/-!
# The block envelope of a planar target seed, and a decidable realization test

For a three-dimensional simulator at block scale `s` with the planar slice
`q ↦ (q₀, q₁, 0)`, and a two-dimensional target code:

* `envC s seed` lists the cells of the origin block, of every block `slice q` of a
  seed cell `q`, and of their six face neighbours.  `support_mem_env`: every cell
  of a cleanly mapping simulator configuration that represents the target seed
  lies in the envelope.
* `accept index s row code L` checks, on a placement list `L`, that every listed
  cell lies in the envelope and that the rank decoder `row` reads the target seed
  id at every planar projection of an envelope block.  `accept_iff`: for a
  cleanly mapping configuration `cfg index L` using only platform tiles, the
  test holds exactly when the configuration represents the target seed, provided
  the representation decodes platform blocks through `row` and block ranks.

Both are primitive recursive (`envC_primrec`, `accept_primrec`).  Block ranks are
recomputed from the list (`rankL`), digit by digit, as `blockRank` does.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation
namespace BlockEnvelope

open ATAM Geometry SeedListReplay FiniteSeedGrow

universe v

noncomputable section

/-! ## 1. Coordinate codes -/

/-- The planar projection code of a code. -/
def code2 (c : List ℤ) : List ℤ := [c.getD 0 0, c.getD 1 0]

/-- The block code of a planar code under the slice `q ↦ (q₀, q₁, 0)`. -/
def embedC (c : List ℤ) : List ℤ := [c.getD 0 0, c.getD 1 0, 0]

/-- The neighbouring block code across a direction. -/
def shiftC (b : List ℤ) (e : Direction 3) : List ℤ :=
  List.ofFn fun i : Fin 3 => e.step i + b.getD i 0

/-- The envelope blocks of a target seed. -/
def blocksC (seed : List (PositionCode × ℕ)) : List (List ℤ) :=
  [0, 0, 0] :: seed.flatMap fun e =>
    embedC e.1.coords :: (dirs 3).map (shiftC (embedC e.1.coords))

/-- Cell `k` (mixed radix `m`) of the block with code `b`. -/
def cellC (m : ℕ) (b : List ℤ) (k : ℕ) : List ℤ :=
  List.ofFn fun i : Fin 3 => (m : ℤ) * b.getD i 0 + ((k / m ^ (i : ℕ) % m : ℕ) : ℤ)

/-- **The envelope**: every cell of every envelope block. -/
def envC (m : ℕ) (seed : List (PositionCode × ℕ)) : List (List ℤ) :=
  (blocksC seed).flatMap fun b => (List.range (m ^ 3)).map (cellC m b)

/-- The planar positions to be checked. -/
def targetsC (seed : List (PositionCode × ℕ)) : List (List ℤ) := (blocksC seed).map code2

/-- The position of a code. -/
abbrev posOf (d : ℕ) (c : List ℤ) : Position d := (⟨c, 0⟩ : SeedPlacementCode).position d

theorem posOf_posCode {d : ℕ} (p : Position d) : posOf d (posCode p) = p :=
  position_posCode p 0

theorem posCode_vec3 (a b c : ℤ) : posCode (![a, b, c] : Position 3) = [a, b, c] := by
  simp [posCode, List.ofFn_succ]

theorem posCode_vec2 (a b : ℤ) : posCode (![a, b] : Position 2) = [a, b] := by
  simp [posCode, List.ofFn_succ]

theorem posCode_injective {d : ℕ} : Function.Injective (posCode (d := d)) := by
  intro p q h
  exact List.ofFn_injective h

theorem posCode_posOf2 (c : List ℤ) : posCode (posOf 2 c) = code2 c := by
  have h : posOf 2 c = ![c.getD 0 0, c.getD 1 0] := by
    funext i
    fin_cases i <;> rfl
  rw [h, posCode_vec2]
  rfl

theorem posCode_origin : posCode (Position.origin : Position 3) = [0, 0, 0] := by
  have h : (Position.origin : Position 3) = ![0, 0, 0] := by
    funext i
    fin_cases i <;> rfl
  rw [h, posCode_vec3]

variable (slice : Blocks.SliceEmbedding 2 3)
  (hslice : ∀ q : Position 2, slice.embed q = ![q 0, q 1, 0])

include hslice in
theorem posCode_embed (c : List ℤ) : posCode (slice.embed (posOf 2 c)) = embedC c := by
  rw [hslice, posCode_vec3]
  rfl

theorem posCode_translate (B : Position 3) (e : Direction 3) :
    posCode (Position.translate e.step B) = shiftC (posCode B) e := by
  unfold shiftC posCode
  congr 1
  funext i
  rw [getD_ofFn]
  rfl

theorem cellC_eq (s : ℕ+) (b : List ℤ) (r : Blocks.Offset 3 s) :
    cellC s b (finFunctionFinEquiv r) = posCode (Blocks.cellOf s (posOf 3 b) r) := by
  unfold cellC posCode
  congr 1
  funext i
  have h := BoundedLengthSearch.seqAt_finFunctionFinEquiv r i
  unfold BoundedLengthSearch.seqAt at h
  rw [h]
  rfl

theorem mem_env {s : ℕ+} {seed : List (PositionCode × ℕ)} {b : List ℤ}
    (hb : b ∈ blocksC seed) (r : Blocks.Offset 3 s) :
    posCode (Blocks.cellOf s (posOf 3 b) r) ∈ envC s seed := by
  unfold envC
  rw [List.mem_flatMap]
  refine ⟨b, hb, List.mem_map.mpr ⟨finFunctionFinEquiv r, ?_, cellC_eq s b r⟩⟩
  exact List.mem_range.mpr (finFunctionFinEquiv r).2

theorem env_block {s : ℕ+} {seed : List (PositionCode × ℕ)} {x : List ℤ}
    (hx : x ∈ envC s seed) :
    ∃ b ∈ blocksC seed, ∃ r : Blocks.Offset 3 s, x = posCode (Blocks.cellOf s (posOf 3 b) r) := by
  unfold envC at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨b, hb, hk⟩ := hx
  obtain ⟨k, hkr, rfl⟩ := List.mem_map.mp hk
  have hlt : k < (s : ℕ) ^ 3 := List.mem_range.mp hkr
  refine ⟨b, hb, finFunctionFinEquiv.symm ⟨k, hlt⟩, ?_⟩
  rw [← cellC_eq, Equiv.apply_symm_apply]

/-! ## 2. Envelope containment from clean mapping -/

include hslice in
/-- **Every cell of a clean realization of the target seed lies in the envelope.** -/
theorem support_mem_env {X : Type*} (s : ℕ+) (code : CanonicalTargetCode 2)
    (R : Blocks.Representation 3 2 s X (TileType 2 (GluePort code.Label)))
    (C : Configuration (Position 3) X) (hclean : R.MapsCleanly slice C)
    (hrep : R.represented slice C = code.decodeSeed) (p : Position 3)
    (hp : p ∈ C.support) : posCode p ∈ envC s code.seed := by
  have hocc : Blocks.OccupiedBlock s C (Blocks.blockIndex s p) := by
    refine ⟨Blocks.offset s p, ?_⟩
    show C (Blocks.cellOf s (Blocks.blockIndex s p) (Blocks.offset s p)) ≠ none
    rw [Blocks.cellOf_address]
    exact hp
  have hc : Blocks.MapsCleanlyTo s slice C code.decodeSeed := by
    have h := hclean
    unfold Blocks.Representation.MapsCleanly at h
    rwa [hrep] at h
  have hblock : posCode (Blocks.blockIndex s p) ∈ blocksC code.seed := by
    rcases hc with horig | hnear
    · rw [horig _ hocc, posCode_origin]
      exact List.mem_cons_self ..
    · obtain ⟨q, hq, hw⟩ := hnear _ hocc
      obtain ⟨tile, htile⟩ := Option.ne_none_iff_exists'.mp hq
      obtain ⟨e, he, rfl, -⟩ := CanonicalTargetCode.decodeSeed_eq_some htile
      have hemb : posCode (slice.embed (e.1.decode 2)) = embedC e.1.coords :=
        posCode_embed slice hslice e.1.coords
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr ⟨e, he, ?_⟩
      rcases hw with heq | hadj
      · rw [heq, hemb]
        exact List.mem_cons_self ..
      · obtain ⟨dir, hdir⟩ := hadj.symm
        rw [hdir, posCode_translate, hemb]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨dir, mem_dirs dir, rfl⟩)
  have hcell := mem_env (s := s) hblock (Blocks.offset s p)
  rwa [posOf_posCode, Blocks.cellOf_address] at hcell

/-! ## 3. Block ranks of lists -/

variable {Label : Type v} [DecidableEq Label] {platform : TilePlatform 3 Label}

/-- The runtime symbol of an optional id. -/
def symF (index : PlatformTileIndex platform) (o : Option ℕ) : ℕ :=
  (index.symbolOf (o.map index.decodeTileId)).val

/-- The runtime symbol of a listed cell. -/
def symL (index : PlatformTileIndex platform) (L : List SeedPlacementCode) (c : List ℤ) : ℕ :=
  symF index ((lookupAt 3 L ⟨c, 0⟩).map SeedPlacementCode.tileId)

/-- Partial mixed-radix rank of a block of a list. -/
def rankUpTo (index : PlatformTileIndex platform) (m : ℕ) (L : List SeedPlacementCode)
    (b : List ℤ) (M : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun k acc => acc + symL index L (cellC m b k) * (index.tileCount + 1) ^ k) M

/-- The block rank of a block of a list. -/
def rankL (index : PlatformTileIndex platform) (m : ℕ) (L : List SeedPlacementCode)
    (b : List ℤ) : ℕ :=
  rankUpTo index m L b (m ^ 3)

theorem rankUpTo_eq_sum (index : PlatformTileIndex platform) (m : ℕ)
    (L : List SeedPlacementCode) (b : List ℤ) (M : ℕ) :
    rankUpTo index m L b M = ∑ k ∈ Finset.range M,
      symL index L (cellC m b k) * (index.tileCount + 1) ^ k := by
  induction M with
  | zero => rfl
  | succ M ih =>
      rw [Finset.sum_range_succ, ← ih]
      rfl

theorem symL_posCode (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (p : Position 3) :
    symL index L (posCode p) = (index.symbolOf (cfg index L p)).val := by
  have h := cfg_position index L ⟨posCode p, 0⟩
  rw [position_posCode] at h
  rw [h, symL, symF, Option.map_map]
  rfl

theorem rankL_eq (index : PlatformTileIndex platform) (s : ℕ+) (L : List SeedPlacementCode)
    (B : Position 3) :
    rankL index s L (posCode B) = index.blockRank s (Blocks.extract s (cfg index L) B) := by
  unfold rankL
  rw [rankUpTo_eq_sum, PlatformTileIndex.blockRank, finFunctionFinEquiv_apply,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun cell _ => ?_
  congr 1
  have hc := cellC_eq s (posCode B) (finFunctionFinEquiv.symm cell)
  rw [Equiv.apply_symm_apply, posOf_posCode] at hc
  rw [hc, symL_posCode]
  rfl

theorem blockRank_empty (index : PlatformTileIndex platform) (s : ℕ+) :
    index.blockRank s (fun _ => none) = 0 := by
  rw [PlatformTileIndex.blockRank, finFunctionFinEquiv_apply]
  simp [PlatformTileIndex.symbolOf]

/-! ## 4. The realization test -/

/-- The target seed id at a planar code. -/
def seedIdAt (code : CanonicalTargetCode 2) (q : List ℤ) : Option ℕ :=
  (code.seed.find? fun e => samePos 2 ⟨e.1.coords, 0⟩ ⟨q, 0⟩).map Prod.snd

/-- **The realization test.** -/
def accept (index : PlatformTileIndex platform) (m : ℕ) (row : ℕ → Option ℕ)
    (code : CanonicalTargetCode 2) (L : List SeedPlacementCode) : Bool :=
  (targetsC code.seed).all (fun q => decide (row (rankL index m L (embedC q)) = seedIdAt code q)) &&
    L.all fun e => (envC m code.seed).any fun x =>
      decide (x = List.ofFn fun i : Fin 3 => e.coords.getD i 0)

theorem decodeSeed_posOf (code : CanonicalTargetCode 2) (q : List ℤ) :
    code.decodeSeed (posOf 2 q) = (seedIdAt code q).map code.tileOfId := by
  unfold CanonicalTargetCode.decodeSeed seedIdAt
  have hp : (fun e : PositionCode × ℕ => decide (e.1.decode 2 = posOf 2 q)) =
      fun e => samePos 2 ⟨e.1.coords, 0⟩ ⟨q, 0⟩ := by
    funext e
    rw [Bool.eq_iff_iff, decide_eq_true_iff, samePos_iff]
    rfl
  rw [hp]
  cases code.seed.find? (fun e => samePos 2 ⟨e.1.coords, 0⟩ ⟨q, 0⟩) <;> rfl

theorem decodeOutput_eq_iff (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (x y : Option ℕ) (hx : ∀ i, x = some i → i < code.tiles.length)
    (hy : ∀ i, y = some i → i < code.tiles.length) :
    ProgramData.decodeOutput code x = y.map code.tileOfId ↔ x = y := by
  have htile : ∀ i (h : i < code.tiles.length),
      code.tileOfId i = code.decodeTile (code.tiles[i]'h) := by
    intro i h
    unfold CanonicalTargetCode.tileOfId
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  cases x with
  | none =>
      cases y with
      | none => simp [ProgramData.decodeOutput]
      | some j => simp [ProgramData.decodeOutput]
  | some i =>
      have hi := hx i rfl
      cases y with
      | none => simp [ProgramData.decodeOutput, hi]
      | some j =>
          have hj := hy j rfl
          simp only [ProgramData.decodeOutput, hi, dite_true, Option.map_some,
            Option.some.injEq, htile j hj]
          have hnd := hcode.tiles_nodup
          constructor
          · intro h
            have h' : (code.tiles.map code.decodeTile)[i]'(by simpa using hi) =
                (code.tiles.map code.decodeTile)[j]'(by simpa using hj) := by
              simpa using h
            exact (hnd.getElem_inj_iff).mp h'
          · rintro rfl
            rfl

include hslice in
theorem represented_posOf (index : PlatformTileIndex platform) (s : ℕ+)
    (code : CanonicalTargetCode 2) (row : ℕ → Option ℕ)
    (R : Blocks.Representation 3 2 s (TileType 3 (GluePort Label))
      (TileType 2 (GluePort code.Label)))
    (hagree : ∀ B : Blocks.Content 3 s (TileType 3 (GluePort Label)),
      UsesOnly platform.tileSet B →
        R.decode B = ProgramData.decodeOutput code (row (index.blockRank s B)))
    (L : List SeedPlacementCode) (huses : UsesOnly platform.tileSet (cfg index L))
    (q : List ℤ) :
    R.represented slice (cfg index L) (posOf 2 q) =
      ProgramData.decodeOutput code (row (rankL index s L (embedC q))) := by
  rw [Blocks.Representation.represented_apply,
    hagree (Blocks.extract s (cfg index L) (slice.embed (posOf 2 q))) (fun r t h => huses _ t h),
    ← posCode_embed slice hslice q, rankL_eq]

include hslice in
/-- **The test recognizes realizations of the target seed.** -/
theorem accept_iff (index : PlatformTileIndex platform) (s : ℕ+)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (row : ℕ → Option ℕ)
    (R : Blocks.Representation 3 2 s (TileType 3 (GluePort Label))
      (TileType 2 (GluePort code.Label)))
    (hagree : ∀ B : Blocks.Content 3 s (TileType 3 (GluePort Label)),
      UsesOnly platform.tileSet B →
        R.decode B = ProgramData.decodeOutput code (row (index.blockRank s B)))
    (hrow0 : row 0 = none) (hrowlt : ∀ r i, row r = some i → i < code.tiles.length)
    (L : List SeedPlacementCode) (huses : UsesOnly platform.tileSet (cfg index L))
    (hclean : R.MapsCleanly slice (cfg index L)) :
    accept index s row code L = true ↔ R.represented slice (cfg index L) = code.decodeSeed := by
  have hseedlt : ∀ q i, seedIdAt code q = some i → i < code.tiles.length := by
    intro q i h
    unfold seedIdAt at h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hcode.tileId_lt e (List.mem_of_find?_eq_some he)
  have hpoint : ∀ q : List ℤ, row (rankL index s L (embedC q)) = seedIdAt code q ↔
      R.represented slice (cfg index L) (posOf 2 q) = code.decodeSeed (posOf 2 q) := by
    intro q
    rw [represented_posOf slice hslice index s code row R hagree L huses q, decodeSeed_posOf,
      decodeOutput_eq_iff code hcode _ _ (hrowlt _) (hseedlt q)]
  unfold accept
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨hQ, hL⟩
    funext q2
    by_cases hq : posCode q2 ∈ targetsC code.seed
    · have h := (hpoint (posCode q2)).1 (hQ _ hq)
      rwa [show posOf 2 (posCode q2) = q2 from position_posCode q2 0] at h
    · have hnone : code.decodeSeed q2 = none := by
        by_contra hne
        obtain ⟨tile, htile⟩ := Option.ne_none_iff_exists'.mp hne
        obtain ⟨e, he, rfl, -⟩ := CanonicalTargetCode.decodeSeed_eq_some htile
        apply hq
        unfold targetsC
        refine List.mem_map.mpr ⟨embedC e.1.coords, ?_, ?_⟩
        · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, he, List.mem_cons_self ..⟩)
        · rw [show posCode (e.1.decode 2) = code2 e.1.coords from posCode_posOf2 e.1.coords]
          rfl
      rw [hnone]
      have hempty : Blocks.extract s (cfg index L) (slice.embed q2) = fun _ => none := by
        funext r
        by_contra hne
        apply hq
        have hp : Blocks.cellOf s (slice.embed q2) r ∈ (cfg index L).support := hne
        obtain ⟨e, he, hep⟩ := (mem_support_cfg index L _).1 hp
        obtain ⟨x, hx, hxe⟩ := hL e he
        obtain ⟨b, hb, r', hb'⟩ := env_block hx
        have hpos : posCode (Blocks.cellOf s (slice.embed q2) r) =
            List.ofFn fun i : Fin 3 => e.coords.getD i 0 := by
          rw [← hep]
          rfl
        rw [← hxe, hb'] at hpos
        have hcell := posCode_injective hpos
        have hblk := congrArg (Blocks.blockIndex s) hcell
        rw [Blocks.blockIndex_cellOf, Blocks.blockIndex_cellOf, hslice] at hblk
        unfold targetsC
        refine List.mem_map.mpr ⟨b, hb, ?_⟩
        have h0 := congrFun hblk 0
        have h1 := congrFun hblk 1
        rw [show posCode q2 = [q2 0, q2 1] by
          rw [show q2 = ![q2 0, q2 1] by funext i; fin_cases i <;> rfl, posCode_vec2]; rfl]
        unfold code2
        have h0' : q2 0 = b.getD 0 0 := h0
        have h1' : q2 1 = b.getD 1 0 := h1
        rw [h0', h1']
      rw [Blocks.Representation.represented_apply, hempty,
        hagree (fun _ => none) (fun _ _ h => by simp at h), blockRank_empty, hrow0]
      rfl
  · intro hrep
    refine ⟨fun q _ => (hpoint q).2 (by rw [hrep]), fun e he => ?_⟩
    have hp : e.position 3 ∈ (cfg index L).support :=
      (mem_support_cfg index L _).2 ⟨e, he, rfl⟩
    exact ⟨_, support_mem_env slice hslice s code R _ hclean hrep _ hp, rfl⟩

#print axioms support_mem_env
#print axioms rankL_eq
#print axioms accept_iff

end

end BlockEnvelope
end Simulation
end Tile
