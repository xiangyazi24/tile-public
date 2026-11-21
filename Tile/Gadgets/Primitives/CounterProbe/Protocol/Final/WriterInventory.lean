/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.WriterRoute
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.WriterKey
import Tile.ATAM.InventoryFiber
import Tile.ATAM.Frontier

/-!
# Edge-indexed inventory for the final writer column

The glue carrier is quotiented by the shared `WriterKey`: alias pairs that
share the same `(input, writtenBit, nextCtl)` triple now produce identical
physical tiles, eliminating the multi-receiver race identified in the source analysis.

The canonical-key design defines one tile function indexed by `WriterKey × Fin`,
then wraps it for the twelve nominal `PassCtl × Bool` schedule rows.

Role-to-tile injectivity is not claimed.  No `CanAttach`, `OnlyMove`, or
D1 closure statement is made.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

open Tile.ATAM

/-! ## 1. WriterCase -/

structure WriterCase where
  ctl : PassCtl
  input : Bool
  deriving DecidableEq, Fintype, Repr

def WriterCase.directions (wc : WriterCase) : List (Tile.Geometry.Direction 3) :=
  finalCtlWriterDirections wc.ctl wc.input

/-! ## 2. Canonical key directions and path length -/

def writerKeyDirections (wk : WriterKey) : List (Tile.Geometry.Direction 3) :=
  finalCtlWriterDirections (writerKeyReprCtl wk.1) wk.1.input

theorem writerDirections_eq_of_key_eq :
    ∀ (c c' : PassCtl) (b b' : Bool),
    writerKey c b = writerKey c' b' →
    finalCtlWriterDirections c b = finalCtlWriterDirections c' b' := by
  decide

theorem writerKeyDirections_eq (c : PassCtl) (b : Bool) :
    writerKeyDirections (writerKey c b) = finalCtlWriterDirections c b :=
  writerDirections_eq_of_key_eq _ _ _ _ (writerKeyReprCtl_correct (writerKey c b))

def writerKeyPathLength (wk : WriterKey) : ℕ :=
  (writerKeyDirections wk).length + 1

def writerPathLength (ctl : PassCtl) (input : Bool) : ℕ :=
  (finalCtlWriterDirections ctl input).length + 1

theorem writerKeyPathLength_eq (c : PassCtl) (b : Bool) :
    writerKeyPathLength (writerKey c b) = writerPathLength c b := by
  unfold writerKeyPathLength writerPathLength
  congr 1; exact congrArg List.length (writerKeyDirections_eq c b)

theorem writerPathLength_eq (ctl : PassCtl) (input : Bool) :
    (finalCtlWriterLocalPath ctl input).length = writerPathLength ctl input := by
  simp [finalCtlWriterLocalPath, finalOwnedWriterLocalPath,
    finalCtlWriterDirections, writerPathLength, finalWalkCells_length]

theorem writerPathLength_eq_cells (ctl : PassCtl) (input : Bool) :
    (finalCtlWriterLocalPath ctl input).length = writerPathLength ctl input :=
  writerPathLength_eq ctl input

/-! ## 3. WriterGlue -/

/-- The fixed eight-edge entry is a prefix of every writer program. -/
private theorem writerDirections_entry_bound (ctl : PassCtl) (input : Bool) :
    8 ≤ (finalCtlWriterDirections ctl input).length := by
  simp only [finalCtlWriterDirections, finalOwnedWriterDirections,
    finalWriterEntryDirections, List.length_append, List.length_replicate]
  omega

private theorem five_lt_writerPathLength (ctl : PassCtl) (input : Bool) :
    5 < writerPathLength ctl input := by
  have h := writerDirections_entry_bound ctl input
  unfold writerPathLength
  omega

def writerMaxEdges : ℕ := 134

theorem writerDirections_length_le (ctl : PassCtl) (input : Bool) :
    (finalCtlWriterDirections ctl input).length ≤ writerMaxEdges := by
  cases ctl with
  | scan seen =>
      cases seen <;> cases input <;>
        norm_num [finalCtlWriterDirections, finalOwnedWriterDirections,
          finalWriterEntryDirections, finalReceiptSelectorDetourDirections,
          finalWriterToTailSelectorDirections, finalTailSelectorMastDirections,
          finalWriterAfterTailSelectorDirections, finalWriterReturnLaneHeight,
          finalTailSelectorMastDescent, FinalTailMode.next, FinalTailMode.ofPassCtl,
          writtenBit, Binary.subtractBit, writerMaxEdges, List.length_append, List.length_replicate]
  | dec borrow seen =>
      cases borrow <;> cases seen <;> cases input <;>
        norm_num [finalCtlWriterDirections, finalOwnedWriterDirections,
          finalWriterEntryDirections, finalReceiptSelectorDetourDirections,
          finalWriterToTailSelectorDirections, finalTailSelectorMastDirections,
          finalWriterAfterTailSelectorDirections, finalWriterReturnLaneHeight,
          finalTailSelectorMastDescent, FinalTailMode.next, FinalTailMode.ofPassCtl,
          writtenBit, Binary.subtractBit, writerMaxEdges, List.length_append, List.length_replicate]

theorem writerKeyDirections_length_le (wk : WriterKey) :
    (writerKeyDirections wk).length ≤ writerMaxEdges :=
  writerDirections_length_le _ _

inductive WriterGlue where
  | entry : WriterKey → WriterGlue
  | seam : WriterKey → Fin writerMaxEdges → WriterGlue
  | exit : WriterKey → WriterGlue
  deriving DecidableEq, Fintype, Repr

def writerPhysics : GluePhysics WriterGlue where
  strength := fun _ => 1

/-! ## 4. Canonical tile construction -/

theorem writerKeyDirections_length_pos (wk : WriterKey) :
    0 < (writerKeyDirections wk).length := by
  have h := writerDirections_entry_bound (writerKeyReprCtl wk.1) wk.1.input
  change 0 < (finalCtlWriterDirections (writerKeyReprCtl wk.1) wk.1.input).length
  omega

private theorem wkEdgeBound {wk : WriterKey}
    {k : Fin (writerKeyPathLength wk)} (_hk : k.val ≠ 0) :
    k.val - 1 < (writerKeyDirections wk).length := by
  have := k.isLt; unfold writerKeyPathLength at this; omega

private theorem wkEdgeBound' {wk : WriterKey}
    {k : Fin (writerKeyPathLength wk)}
    (_hk : k.val ≠ (writerKeyDirections wk).length) :
    k.val < (writerKeyDirections wk).length := by
  have := k.isLt; unfold writerKeyPathLength at this; omega

private theorem wkSeamBound {wk : WriterKey}
    {j : ℕ} (hj : j < (writerKeyDirections wk).length) : j < writerMaxEdges :=
  Nat.lt_of_lt_of_le hj (writerKeyDirections_length_le wk)

def writerKeyArrivalDir (wk : WriterKey) (k : Fin (writerKeyPathLength wk)) :
    Tile.Geometry.Direction 3 :=
  if h : k.val = 0 then finalWest
  else ((writerKeyDirections wk).get ⟨k.val - 1, wkEdgeBound h⟩).opposite

def writerKeyDepartureDir (wk : WriterKey) (k : Fin (writerKeyPathLength wk)) :
    Tile.Geometry.Direction 3 :=
  if h : k.val = (writerKeyDirections wk).length then finalEast
  else (writerKeyDirections wk).get ⟨k.val, wkEdgeBound' h⟩

def writerKeyArrivalGlue (wk : WriterKey) (k : Fin (writerKeyPathLength wk)) :
    WriterGlue :=
  if h : k.val = 0 then .entry wk
  else .seam wk ⟨k.val - 1, wkSeamBound (wkEdgeBound h)⟩

def writerKeyDepartureGlue (wk : WriterKey) (k : Fin (writerKeyPathLength wk)) :
    WriterGlue :=
  if h : k.val = (writerKeyDirections wk).length then .exit wk
  else .seam wk ⟨k.val, wkSeamBound (wkEdgeBound' h)⟩

/-! ## 5. Direction distinctness -/

private theorem pair_mem_zip_tail {α : Type*} :
    ∀ (l : List α) (k : ℕ) (hk : k + 1 < l.length),
    (l.get ⟨k, by omega⟩, l.get ⟨k + 1, hk⟩) ∈ l.zip l.tail
  | _ :: _ :: _, 0, _ => List.Mem.head _
  | _ :: b :: rest, k + 1, hk =>
      List.Mem.tail _ (pair_mem_zip_tail (b :: rest) k (by simpa using hk))

private theorem writerKeyGetZero (wk : WriterKey)
    (h : 0 < (writerKeyDirections wk).length) :
    (writerKeyDirections wk).get ⟨0, h⟩ = finalEast := by
  have hh := finalCtlWriterDirections_head (writerKeyReprCtl wk.1) wk.1.input
  cases hcons : finalCtlWriterDirections (writerKeyReprCtl wk.1) wk.1.input with
  | nil => simp [writerKeyDirections, hcons] at h
  | cons a rest => simpa [writerKeyDirections, hcons] using hh

private theorem writerKeyGetLast (wk : WriterKey)
    (h : 0 < (writerKeyDirections wk).length) :
    (writerKeyDirections wk).get
      ⟨(writerKeyDirections wk).length - 1, by omega⟩ = finalEast := by
  have hlast := finalCtlWriterDirections_getLast (writerKeyReprCtl wk.1) wk.1.input
  change (writerKeyDirections wk).getLast? = _ at hlast
  have hne : (writerKeyDirections wk) ≠ [] := by intro heq; simp [heq] at h
  rw [List.getLast?_eq_some_getLast hne] at hlast
  have heq := Option.some.inj hlast; rw [← heq]; symm
  exact List.getLast_eq_getElem hne

private theorem dir_ne_opposite (d : Tile.Geometry.Direction 3) : d ≠ d.opposite := by
  intro h; have hsign := congrArg Tile.Geometry.Direction.sign h
  simp only [Tile.Geometry.Direction.opposite_sign] at hsign
  exact absurd hsign (by cases d.sign <;> simp [Tile.Geometry.AxisSign.opposite])

theorem writerKeyDirs_ne (wk : WriterKey) (k : Fin (writerKeyPathLength wk)) :
    writerKeyArrivalDir wk k ≠ writerKeyDepartureDir wk k := by
  have hlen := writerKeyDirections_length_pos wk
  have hwkpl : writerKeyPathLength wk = (writerKeyDirections wk).length + 1 := rfl
  have hkle : k.val ≤ (writerKeyDirections wk).length := by omega
  by_cases h0 : k.val = 0
  · have hn : k.val ≠ (writerKeyDirections wk).length := by omega
    rw [show writerKeyArrivalDir wk k = finalWest from by simp [writerKeyArrivalDir, h0],
        show writerKeyDepartureDir wk k = (writerKeyDirections wk).get
          ⟨k.val, wkEdgeBound' hn⟩ from by simp [writerKeyDepartureDir, hn]]
    have hget := writerKeyGetZero wk (by omega)
    have : (⟨0, hlen⟩ : Fin _) = ⟨k.val, wkEdgeBound' hn⟩ := Fin.ext h0.symm
    rw [this] at hget; rw [hget]; decide
  · by_cases hn : k.val = (writerKeyDirections wk).length
    · rw [show writerKeyDepartureDir wk k = finalEast from by simp [writerKeyDepartureDir, hn],
          show writerKeyArrivalDir wk k =
            ((writerKeyDirections wk).get ⟨k.val - 1, wkEdgeBound h0⟩).opposite from by
            simp [writerKeyArrivalDir, h0]]
      have hget := writerKeyGetLast wk hlen
      have hbound : (writerKeyDirections wk).length - 1 < (writerKeyDirections wk).length :=
        Nat.sub_one_lt (by omega)
      have : (⟨(writerKeyDirections wk).length - 1, hbound⟩ : Fin _) =
          ⟨k.val - 1, wkEdgeBound h0⟩ :=
        Fin.ext (show (writerKeyDirections wk).length - 1 = k.val - 1 by omega)
      rw [this] at hget; rw [hget]; decide
    · rw [show writerKeyArrivalDir wk k =
            ((writerKeyDirections wk).get ⟨k.val - 1, wkEdgeBound h0⟩).opposite from by
            simp [writerKeyArrivalDir, h0],
          show writerKeyDepartureDir wk k =
            (writerKeyDirections wk).get ⟨k.val, wkEdgeBound' hn⟩ from by
            simp [writerKeyDepartureDir, hn]]
      intro heq
      have hk_pos : 0 < k.val := Nat.pos_of_ne_zero h0
      have hk_lt := wkEdgeBound' hn
      have hpair : k.val - 1 + 1 < (writerKeyDirections wk).length := by omega
      have hmem := pair_mem_zip_tail (writerKeyDirections wk) (k.val - 1) hpair
      have : (⟨k.val - 1 + 1, hpair⟩ : Fin _) = ⟨k.val, hk_lt⟩ :=
        Fin.ext (show k.val - 1 + 1 = k.val by omega)
      rw [this] at hmem
      exact writer_consecutive_ne_opposite (writerKeyReprCtl wk.1) wk.1.input hmem heq.symm

/-! ## 6. Canonical tile -/

def writerKeyPorts (wk : WriterKey) (k : Fin (writerKeyPathLength wk)) :
    SerialPorts 3 WriterGlue where
  inDir := writerKeyArrivalDir wk k
  outDir := writerKeyDepartureDir wk k
  inGlue := writerKeyArrivalGlue wk k
  outGlue := writerKeyDepartureGlue wk k
  dirs_ne := writerKeyDirs_ne wk k

def writerKeyTile (wk : WriterKey) (k : Fin (writerKeyPathLength wk)) :
    TileType 3 (GluePort WriterGlue) :=
  (writerKeyPorts wk k).tile

/-! ## 7. Twelve-case wrapper -/

def writerFinCast (ctl : PassCtl) (input : Bool)
    (k : Fin (writerPathLength ctl input)) :
    Fin (writerKeyPathLength (writerKey ctl input)) :=
  ⟨k.val, by rw [writerKeyPathLength_eq]; exact k.isLt⟩

def writerTile (ctl : PassCtl) (input : Bool)
    (k : Fin (writerPathLength ctl input)) : TileType 3 (GluePort WriterGlue) :=
  writerKeyTile (writerKey ctl input) (writerFinCast ctl input k)

/-- Nat-indexed bridge: avoids dependent Fin transport for key-equality proofs. -/
private def writerTileByNat (wk : WriterKey) (n : ℕ) :
    TileType 3 (GluePort WriterGlue) :=
  if hn : n < writerKeyPathLength wk then writerKeyTile wk ⟨n, hn⟩
  else fun _ => none

private theorem writerTile_eq_byNat (c : PassCtl) (b : Bool)
    (k : Fin (writerPathLength c b)) :
    writerTile c b k = writerTileByNat (writerKey c b) k.val := by
  simp only [writerTile, writerTileByNat, writerFinCast]
  have hlt : k.val < writerKeyPathLength (writerKey c b) := by
    rw [writerKeyPathLength_eq]; exact k.isLt
  simp only [hlt, ↓reduceDIte]

theorem writerTile_eq_of_key_eq {c c' : PassCtl} {b b' : Bool}
    (hkey : writerKey c b = writerKey c' b')
    {k : Fin (writerPathLength c b)} {k' : Fin (writerPathLength c' b')}
    (hval : k.val = k'.val) :
    writerTile c b k = writerTile c' b' k' := by
  rw [writerTile_eq_byNat, writerTile_eq_byNat, hkey, hval]

/-! ## 8. Tile set -/

def WriterRoleAll := Σ (wc : WriterCase), Fin (writerPathLength wc.ctl wc.input)
instance : DecidableEq WriterRoleAll := Sigma.instDecidableEqSigma
instance : Fintype WriterRoleAll := Sigma.instFintype

def writerTileOfRole (role : WriterRoleAll) : TileType 3 (GluePort WriterGlue) :=
  writerTile role.1.ctl role.1.input role.2

def writerTileSet : Finset (TileType 3 (GluePort WriterGlue)) :=
  Finset.univ.image writerTileOfRole

theorem mem_writerTileSet_iff (candidate : TileType 3 (GluePort WriterGlue)) :
    candidate ∈ writerTileSet ↔ ∃ role : WriterRoleAll, writerTileOfRole role = candidate := by
  simp [writerTileSet]

/-! ## 9. Input direction/glue -/

def writerInputDirection (role : WriterRoleAll) :
    Tile.Geometry.Direction 3 :=
  writerKeyArrivalDir (writerKey role.1.ctl role.1.input)
    (writerFinCast role.1.ctl role.1.input role.2)

def writerInputGlue (role : WriterRoleAll) : WriterGlue :=
  writerKeyArrivalGlue (writerKey role.1.ctl role.1.input)
    (writerFinCast role.1.ctl role.1.input role.2)

theorem writerTile_input (role : WriterRoleAll) :
    writerTileOfRole role (writerInputDirection role) =
      some (writerInputGlue role) := by
  exact SerialPorts.tile_inDir
    (writerKeyPorts _ (writerFinCast _ _ role.2))

/-! ## 10. Input inverse -/

def writerRoleOfInput (direction : Tile.Geometry.Direction 3) (glue : WriterGlue) :
    Option WriterRoleAll :=
  match glue with
  | .entry k =>
      if direction = finalWest then
        some ⟨⟨writerKeyReprCtl k.1, k.1.input⟩,
          ⟨0, by unfold writerPathLength; omega⟩⟩
      else none
  | .seam k edge =>
      let ctl := writerKeyReprCtl k.1
      let input := k.1.input
      if h : edge.val + 1 < writerPathLength ctl input then
        if direction = ((finalCtlWriterDirections ctl input).get
          ⟨edge.val, by unfold writerPathLength at h; omega⟩).opposite then
          some ⟨⟨ctl, input⟩, ⟨edge.val + 1, h⟩⟩
        else none
      else none
  | .exit _ => none

/-! ## 10b. Wrapper aliases for the source analysis API -/

def writerArrivalDir (ctl : PassCtl) (input : Bool)
    (k : Fin (writerPathLength ctl input)) : Tile.Geometry.Direction 3 :=
  writerKeyArrivalDir (writerKey ctl input) (writerFinCast ctl input k)

def writerDepartureDir (ctl : PassCtl) (input : Bool)
    (k : Fin (writerPathLength ctl input)) : Tile.Geometry.Direction 3 :=
  writerKeyDepartureDir (writerKey ctl input) (writerFinCast ctl input k)

def writerArrivalGlue (ctl : PassCtl) (input : Bool)
    (k : Fin (writerPathLength ctl input)) : WriterGlue :=
  writerKeyArrivalGlue (writerKey ctl input) (writerFinCast ctl input k)

def writerPorts (ctl : PassCtl) (input : Bool)
    (k : Fin (writerPathLength ctl input)) : SerialPorts 3 WriterGlue :=
  writerKeyPorts (writerKey ctl input) (writerFinCast ctl input k)

theorem writerDirs_ne (ctl : PassCtl) (input : Bool)
    (k : Fin (writerPathLength ctl input)) :
    writerArrivalDir ctl input k ≠ writerDepartureDir ctl input k :=
  writerKeyDirs_ne (writerKey ctl input) (writerFinCast ctl input k)

theorem writerDirections_length_pos (ctl : PassCtl) (input : Bool) :
    0 < (finalCtlWriterDirections ctl input).length := by
  have h := writerDirections_entry_bound ctl input
  omega

/-! ## 10c. Physical fiber and UniqueIncomingTile -/

private theorem dir_ne_opposite' (d : Tile.Geometry.Direction 3) : d ≠ d.opposite := by
  intro h; have hsign := congrArg Tile.Geometry.Direction.sign h
  simp only [Tile.Geometry.Direction.opposite_sign] at hsign
  exact absurd hsign (by cases d.sign <;> simp [Tile.Geometry.AxisSign.opposite])

/-- A successful lookup recovers the direction and glue of the expected role. -/
theorem lookup_input_eq
    {direction : Tile.Geometry.Direction 3} {glue : WriterGlue}
    {expected : WriterRoleAll}
    (lookup : writerRoleOfInput direction glue = some expected) :
    writerInputDirection expected = direction ∧
    writerInputGlue expected = glue := by
  rcases glue with ⟨gk⟩ | ⟨gk, gedge⟩ | ⟨gk⟩
  · simp only [writerRoleOfInput] at lookup
    split_ifs at lookup with hdir
    have := Option.some.inj lookup; subst this
    refine ⟨?_, ?_⟩
    · simp only [writerInputDirection, writerKeyArrivalDir, writerFinCast, ↓reduceDIte, hdir]
    · simp only [writerInputGlue, writerKeyArrivalGlue, writerFinCast, ↓reduceDIte]
      exact congrArg WriterGlue.entry (writerKeyReprCtl_correct gk)
  · simp only [writerRoleOfInput] at lookup
    split_ifs at lookup with hbound hdir
    have := Option.some.inj lookup; subst this
    constructor
    · -- Direction: relate through writerKeyReprCtl_correct
      have hkd : writerKeyData (writerKeyReprCtl gk.1) gk.1.input
          = gk.1 :=
        congrArg Subtype.val (writerKeyReprCtl_correct gk)
      have hlists : finalCtlWriterDirections
          (writerKeyReprCtl (writerKeyData
            (writerKeyReprCtl gk.1) gk.1.input))
          gk.1.input =
        finalCtlWriterDirections (writerKeyReprCtl gk.1)
          gk.1.input := by
        exact congrArg₂ finalCtlWriterDirections
          (congrArg writerKeyReprCtl hkd) rfl
      have hget_eq : ∀ (l₁ l₂ : List (Tile.Geometry.Direction 3))
          (n : ℕ) (h₁ : n < l₁.length) (h₂ : n < l₂.length),
          l₁ = l₂ → l₁.get ⟨n, h₁⟩ = l₂.get ⟨n, h₂⟩ := by
        intro l₁ l₂ n h₁ h₂ heq; subst heq; rfl
      change ((finalCtlWriterDirections
        (writerKeyReprCtl (writerKeyData
          (writerKeyReprCtl gk.1) gk.1.input))
        gk.1.input).get ⟨gedge.val, _⟩).opposite = direction
      have hget := hget_eq _ _ gedge.val
        (by rw [hlists]
            unfold writerPathLength at hbound; omega)
        (by unfold writerPathLength at hbound; omega)
        hlists
      rw [hget]; exact hdir.symm
    · -- Glue: relate key via writerKeyReprCtl_correct
      change writerKeyArrivalGlue _ _ = .seam gk gedge
      simp only [writerKeyArrivalGlue, writerFinCast,
        Nat.add_one_ne_zero, ↓reduceDIte,
        Nat.add_sub_cancel]
      simp only [writerKeyReprCtl_correct gk]
  · exact absurd lookup nofun

/-- Extract the WriterKey from any WriterGlue value. -/
private def WriterGlue.key : WriterGlue → WriterKey
  | .entry k => k
  | .seam k _ => k
  | .exit k => k

/-- Every nonblank face of a writer tile carries the case key. -/
private theorem writerTile_glue_key (ctl : PassCtl) (input : Bool)
    (k : Fin (writerPathLength ctl input)) (d : Tile.Geometry.Direction 3)
    {g : WriterGlue} (face : writerTile ctl input k d = some g) :
    g.key = writerKey ctl input := by
  change (writerKeyPorts (writerKey ctl input) (writerFinCast ctl input k)).tile d = _ at face
  unfold SerialPorts.tile at face
  split_ifs at face with hin hout
  · subst hin; have := Option.some.inj face; subst this
    change (writerKeyArrivalGlue (writerKey ctl input)
      (writerFinCast ctl input k)).key = writerKey ctl input
    unfold WriterGlue.key writerKeyArrivalGlue writerFinCast
    split_ifs <;> rfl
  · subst hout; have := Option.some.inj face; subst this
    change (writerKeyDepartureGlue (writerKey ctl input)
      (writerFinCast ctl input k)).key = writerKey ctl input
    unfold WriterGlue.key writerKeyDepartureGlue writerFinCast
    split_ifs <;> rfl

/-- The entry glue never appears as a departure glue. -/
private theorem writerKeyDepartureGlue_ne_entry (wk : WriterKey)
    (k : Fin (writerKeyPathLength wk)) (k' : WriterKey) :
    writerKeyDepartureGlue wk k ≠ .entry k' := by
  simp only [writerKeyDepartureGlue]
  split_ifs <;> exact nofun

-- departure-seam case normalises two ~130-element direction lists
/-- A successful input lookup names a role whose physical tile matches. -/
theorem writerRoleOfInput_sound
    {direction : Tile.Geometry.Direction 3} {glue : WriterGlue}
    {role expected : WriterRoleAll}
    (lookup : writerRoleOfInput direction glue = some expected)
    (face : writerTileOfRole role direction = some glue) :
    writerTileOfRole role = writerTileOfRole expected := by
  -- Extract key and index from face, then writerTile_eq_of_key_eq
  obtain ⟨⟨ctl, input⟩, kidx⟩ := role
  -- The glue's key equals the role's key
  have hgkey := writerTile_glue_key ctl input kidx direction face
  -- Determine the expected role's key and index from the lookup
  rcases glue with ⟨gk⟩ | ⟨gk, gedge⟩ | ⟨gk⟩
  · -- Entry glue: role must be at index 0 with key gk
    have hkey : writerKey ctl input = gk := hgkey.symm
    have hidx : kidx.val = 0 := by
      change (writerKeyPorts _ _).tile direction = _ at face
      unfold SerialPorts.tile at face
      split_ifs at face with hin hout
      · subst hin; have heq := Option.some.inj face
        simp only [writerKeyPorts, writerKeyArrivalGlue] at heq
        split_ifs at heq with h0
        · simpa [writerFinCast] using h0
      · subst hout; have heq := Option.some.inj face
        exact absurd heq (writerKeyDepartureGlue_ne_entry _ _ _)
    simp only [writerRoleOfInput] at lookup
    split_ifs at lookup with hdir
    have hexp := Option.some.inj lookup; subst hexp
    exact writerTile_eq_of_key_eq (by rw [hkey, writerKeyReprCtl_correct]) hidx
  · -- Seam glue: role must be at index gedge+1 with key gk
    have hkey : writerKey ctl input = gk := hgkey.symm
    have hidx : kidx.val = gedge.val + 1 := by
      change (writerKeyPorts _ _).tile direction = _ at face
      unfold SerialPorts.tile at face
      split_ifs at face with hin hout
      · -- Arrival face
        subst hin; have heq := Option.some.inj face
        simp only [writerKeyPorts, writerKeyArrivalGlue, writerFinCast] at heq
        by_cases h0 : kidx.val = 0
        · simp only [h0, ↓reduceDIte] at heq; exact WriterGlue.noConfusion heq
        · simp only [h0, ↓reduceDIte] at heq
          -- heq : .seam (writerKey ctl input) ⟨kidx-1, pf⟩ = .seam gk gedge
          -- Both keys equal by hkey; extract Fin.val equality
          have hk1 := congrArg (fun g => match g with | .seam _ e => e.val | _ => 0) heq
          simp only at hk1
          omega
      · -- Departure face
        subst hout; have heq := Option.some.inj face
        simp only [writerKeyPorts, writerKeyDepartureGlue, writerFinCast] at heq
        by_cases hn : kidx.val = (writerKeyDirections (writerKey ctl input)).length
        · simp only [hn, ↓reduceDIte] at heq; exact WriterGlue.noConfusion heq
        · simp only [hn, ↓reduceDIte] at heq
          have hge : kidx.val = gedge.val := by
            have hk1 := congrArg (fun g => match g with | .seam _ e => e.val | _ => 0) heq
            simp only at hk1
            omega
          -- But lookup requires dirs[gedge].opposite as direction, which equals dirs[kidx].opposite
          -- The actual direction is dirs[kidx] (departure), not dirs[kidx].opposite (arrival)
          -- So dirs[kidx] = dirs[kidx].opposite — contradiction
          simp only [writerRoleOfInput] at lookup
          split_ifs at lookup with hbound hdir
          · exfalso
            -- hdir: (outDir) = dirs_repr[gedge].opposite.
            -- outDir = dirs[kidx] and kidx = gedge, lists equal → dir = dir.opposite.
            -- Avoid rewriting inside List.get: instead relate through a shared variable.
            set the_list := finalCtlWriterDirections
              (writerKeyReprCtl gk.1) gk.1.input
              with hlist_def
            have hle : gedge.val < the_list.length := by
              have : writerPathLength (writerKeyReprCtl gk.1) gk.1.input =
                  the_list.length + 1 := rfl
              omega
            set the_dir := the_list.get ⟨gedge.val, hle⟩ with hdir_def
            -- hdir: outDir = the_dir.opposite
            -- Need: outDir = the_dir
            -- outDir = (writerKeyDirections (writerKey ctl input))[kidx]
            --        = (finalCtlWriterDirections ctl input)[kidx]
            --        = the_list[kidx]  (since lists equal)
            --        = the_list[gedge] (since kidx = gedge)
            --        = the_dir
            have hlists : finalCtlWriterDirections ctl input = the_list :=
              writerDirections_eq_of_key_eq ctl _ input _
                (hkey.trans (writerKeyReprCtl_correct gk).symm)
            have hklenKey : kidx.val < (writerKeyDirections (writerKey ctl input)).length :=
              wkEdgeBound' (wk := writerKey ctl input) (k := writerFinCast ctl input kidx) hn
            have hlists' : writerKeyDirections (writerKey ctl input) = the_list := by
              rw [writerKeyDirections_eq]; exact hlists
            have houtDir : (writerKeyPorts (writerKey ctl input)
                (writerFinCast ctl input kidx)).outDir =
                (writerKeyDirections (writerKey ctl input)).get ⟨kidx.val, hklenKey⟩ := by
              simp [writerKeyPorts, writerKeyDepartureDir, writerFinCast, hn]
            have hrel : (writerKeyDirections (writerKey ctl input)).get ⟨kidx.val, hklenKey⟩ =
                the_dir := by
              have : ∀ (l₁ l₂ : List (Tile.Geometry.Direction 3)) (i j : ℕ)
                  (h₁ : i < l₁.length) (h₂ : j < l₂.length), l₁ = l₂ → i = j →
                  l₁.get ⟨i, h₁⟩ = l₂.get ⟨j, h₂⟩ := by
                intros; subst_vars; rfl
              exact this _ _ _ _ hklenKey hle hlists' hge
            exact dir_ne_opposite the_dir
              ((houtDir.symm.trans hdir).symm ▸ hrel ▸ rfl)
    simp only [writerRoleOfInput] at lookup
    split_ifs at lookup with hbound hdir
    have hexp := Option.some.inj lookup; subst hexp
    exact writerTile_eq_of_key_eq (by rw [hkey, writerKeyReprCtl_correct]) hidx
  · -- Exit glue: lookup returns none
    exact absurd lookup nofun

/-- Physical fiber: a matching face implies physical tile equality. -/
theorem writer_input_fiber_iff
    {direction : Tile.Geometry.Direction 3} {glue : WriterGlue}
    {expected role : WriterRoleAll}
    (lookup : writerRoleOfInput direction glue = some expected) :
    writerTileOfRole role direction = some glue →
      writerTileOfRole role = writerTileOfRole expected :=
  writerRoleOfInput_sound lookup

/-- Positive interaction identifies the unique physical tile. -/
theorem writer_positive_input_iff
    {direction : Tile.Geometry.Direction 3} {glue : WriterGlue}
    {expected : WriterRoleAll}
    (lookup : writerRoleOfInput direction glue = some expected)
    {candidate : TileType 3 (GluePort WriterGlue)}
    (membership : candidate ∈ writerTileSet) :
    0 < writerPhysics.interactionLaw.strength
        (candidate direction) (some glue) ↔
      candidate = writerTileOfRole expected := by
  change 0 < writerPhysics.bond (candidate direction) (some glue) ↔ _
  constructor
  · intro positive
    rcases (writerPhysics.bond_pos_iff _ _).mp positive with ⟨label, candFace, glueEq, _⟩
    have label_eq := (Option.some.inj glueEq).symm; subst label_eq
    rcases (mem_writerTileSet_iff candidate).mp membership with ⟨role, rfl⟩
    exact writerRoleOfInput_sound lookup candFace
  · intro eq; subst eq
    have ⟨hdir, hglue⟩ := lookup_input_eq lookup
    apply (writerPhysics.bond_pos_iff _ _).mpr
    refine ⟨glue, ?_, rfl, by simp [writerPhysics]⟩
    rw [← hdir, ← hglue]
    exact writerTile_input expected

/-- UniqueIncomingTile for the writer component. -/
theorem writer_uniqueIncomingTile
    (system : System 3 WriterGlue)
    (tileSet_eq : system.tileSet = writerTileSet)
    (physics_eq : system.glue = writerPhysics)
    {direction : Tile.Geometry.Direction 3} {glue : WriterGlue}
    {expected : WriterRoleAll}
    (lookup : writerRoleOfInput direction glue = some expected) :
    UniqueIncomingTile system direction (some glue)
      (writerTileOfRole expected) := by
  constructor
  · rw [tileSet_eq]
    exact (mem_writerTileSet_iff _).mpr ⟨expected, rfl⟩
  · intro candidate membership
    rw [tileSet_eq] at membership
    rw [physics_eq]
    exact writer_positive_input_iff lookup membership

/-! ## 11. Schedule, bonds, selectors -/

def writerDepartureGlue (ctl : PassCtl) (input : Bool)
    (k : Fin (writerPathLength ctl input)) : WriterGlue :=
  writerKeyDepartureGlue (writerKey ctl input) (writerFinCast ctl input k)

private theorem writerPathBound (ctl : PassCtl) (plane : ℤ) (column : ℕ)
    (input : Bool) (k : Fin (writerPathLength ctl input)) :
    k.val < (finalCtlWriterPath ctl plane column input).length := by
  have hlen : (finalCtlWriterPath ctl plane column input).length =
      writerPathLength ctl input := by
    simp only [finalCtlWriterPath, finalOwnedWriterPath, List.length_map]
    exact writerPathLength_eq_cells ctl input
  rw [hlen]; exact k.isLt

def writerPlacement (ctl : PassCtl) (plane : ℤ) (column : ℕ) (input : Bool) :
    List (Tile.Geometry.Position 3 × TileType 3 (GluePort WriterGlue)) :=
  List.ofFn fun (k : Fin (writerPathLength ctl input)) =>
    ((finalCtlWriterPath ctl plane column input).get
      ⟨k, writerPathBound ctl plane column input k⟩,
     writerTile ctl input k)

theorem writerPlacement_length (ctl : PassCtl) (plane : ℤ) (column : ℕ)
    (input : Bool) :
    (writerPlacement ctl plane column input).length =
      writerPathLength ctl input := by
  simp [writerPlacement]

theorem writerPlacement_snd (ctl : PassCtl) (plane : ℤ) (column : ℕ)
    (input : Bool) (k : Fin (writerPathLength ctl input)) :
    ((writerPlacement ctl plane column input).get
      ⟨k, by rw [writerPlacement_length]; exact k.isLt⟩).2 =
    writerTile ctl input k := by
  simp [writerPlacement]

theorem writerTile_outFace (ctl : PassCtl) (input : Bool)
    (k : Fin (writerPathLength ctl input))
    (hk : k.val < (finalCtlWriterDirections ctl input).length) :
    writerTile ctl input k
      ((finalCtlWriterDirections ctl input).get ⟨k, hk⟩) =
    some (writerDepartureGlue ctl input k) := by
  change (writerKeyPorts _ _).tile _ = _
  have hdir : (writerKeyPorts (writerKey ctl input)
      (writerFinCast ctl input k)).outDir =
      (finalCtlWriterDirections ctl input).get ⟨k, hk⟩ := by
    simp only [writerKeyPorts, writerKeyDepartureDir,
      writerFinCast]
    simp [writerKeyDirections_eq,
      show ¬(k.val =
        (finalCtlWriterDirections ctl input).length)
        from by omega]
  rw [← hdir]
  exact SerialPorts.tile_outDir _

theorem writerSeamMatch (ctl : PassCtl) (input : Bool)
    (k : Fin (writerPathLength ctl input))
    (hk : k.val < (finalCtlWriterDirections ctl input).length)
    (hsucc : k.val + 1 < writerPathLength ctl input) :
    writerKeyArrivalGlue (writerKey ctl input)
      (writerFinCast ctl input ⟨k.val + 1, hsucc⟩) =
      writerDepartureGlue ctl input k := by
  simp only [writerKeyArrivalGlue, writerKeyDepartureGlue, writerDepartureGlue,
    writerFinCast, writerKeyDirections_eq,
    show ¬(k.val + 1 = 0) by omega,
    show ¬(k.val = (finalCtlWriterDirections ctl input).length) by omega,
    ↓reduceDIte, show k.val + 1 - 1 = k.val by omega]

theorem writerTile_inFace (ctl : PassCtl) (input : Bool)
    (k : Fin (writerPathLength ctl input))
    (hk : k.val < (finalCtlWriterDirections ctl input).length)
    (hsucc : k.val + 1 < writerPathLength ctl input) :
    writerTile ctl input ⟨k.val + 1, hsucc⟩
      ((finalCtlWriterDirections ctl input).get ⟨k, hk⟩).opposite =
    some (writerDepartureGlue ctl input k) := by
  change (writerKeyPorts _ _).tile _ = _
  have hdir : (writerKeyPorts (writerKey ctl input)
      (writerFinCast ctl input ⟨k.val + 1, hsucc⟩)).inDir =
      ((finalCtlWriterDirections ctl input).get
        ⟨k, hk⟩).opposite := by
    simp only [writerKeyPorts, writerKeyArrivalDir,
      writerFinCast]
    simp [writerKeyDirections_eq,
      show k.val + 1 - 1 = k.val from by omega]
  rw [← hdir, SerialPorts.tile_inDir, writerKeyPorts,
    writerSeamMatch ctl input k hk hsucc]

theorem writerPlacement_positive_bond (ctl : PassCtl) (input : Bool)
    (k : Fin (writerPathLength ctl input))
    (hk : k.val < (finalCtlWriterDirections ctl input).length)
    (hsucc : k.val + 1 < writerPathLength ctl input) :
    0 < bondStrength writerPhysics.interactionLaw
      (writerTile ctl input k)
      (writerTile ctl input ⟨k.val + 1, hsucc⟩)
      ((finalCtlWriterDirections ctl input).get ⟨k, hk⟩) := by
  rw [bondStrength]
  change 0 < writerPhysics.bond
    (writerTile ctl input k _) (writerTile ctl input ⟨k.val + 1, hsucc⟩ _)
  rw [writerTile_outFace ctl input k hk, writerTile_inFace ctl input k hk hsucc]
  simp [writerPhysics, GluePhysics.bond]

theorem receiptSelector_schedule_ownership
    (ctl : PassCtl) (plane : ℤ) (column : ℕ) (input : Bool) :
    ∃ (k : Fin (writerPathLength ctl input)),
      (finalCtlWriterPath ctl plane column input).get
        ⟨k, writerPathBound ctl plane column input k⟩ =
        finalPt (20 * (column : ℤ) + 3) (plane + 6) (-1) ∧
      writerTile ctl input k ∈ writerTileSet := by
  have hmem := finalReceiptSelectorCell_mem_ownedWriter
    (FinalTailMode.ofPassCtl ctl) plane column input (writtenBit ctl input)
  rw [finalOwnedWriterPath, List.mem_map] at hmem
  obtain ⟨localCell, hmemLocal, hplace⟩ := hmem
  rw [List.mem_iff_get] at hmemLocal
  obtain ⟨⟨idx, hidx⟩, hget⟩ := hmemLocal
  have hidx' : idx < writerPathLength ctl input := by
    rw [← writerPathLength_eq_cells]; exact hidx
  refine ⟨⟨idx, hidx'⟩, ?_, ?_⟩
  · have hmap : (finalCtlWriterPath ctl plane column input).get
        ⟨idx, writerPathBound ctl plane column input ⟨idx, hidx'⟩⟩ =
        finalPlaceWriterCell plane column localCell := by
      simpa only [finalCtlWriterPath, finalOwnedWriterPath,
        List.get_eq_getElem, List.getElem_map] using
        congrArg (finalPlaceWriterCell plane column) hget
    rw [hmap]; exact hplace
  · exact (mem_writerTileSet_iff _).mpr ⟨⟨⟨ctl, input⟩, ⟨idx, hidx'⟩⟩, rfl⟩

theorem sparseTailSelector_schedule_ownership
    (ctl : PassCtl) (plane : ℤ) (column : ℕ) (input : Bool) :
    ∃ (k : Fin (writerPathLength ctl input)),
      (finalCtlWriterPath ctl plane column input).get
        ⟨k, writerPathBound ctl plane column input k⟩ =
        finalSparseTailTurnSelectorCell
          (FinalTailMode.ofPassCtl ctl).next (plane + 7) column ∧
      writerTile ctl input k ∈ writerTileSet := by
  have hmem := finalSparseTailTurnSelectorCell_mem_ownedWriter
    (FinalTailMode.ofPassCtl ctl) plane column input (writtenBit ctl input)
  rw [finalOwnedWriterPath, List.mem_map] at hmem
  obtain ⟨localCell, hmemLocal, hplace⟩ := hmem
  rw [List.mem_iff_get] at hmemLocal
  obtain ⟨⟨idx, hidx⟩, hget⟩ := hmemLocal
  have hidx' : idx < writerPathLength ctl input := by
    rw [← writerPathLength_eq_cells]; exact hidx
  refine ⟨⟨idx, hidx'⟩, ?_, ?_⟩
  · have hmap : (finalCtlWriterPath ctl plane column input).get
        ⟨idx, writerPathBound ctl plane column input ⟨idx, hidx'⟩⟩ =
        finalPlaceWriterCell plane column localCell := by
      simpa only [finalCtlWriterPath, finalOwnedWriterPath,
        List.get_eq_getElem, List.getElem_map] using
        congrArg (finalPlaceWriterCell plane column) hget
    rw [hmap]; exact hplace
  · exact (mem_writerTileSet_iff _).mpr ⟨⟨⟨ctl, input⟩, ⟨idx, hidx'⟩⟩, rfl⟩

/-! ## 12. Alias regressions -/

example : writerTile (.scan false) true
    ⟨0, by unfold writerPathLength; omega⟩ =
    writerTile (.scan true) true
    ⟨0, by unfold writerPathLength; omega⟩ :=
  writerTile_eq_of_key_eq (by decide) rfl

example : writerTile (.dec false false) true
    ⟨0, by unfold writerPathLength; omega⟩ =
    writerTile (.dec false true) true
    ⟨0, by unfold writerPathLength; omega⟩ :=
  writerTile_eq_of_key_eq (by decide) rfl

example : writerTile (.dec true false) false
    ⟨0, by unfold writerPathLength; omega⟩ =
    writerTile (.dec true true) false
    ⟨0, by unfold writerPathLength; omega⟩ :=
  writerTile_eq_of_key_eq (by decide) rfl

example : writerTile (.scan false) true ⟨5, five_lt_writerPathLength (.scan false) true⟩ =
    writerTile (.scan true) true ⟨5, five_lt_writerPathLength (.scan true) true⟩ :=
  writerTile_eq_of_key_eq (by decide) rfl

example : writerTile (.dec false false) true ⟨5, five_lt_writerPathLength (.dec false false) true⟩ =
    writerTile (.dec false true) true ⟨5, five_lt_writerPathLength (.dec false true) true⟩ :=
  writerTile_eq_of_key_eq (by decide) rfl

example : writerTile (.dec true false) false ⟨5, five_lt_writerPathLength (.dec true false) false⟩ =
    writerTile (.dec true true) false ⟨5, five_lt_writerPathLength (.dec true true) false⟩ :=
  writerTile_eq_of_key_eq (by decide) rfl

example : writerTile (.scan false) false
    ⟨0, by unfold writerPathLength; omega⟩ ≠
    writerTile (.scan true) false
    ⟨0, by unfold writerPathLength; omega⟩ := by
  simp only [writerTile, writerKeyTile, writerKeyPorts, writerFinCast,
    writerKeyArrivalGlue, writerKeyArrivalDir, ↓reduceDIte]
  intro heq; have := congrFun heq finalWest
  simp only [SerialPorts.tile] at this
  exact absurd this (by decide)

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
