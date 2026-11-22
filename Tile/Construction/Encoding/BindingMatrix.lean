/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.CanonicalBinding
import Tile.Gadgets.Primitives.CounterProbe.Binary

/-!
# Executable target binding-matrix encoding

This file gives a certified semantic repair of the malformed pseudocode in
Figure 13 of the long version of
Meunier--Patitz--Summers--Theyssier--Winslow--Woods (Section 4.2.1 starts on
printed p. 27, while Figure 13 is on printed p. 28; repository erratum P9).
The surrounding prose determines the intended data: for every target tile,
every planar face, and every candidate neighbour, the stream contains exactly
one of three markers immediately before the candidate id.  `noBind` means the
two faces do not bind, `binds` means that they bind and a later binding
candidate remains, and `finalBind` marks the largest binding candidate id.

The repair below is deliberately a first-order, executable *normalized*
codec.  It derives the binding relation from
`CanonicalTargetCode.gluePhysics`, serializes tile ids as fixed-width binary
words, and parses the resulting framed token stream without defaults.  Its
per-entry frames repeat the owner and direction so that every record can be
checked independently; this normalized grammar is not token-for-token the
grouped Figure-13 layout.  The source-layout codec and the theorem connecting
both representations live in `Tile.Construction.Encoding.SourceLayout`.  Missing or repeated
markers, malformed frames, short bit words, and out-of-range ids are rejected.

This is only the target-data layer of Section 4.  It does not claim that a tile
assembly physically prints, reads, or simulates this stream; those dynamic and
compiler obligations belong to later modules.
-/

namespace Tile.Construction.Encoding.BindingMatrix

open ATAM
open Simulation

/-! ## 1. Semantic rows and their three markers -/

/-- The three Figure-13 marker meanings. -/
inductive Marker where
  | noBind
  | binds
  | finalBind
  deriving DecidableEq, Repr

/-- A binding candidate of larger id remains in the same semantic row.  The
bounded `Finset.range` makes this proposition decidable and executable. -/
def HasLaterBinder (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (candidate : ℕ) : Prop :=
  ∃ later ∈ Finset.range code.tiles.length,
    candidate < later ∧ PositivelyBinds code owner slot later

/-- The bounded later-binder search is decidable and executable. -/
instance (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (candidate : ℕ) :
    Decidable (HasLaterBinder code owner slot candidate) := by
  unfold HasLaterBinder
  exact inferInstance

/-- The repaired Figure-13 marker function.  Its nested tests implement the
prose's exclusive priority: nonbinding, nonfinal binding, final binding. -/
def markerAt (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (candidate : ℕ) : Marker :=
  if PositivelyBinds code owner slot candidate then
    if HasLaterBinder code owner slot candidate then .binds else .finalBind
  else .noBind

/-- One semantic matrix entry, before any byte- or tile-level realization. -/
structure Entry where
  /-- Index of the tile whose oriented face owns this matrix row. -/
  owner : ℕ
  /-- Cardinal direction of the owner's encoded face. -/
  direction : DirectionSlot
  /-- Index of the candidate tile tested against the owner face. -/
  candidate : ℕ
  /-- Repaired marker determined by the binding relation and candidate order. -/
  marker : Marker
  deriving DecidableEq, Repr

/-- The repaired semantic table in owner-major, direction-major,
candidate-major order. -/
def semanticTable (code : CanonicalTargetCode 2) : List Entry :=
  (List.range code.tiles.length).flatMap fun owner =>
    directionSlots.flatMap fun direction =>
      (List.range code.tiles.length).map fun candidate =>
        ⟨owner, direction, candidate,
          markerAt code owner direction candidate⟩

/-- A marker is `noBind` exactly when the corresponding faces fail to bind. -/
theorem markerAt_eq_noBind_iff (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (candidate : ℕ) :
    markerAt code owner slot candidate = .noBind ↔
      ¬ PositivelyBinds code owner slot candidate := by
  by_cases hbind : PositivelyBinds code owner slot candidate
  · simp only [markerAt, hbind, if_true]
    split <;> simp
  · simp [markerAt, hbind]

/-- A marker is the nonfinal binding marker exactly when the current candidate
binds and some larger binding candidate remains. -/
theorem markerAt_eq_binds_iff (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (candidate : ℕ) :
    markerAt code owner slot candidate = .binds ↔
      PositivelyBinds code owner slot candidate ∧
        HasLaterBinder code owner slot candidate := by
  by_cases hbind : PositivelyBinds code owner slot candidate
  · by_cases hlater : HasLaterBinder code owner slot candidate <;>
      simp [markerAt, hbind, hlater]
  · simp [markerAt, hbind]

/-- The final marker characterizes the largest-index binding candidate: the
current candidate binds and every larger in-range candidate does not. -/
theorem markerAt_eq_finalBind_iff (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (candidate : ℕ) :
    markerAt code owner slot candidate = .finalBind ↔
      PositivelyBinds code owner slot candidate ∧
      ∀ later, candidate < later → later < code.tiles.length →
        ¬ PositivelyBinds code owner slot later := by
  simp only [markerAt]
  by_cases hbind : PositivelyBinds code owner slot candidate
  · rw [if_pos hbind]
    by_cases hlater : HasLaterBinder code owner slot candidate
    · rw [if_pos hlater]
      constructor
      · intro h
        cases h
      · rintro ⟨_, hnone⟩
        rcases hlater with ⟨later, hlaterRange, hgt, hpositive⟩
        exact False.elim
          ((hnone later hgt (Finset.mem_range.mp hlaterRange)) hpositive)
    · rw [if_neg hlater]
      constructor
      · intro _
        refine ⟨hbind, ?_⟩
        intro later hgt hlt hpositive
        exact hlater ⟨later, Finset.mem_range.mpr hlt, hgt, hpositive⟩
      · intro _
        rfl
  · rw [if_neg hbind]
    constructor
    · intro h
      exact False.elim (Marker.noConfusion h)
    · rintro ⟨hpositive, _⟩
      exact False.elim (hbind hpositive)

/-- If a semantic row has no positive binder, every entry in that row carries
`noBind`; in particular the codec never invents a final marker for an empty
binding set. -/
theorem markerAt_eq_noBind_of_no_binder (code : CanonicalTargetCode 2)
    (owner : ℕ) (slot : DirectionSlot)
    (hnone : ∀ candidate, candidate < code.tiles.length →
      ¬ PositivelyBinds code owner slot candidate)
    {candidate : ℕ} (hcandidate : candidate < code.tiles.length) :
    markerAt code owner slot candidate = .noBind := by
  exact (markerAt_eq_noBind_iff code owner slot candidate).2
    (hnone candidate hcandidate)

/-- Every owner/direction/candidate triple receives one and only one marker.
The content of that unique marker is characterized by the three preceding
theorems. -/
theorem exists_unique_markerAt (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (candidate : ℕ) :
    ∃! marker, markerAt code owner slot candidate = marker := by
  refine ⟨markerAt code owner slot candidate, rfl, ?_⟩
  intro marker hmarker
  exact hmarker.symm

/-! ## 2. First-order token grammar and fixed-width ids -/

/-- Tokens of the repaired stream grammar.  A canonical entry is
`entryOpen`, owner bits, one direction token, exactly one marker token,
candidate bits, `entryClose`; the whole list is enclosed by table markers. -/
inductive Token where
  | tableOpen
  | entryOpen
  | invalid
  | bit (value : Bool)
  | direction (slot : DirectionSlot)
  | marker (value : Marker)
  | entryClose
  | tableClose
  deriving DecidableEq, Repr

/-- Figure 13's width for a candidate tile id: `⌈log₂ |T|⌉`.  A
singleton inventory legitimately needs zero candidate bits because `0` is the
only possible candidate id. -/
def candidateIdWidth (tileCount : ℕ) : ℕ := Nat.clog 2 tileCount

/-- Figure 13 prints an owner tile id in one more bit than a candidate id. -/
def ownerIdWidth (tileCount : ℕ) : ℕ := candidateIdWidth tileCount + 1

/-- Serialize one natural as a little-endian fixed-width sequence of bit
tokens, reusing the certified binary arithmetic kernel. -/
def encodeId (width value : ℕ) : List Token :=
  (Gadgets.CounterProbe.Binary.encode width value).map .bit

/-- Serialize one semantic entry after checking both natural-number ids.

An out-of-range entry emits the dedicated `invalid` token before any
fixed-width encoding takes place.  Hence high bits can never be truncated to
an accepted in-range entry.  For an in-range entry the marker token occurs
immediately before the candidate id and is the only marker token in the
block. -/
def encodeEntry (tileCount : ℕ) (entry : Entry) : List Token :=
  if entry.owner < tileCount ∧ entry.candidate < tileCount then
    .entryOpen ::
      encodeId (ownerIdWidth tileCount) entry.owner ++
      .direction entry.direction :: .marker entry.marker ::
        encodeId (candidateIdWidth tileCount) entry.candidate ++ [.entryClose]
  else
    [.invalid]

/-- The dedicated invalid record is emitted exactly when at least one id is
outside the declared inventory.  In particular no overflowing natural reaches
the truncating fixed-width binary encoder. -/
theorem encodeEntry_eq_invalid_iff (tileCount : ℕ) (entry : Entry) :
    encodeEntry tileCount entry = [.invalid] ↔
      ¬ (entry.owner < tileCount ∧ entry.candidate < tileCount) := by
  by_cases hbounds :
      entry.owner < tileCount ∧ entry.candidate < tileCount <;>
    simp [encodeEntry, hbounds]

/-- Serialize a whole semantic table with explicit opening and closing
frames. -/
def encode (code : CanonicalTargetCode 2) : List Token :=
  .tableOpen ::
    (semanticTable code).flatMap (encodeEntry code.tiles.length) ++
    [.tableClose]

/-! ## 3. Total strict parser -/

/-- Read exactly `width` bit tokens.  A short word or any non-bit token in the
word position is rejected without consuming a default value. -/
def readBits : ℕ → List Token → Option (List Bool × List Token)
  | 0, tokens => some ([], tokens)
  | width + 1, .bit value :: tokens =>
      match readBits width tokens with
      | none => none
      | some (bits, rest) => some (value :: bits, rest)
  | _ + 1, _ => none

/-- Parse one entry block at Figure 13's two prescribed widths.  Both ids must
be in range; no modulo reduction or blank-tile default is accepted. -/
def parseEntry (tileCount : ℕ) (tokens : List Token) :
    Option (Entry × List Token) :=
  match tokens with
  | .entryOpen :: rest =>
      match readBits (ownerIdWidth tileCount) rest with
      | none => none
      | some (ownerBits, .direction direction :: .marker marker :: rest) =>
          match readBits (candidateIdWidth tileCount) rest with
          | some (candidateBits, .entryClose :: tail) =>
              let owner := Gadgets.CounterProbe.Binary.value ownerBits
              let candidate := Gadgets.CounterProbe.Binary.value candidateBits
              if owner < tileCount ∧ candidate < tileCount then
                some (⟨owner, direction, candidate, marker⟩, tail)
              else none
          | _ => none
      | _ => none
  | _ => none

/-- Parse exactly `count` consecutive entry blocks, returning the unconsumed
suffix.  This recursion is structural in the expected table length. -/
def parseEntries (tileCount : ℕ) :
    ℕ → List Token → Option (List Entry × List Token)
  | 0, tokens => some ([], tokens)
  | count + 1, tokens =>
      match parseEntry tileCount tokens with
      | none => none
      | some (entry, rest) =>
          match parseEntries tileCount count rest with
          | none => none
          | some (entries, tail) => some (entry :: entries, tail)

/-- Strict syntactic parsing.  It checks the outer frame, parses exactly the
canonical table length, requires a unique final close token, and rejects all
trailing input. -/
def parseSyntax (code : CanonicalTargetCode 2) (tokens : List Token) :
    Option (List Entry) :=
  match tokens with
  | .tableOpen :: rest =>
      match parseEntries code.tiles.length (semanticTable code).length rest with
      | some (entries, [.tableClose]) => some entries
      | _ => none
  | _ => none

/-- The public parser additionally validates every marker against the actual
glue physics by comparing the parsed table with `semanticTable`.  Thus a
syntactically valid stream with a false binding marker is rejected. -/
def parse (code : CanonicalTargetCode 2) (tokens : List Token) :
    Option (List Entry) :=
  match parseSyntax code tokens with
  | none => none
  | some entries =>
      if entries = semanticTable code then some entries else none

/-! ## 4. Codec correctness -/

/-- Reading a canonical fixed-width id consumes exactly that word and returns
its original bit list, leaving an arbitrary suffix untouched. -/
theorem readBits_encodeId_append (width value : ℕ) (suffix : List Token) :
    readBits width (encodeId width value ++ suffix) =
      some (Gadgets.CounterProbe.Binary.encode width value, suffix) := by
  induction width generalizing value suffix with
  | zero => rfl
  | succ width ih =>
      rw [show encodeId (width + 1) value =
          .bit value.bodd :: encodeId width value.div2 by rfl]
      simp only [List.cons_append, readBits]
      rw [ih]
      rfl

/-- Reading a literal Boolean word consumes exactly its mapped bit tokens.
This lemma supports rejection of arbitrary, not necessarily encoder-produced,
out-of-range id words. -/
theorem readBits_map_bit_append (bits : List Bool) (suffix : List Token) :
    readBits bits.length (bits.map .bit ++ suffix) = some (bits, suffix) := by
  induction bits generalizing suffix with
  | nil => rfl
  | cons bit bits ih =>
      simp only [List.length_cons, List.map_cons, List.cons_append, readBits]
      rw [ih]

/-- Every in-range candidate id fits in Figure 13's ceiling-logarithmic
candidate width, including the zero-bit singleton case. -/
theorem id_lt_two_pow_candidateIdWidth {tileCount id : ℕ}
    (hid : id < tileCount) :
    id < 2 ^ candidateIdWidth tileCount := by
  have hcount : tileCount ≤ 2 ^ candidateIdWidth tileCount := by
    exact (Nat.clog_le_iff_le_pow (b := 2) (by omega)).mp le_rfl
  exact lt_of_lt_of_le hid hcount

/-- Every in-range owner id also fits in the one-bit-longer owner field. -/
theorem id_lt_two_pow_ownerIdWidth {tileCount id : ℕ}
    (hid : id < tileCount) :
    id < 2 ^ ownerIdWidth tileCount := by
  have hcandidate := id_lt_two_pow_candidateIdWidth hid
  have hpositive : 0 < 2 ^ candidateIdWidth tileCount := by positivity
  simp only [ownerIdWidth, pow_succ]
  omega

/-- The inventory size itself fits in the one-bit-longer owner field.  This
creates a representable boundary value used by the out-of-range parser test. -/
theorem tileCount_lt_two_pow_ownerIdWidth (tileCount : ℕ) :
    tileCount < 2 ^ ownerIdWidth tileCount := by
  have hcount : tileCount ≤ 2 ^ candidateIdWidth tileCount := by
    exact (Nat.clog_le_iff_le_pow (b := 2) (by omega)).mp le_rfl
  have hpositive : 0 < 2 ^ candidateIdWidth tileCount := by positivity
  simp only [ownerIdWidth, pow_succ]
  omega

/-- Parsing a canonically encoded in-range entry recovers that entry and
leaves the supplied suffix untouched. -/
theorem parseEntry_encodeEntry_append {tileCount : ℕ} (entry : Entry)
    (howner : entry.owner < tileCount)
    (hcandidate : entry.candidate < tileCount) (suffix : List Token) :
    parseEntry tileCount (encodeEntry tileCount entry ++ suffix) =
      some (entry, suffix) := by
  have hownerValue : Gadgets.CounterProbe.Binary.value
      (Gadgets.CounterProbe.Binary.encode (ownerIdWidth tileCount) entry.owner) =
        entry.owner := by
    apply Gadgets.CounterProbe.Binary.value_encode
    exact id_lt_two_pow_ownerIdWidth howner
  have hcandidateValue : Gadgets.CounterProbe.Binary.value
      (Gadgets.CounterProbe.Binary.encode (candidateIdWidth tileCount)
        entry.candidate) = entry.candidate := by
    apply Gadgets.CounterProbe.Binary.value_encode
    exact id_lt_two_pow_candidateIdWidth hcandidate
  simp [encodeEntry, parseEntry, readBits_encodeId_append, hownerValue,
    hcandidateValue, howner, hcandidate]

/-- Encoding an out-of-range entry is fail-closed: the strict entry parser
rejects it before reading any supplied suffix. -/
theorem parseEntry_encodeEntry_rejects_out_of_range {tileCount : ℕ}
    (entry : Entry)
    (hout : ¬ (entry.owner < tileCount ∧ entry.candidate < tileCount))
    (suffix : List Token) :
    parseEntry tileCount (encodeEntry tileCount entry ++ suffix) = none := by
  simp [encodeEntry, hout, parseEntry]

/-- Every entry selected from the semantic table carries in-range owner and
candidate ids; this is the range invariant needed by the strict parser. -/
theorem mem_semanticTable_bounds {code : CanonicalTargetCode 2} {entry : Entry}
    (hentry : entry ∈ semanticTable code) :
    entry.owner < code.tiles.length ∧ entry.candidate < code.tiles.length := by
  simp only [semanticTable, List.mem_flatMap, List.mem_range,
    List.mem_map] at hentry
  rcases hentry with ⟨owner, howner, direction, _, candidate, hcandidate, rfl⟩
  exact ⟨howner, hcandidate⟩

/-- Parsing canonical entry blocks is a left inverse of concatenated entry
encoding, even when an arbitrary suffix follows the last block. -/
theorem parseEntries_flatMap_encodeEntry_append {tileCount : ℕ}
    (entries : List Entry)
    (hbounds : ∀ entry ∈ entries,
      entry.owner < tileCount ∧ entry.candidate < tileCount)
    (suffix : List Token) :
    parseEntries tileCount entries.length
        (entries.flatMap (encodeEntry tileCount) ++ suffix) =
      some (entries, suffix) := by
  induction entries generalizing suffix with
  | nil => rfl
  | cons entry entries ih =>
      have hentry := hbounds entry (by simp)
      have htail : ∀ item ∈ entries,
          item.owner < tileCount ∧ item.candidate < tileCount := by
        intro item hitem
        exact hbounds item (by simp [hitem])
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc,
        parseEntries]
      rw [parseEntry_encodeEntry_append entry hentry.1 hentry.2]
      simp only
      rw [ih htail]

/-- At one fixed inventory size, concatenated entry encoding is injective on
in-range tables of the same length.  This is the natural injectivity statement
for a binding-matrix codec: different target codes may intentionally have the
same binding matrix, but different semantic tables cannot share a stream. -/
theorem flatMap_encodeEntry_injective {tileCount : ℕ}
    {left right : List Entry}
    (hleft : ∀ entry ∈ left,
      entry.owner < tileCount ∧ entry.candidate < tileCount)
    (hright : ∀ entry ∈ right,
      entry.owner < tileCount ∧ entry.candidate < tileCount)
    (hlength : left.length = right.length)
    (hencoded : left.flatMap (encodeEntry tileCount) =
      right.flatMap (encodeEntry tileCount)) :
    left = right := by
  have hparseLeft :
      parseEntries tileCount left.length
          (left.flatMap (encodeEntry tileCount)) =
        some (left, []) := by
    simpa using parseEntries_flatMap_encodeEntry_append left hleft []
  have hparseRight :
      parseEntries tileCount right.length
          (right.flatMap (encodeEntry tileCount)) =
        some (right, []) := by
    simpa using parseEntries_flatMap_encodeEntry_append right hright []
  rw [hlength, hencoded, hparseRight] at hparseLeft
  exact (congrArg Prod.fst (Option.some.inj hparseLeft)).symm

/-- The syntactic parser decodes the canonical framed stream exactly. -/
@[simp]
theorem parseSyntax_encode (code : CanonicalTargetCode 2) :
    parseSyntax code (encode code) = some (semanticTable code) := by
  have hbounds : ∀ entry ∈ semanticTable code,
      entry.owner < code.tiles.length ∧
        entry.candidate < code.tiles.length := by
    intro entry hentry
    exact mem_semanticTable_bounds hentry
  simp [parseSyntax, encode,
    parseEntries_flatMap_encodeEntry_append
      (semanticTable code) hbounds [.tableClose]]

/-- Encoding followed by the validating parser returns the semantic binding
table.  This is the main repaired Figure-13 round-trip theorem. -/
@[simp]
theorem parse_encode (code : CanonicalTargetCode 2) :
    parse code (encode code) = some (semanticTable code) := by
  simp [parse, parseSyntax_encode]

/-- Every successful public parse returns the unique semantic table of the
supplied target code; false markers can never survive validation. -/
theorem parse_eq_some_iff {code : CanonicalTargetCode 2}
    {tokens : List Token} {entries : List Entry} :
    parse code tokens = some entries ↔
      parseSyntax code tokens = some (semanticTable code) ∧
        entries = semanticTable code := by
  cases hsyntax : parseSyntax code tokens with
  | none => simp [parse, hsyntax]
  | some parsed =>
      by_cases heq : parsed = semanticTable code
      · subst parsed
        simp [parse, hsyntax, eq_comm]
      · simp [parse, hsyntax, heq]

/-! ## 5. Coverage, marker multiplicity, and rejection lemmas -/

/-- Every planar direction occurs in the explicit traversal order. -/
theorem mem_directionSlots (slot : DirectionSlot) : slot ∈ directionSlots := by
  cases slot <;> simp [directionSlots]

/-- The table contains exactly the semantic entry associated with each
in-range owner, direction, and candidate triple. -/
theorem semantic_entry_mem_iff (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (candidate : ℕ) :
    ⟨owner, slot, candidate, markerAt code owner slot candidate⟩ ∈
        semanticTable code ↔
      owner < code.tiles.length ∧ candidate < code.tiles.length := by
  simp [semanticTable, mem_directionSlots]

/-- There is one semantic entry for every tile/direction/candidate triple. -/
theorem length_semanticTable (code : CanonicalTargetCode 2) :
    (semanticTable code).length =
      code.tiles.length * 4 * code.tiles.length := by
  simp [semanticTable, directionSlots, Nat.mul_assoc]
  omega

/-- Extract only marker tokens from a stream.  This small observer states
marker multiplicity without relying on a visual reading of the token list. -/
def markerValues : List Token → List Marker
  | [] => []
  | .marker marker :: rest => marker :: markerValues rest
  | _ :: rest => markerValues rest

/-- Marker extraction distributes over stream concatenation. -/
@[simp]
theorem markerValues_append (left right : List Token) :
    markerValues (left ++ right) =
      markerValues left ++ markerValues right := by
  induction left with
  | nil => rfl
  | cons token left ih =>
      cases token <;> simp [markerValues, ih]

/-- A binary id word contains no marker token. -/
@[simp]
theorem markerValues_encodeId (width value : ℕ) :
    markerValues (encodeId width value) = [] := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih =>
      rw [show encodeId (width + 1) value =
          .bit value.bodd :: encodeId width value.div2 by rfl]
      simp [markerValues, ih]

/-- Every encoded entry contains exactly one marker, namely its semantic
marker.  In particular the encoder cannot omit or duplicate Figure-13's
`n/y/f` choice. -/
@[simp]
theorem markerValues_encodeEntry (tileCount : ℕ) (entry : Entry)
    (howner : entry.owner < tileCount)
    (hcandidate : entry.candidate < tileCount) :
    markerValues (encodeEntry tileCount entry) = [entry.marker] := by
  simp [encodeEntry, howner, hcandidate, markerValues]

/-- Marker extraction from a concatenation of canonical entries returns
exactly the entry-marker list, with neither omissions nor extras. -/
theorem markerValues_flatMap_encodeEntry (tileCount : ℕ)
    (entries : List Entry)
    (hbounds : ∀ entry ∈ entries,
      entry.owner < tileCount ∧ entry.candidate < tileCount) :
    markerValues (entries.flatMap (encodeEntry tileCount)) =
      entries.map (fun entry => entry.marker) := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
      have hentry := hbounds entry (by simp)
      have htail : ∀ item ∈ entries,
          item.owner < tileCount ∧ item.candidate < tileCount := by
        intro item hitem
        exact hbounds item (by simp [hitem])
      simp [markerValues_encodeEntry tileCount entry hentry.1 hentry.2,
        ih htail]

/-- The complete encoded stream contains exactly one marker for every
semantic-table entry, in the same traversal order. -/
theorem markerValues_encode (code : CanonicalTargetCode 2) :
    markerValues (encode code) =
      (semanticTable code).map (fun entry => entry.marker) := by
  have hbounds : ∀ entry ∈ semanticTable code,
      entry.owner < code.tiles.length ∧
        entry.candidate < code.tiles.length := by
    intro entry hentry
    exact mem_semanticTable_bounds hentry
  simp [encode, markerValues,
    markerValues_flatMap_encodeEntry code.tiles.length (semanticTable code)
      hbounds]

/-- The canonical entry layout puts its unique marker immediately before the
fixed-width candidate id. -/
theorem encodeEntry_marker_before_candidate (tileCount : ℕ) (entry : Entry)
    (howner : entry.owner < tileCount)
    (hcandidate : entry.candidate < tileCount) :
    encodeEntry tileCount entry =
      [.entryOpen] ++ encodeId (ownerIdWidth tileCount) entry.owner ++
      [.direction entry.direction, .marker entry.marker] ++
      encodeId (candidateIdWidth tileCount) entry.candidate ++ [.entryClose] := by
  simp [encodeEntry, howner, hcandidate]

/-- A fixed-width id contributes exactly its prescribed number of bit tokens. -/
@[simp]
theorem length_encodeId (width value : ℕ) :
    (encodeId width value).length = width := by
  simp [encodeId]

/-- Exact token cost of one entry: two id fields and four structural tokens
(open, direction, marker, close). -/
@[simp]
theorem length_encodeEntry (tileCount : ℕ) (entry : Entry)
    (howner : entry.owner < tileCount)
    (hcandidate : entry.candidate < tileCount) :
    (encodeEntry tileCount entry).length =
      ownerIdWidth tileCount + candidateIdWidth tileCount + 4 := by
  simp [encodeEntry, howner, hcandidate]
  omega

/-- Concatenating a finite table multiplies the uniform entry cost by the
number of semantic entries. -/
theorem length_flatMap_encodeEntry (tileCount : ℕ) (entries : List Entry)
    (hbounds : ∀ entry ∈ entries,
      entry.owner < tileCount ∧ entry.candidate < tileCount) :
    (entries.flatMap (encodeEntry tileCount)).length =
      entries.length *
        (ownerIdWidth tileCount + candidateIdWidth tileCount + 4) := by
  induction entries with
  | nil => simp
  | cons entry entries ih =>
      have hentry := hbounds entry (by simp)
      have htail : ∀ item ∈ entries,
          item.owner < tileCount ∧ item.candidate < tileCount := by
        intro item hitem
        exact hbounds item (by simp [hitem])
      simp [length_encodeEntry tileCount entry hentry.1 hentry.2,
        ih htail, Nat.add_mul]
      omega

/-- Exact length of the normalized per-entry stream, including its two outer
frame tokens.  `Tile.Construction.Encoding.SourceLayout.length_encode` states the distinct exact
length of the grouped Figure-13 syntax. -/
theorem length_encode (code : CanonicalTargetCode 2) :
    (encode code).length =
      2 + (code.tiles.length * 4 * code.tiles.length) *
        (ownerIdWidth code.tiles.length +
          candidateIdWidth code.tiles.length + 4) := by
  have hbounds : ∀ entry ∈ semanticTable code,
      entry.owner < code.tiles.length ∧
        entry.candidate < code.tiles.length := by
    intro entry hentry
    exact mem_semanticTable_bounds hentry
  simp [encode, length_semanticTable,
    length_flatMap_encodeEntry code.tiles.length (semanticTable code) hbounds]
  omega

/-- A bit reader with positive remaining width rejects end-of-stream rather
than padding the missing bits. -/
@[simp]
theorem readBits_rejects_short_word (width : ℕ) :
    readBits (width + 1) [] = none := rfl

/-- A bit reader rejects a direction token in any still-unfilled bit
position. -/
@[simp]
theorem readBits_rejects_direction_in_word (width : ℕ)
    (slot : DirectionSlot) (rest : List Token) :
    readBits (width + 1) (.direction slot :: rest) = none := rfl

/-- A bit reader rejects every non-bit token in an unfilled word position. -/
theorem readBits_rejects_nonbit (width : ℕ) (token : Token)
    (rest : List Token) (hnonbit : ∀ value, token ≠ .bit value) :
    readBits (width + 1) (token :: rest) = none := by
  cases token <;> simp_all [readBits]

/-- An entry with an empty owner word is rejected because the prescribed id
width is positive. -/
@[simp]
theorem parseEntry_rejects_empty_owner_word (tileCount : ℕ)
    (slot : DirectionSlot) (rest : List Token) :
    parseEntry tileCount (.entryOpen :: .direction slot :: rest) = none := by
  simp [parseEntry, ownerIdWidth]

/-- Supplying one extra bit after a complete owner word is rejected because
the grammar requires the direction token at that exact boundary. -/
theorem parseEntry_rejects_long_owner_word (tileCount owner : ℕ)
    (extra : Bool) (slot : DirectionSlot) (rest : List Token) :
    parseEntry tileCount
      (.entryOpen :: encodeId (ownerIdWidth tileCount) owner ++
        .bit extra :: .direction slot :: rest) = none := by
  simp only [List.cons_append, parseEntry]
  rw [readBits_encodeId_append]

/-- Omitting the marker between a canonical owner word and candidate word is
rejected by the entry grammar. -/
theorem parseEntry_rejects_missing_marker (tileCount owner candidate : ℕ)
    (slot : DirectionSlot) (suffix : List Token) :
    parseEntry tileCount
      (.entryOpen :: encodeId (ownerIdWidth tileCount) owner ++
        .direction slot :: encodeId (candidateIdWidth tileCount) candidate ++
          .entryClose :: suffix) = none := by
  simp only [List.cons_append, List.append_assoc, parseEntry]
  rw [readBits_encodeId_append]
  cases hwidth : candidateIdWidth tileCount with
  | zero => simp [encodeId, Gadgets.CounterProbe.Binary.encode]
  | succ width =>
      simp [encodeId, Gadgets.CounterProbe.Binary.encode]

/-- Repeating a marker where the candidate word must begin is rejected; the
second marker cannot be mistaken for a binary digit. -/
theorem parseEntry_rejects_repeated_marker (tileCount owner candidate : ℕ)
    (slot : DirectionSlot) (first second : Marker) (suffix : List Token) :
    parseEntry tileCount
      (.entryOpen :: encodeId (ownerIdWidth tileCount) owner ++
        .direction slot :: .marker first :: .marker second ::
          encodeId (candidateIdWidth tileCount) candidate ++
            .entryClose :: suffix) =
      none := by
  simp only [List.cons_append, List.append_assoc, parseEntry]
  rw [readBits_encodeId_append]
  cases hwidth : candidateIdWidth tileCount with
  | zero => rfl
  | succ width => simp [readBits]

/-- When the prescribed candidate width is positive, a marker followed
immediately by the entry close token is rejected as a short candidate word.
The explicit width premise preserves Figure 13's legitimate zero-bit encoding
for a singleton inventory. -/
theorem parseEntry_rejects_empty_candidate_word {tileCount width owner : ℕ}
    (hwidth : candidateIdWidth tileCount = width + 1)
    (slot : DirectionSlot) (marker : Marker) (suffix : List Token) :
    parseEntry tileCount
      (.entryOpen :: encodeId (ownerIdWidth tileCount) owner ++
        .direction slot :: .marker marker :: .entryClose :: suffix) = none := by
  simp only [List.cons_append, parseEntry]
  rw [readBits_encodeId_append]
  rw [hwidth]
  rfl

/-- One extra candidate bit is rejected at the boundary where the close token
must occur. -/
theorem parseEntry_rejects_long_candidate_word
    (tileCount owner candidate : ℕ) (slot : DirectionSlot) (marker : Marker)
    (extra : Bool) (suffix : List Token) :
    parseEntry tileCount
      (.entryOpen :: encodeId (ownerIdWidth tileCount) owner ++
        .direction slot :: .marker marker ::
          encodeId (candidateIdWidth tileCount) candidate ++
            .bit extra :: .entryClose :: suffix) = none := by
  simp only [List.cons_append, List.append_assoc, parseEntry]
  rw [readBits_encodeId_append]
  simp only
  rw [readBits_encodeId_append]

/-- The representable boundary owner id `tileCount` is rejected rather than
decoded modulo the inventory size. -/
theorem parseEntry_rejects_out_of_range_owner (tileCount : ℕ)
    (slot : DirectionSlot) (marker : Marker) (suffix : List Token) :
    parseEntry tileCount
      (encodeEntry tileCount ⟨tileCount, slot, 0, marker⟩ ++ suffix) = none := by
  simp [encodeEntry, parseEntry]

/-- Any fixed-width candidate bit pattern whose decoded value is outside the
inventory is rejected.  When `tileCount` is a power of two there is no such
bit pattern, which is the correct boundary behavior rather than an exception. -/
theorem parseEntry_rejects_out_of_range_candidate
    {tileCount owner : ℕ} (howner : owner < tileCount)
    (slot : DirectionSlot) (marker : Marker) (bits : List Bool)
    (hwidth : bits.length = candidateIdWidth tileCount)
    (hout : tileCount ≤ Gadgets.CounterProbe.Binary.value bits)
    (suffix : List Token) :
    parseEntry tileCount
      (.entryOpen :: encodeId (ownerIdWidth tileCount) owner ++
        .direction slot :: .marker marker :: bits.map .bit ++
          .entryClose :: suffix) = none := by
  have hownerValue : Gadgets.CounterProbe.Binary.value
      (Gadgets.CounterProbe.Binary.encode (ownerIdWidth tileCount) owner) =
        owner := by
    apply Gadgets.CounterProbe.Binary.value_encode
    exact id_lt_two_pow_ownerIdWidth howner
  simp only [List.cons_append, List.append_assoc, parseEntry]
  rw [readBits_encodeId_append]
  simp only
  rw [← hwidth, readBits_map_bit_append]
  simp [hownerValue, howner, Nat.not_lt.mpr hout]

/-- The syntactic parser rejects a canonical table body whose closing frame
has been omitted. -/
theorem parseSyntax_rejects_missing_tableClose (code : CanonicalTargetCode 2) :
    parseSyntax code
      (.tableOpen :: (semanticTable code).flatMap
        (encodeEntry code.tiles.length)) = none := by
  have hbounds : ∀ entry ∈ semanticTable code,
      entry.owner < code.tiles.length ∧
        entry.candidate < code.tiles.length := by
    intro entry hentry
    exact mem_semanticTable_bounds hentry
  have hparse := parseEntries_flatMap_encodeEntry_append
    (semanticTable code) hbounds ([] : List Token)
  simp only [List.append_nil] at hparse
  simp only [parseSyntax]
  rw [hparse]

/-- Any stream whose first token is not the table-opening frame is rejected. -/
theorem parseSyntax_rejects_wrong_opener (code : CanonicalTargetCode 2)
    (first : Token) (rest : List Token) (hfirst : first ≠ .tableOpen) :
    parseSyntax code (first :: rest) = none := by
  cases first <;> simp_all [parseSyntax]

/-- A canonical normalized stream followed by any nonempty suffix is rejected. -/
theorem parseSyntax_rejects_trailing_suffix (code : CanonicalTargetCode 2)
    (suffix : List Token) (hsuffix : suffix ≠ []) :
    parseSyntax code (encode code ++ suffix) = none := by
  have hbounds : ∀ entry ∈ semanticTable code,
      entry.owner < code.tiles.length ∧
        entry.candidate < code.tiles.length := by
    intro entry hentry
    exact mem_semanticTable_bounds hentry
  simp only [encode, List.cons_append, List.nil_append, List.append_assoc, parseSyntax]
  rw [parseEntries_flatMap_encodeEntry_append
    (semanticTable code) hbounds (.tableClose :: suffix)]
  cases suffix with
  | nil => exact False.elim (hsuffix rfl)
  | cons token suffix => rfl

/-- The parser rejects an otherwise canonical stream with trailing tokens;
successful parsing consumes the whole outer frame. -/
theorem parseSyntax_rejects_trailing_token (code : CanonicalTargetCode 2)
    (extra : Token) :
    parseSyntax code (encode code ++ [extra]) = none := by
  exact parseSyntax_rejects_trailing_suffix code [extra] (by simp)

/-- Syntactically valid but semantically false marker data is rejected by the
public parser. -/
theorem parse_rejects_false_table {code : CanonicalTargetCode 2}
    {tokens : List Token} {entries : List Entry}
    (hsyntax : parseSyntax code tokens = some entries)
    (hfalse : entries ≠ semanticTable code) :
    parse code tokens = none := by
  simp [parse, hsyntax, hfalse]

/-! ## 6. Figure-12/13 worked-example regression

The paper's five-tile example determines four positive glue classes.  Face
lists below follow `CanonicalTargetCode` order `W,E,S,N`.  This executable
fixture checks all twenty owner/direction rows of the corrected version of the
printed decimal example.
It also records the corrected `t₂`-South row: Figure 12 gives `t₂.S = b` and
`t₀.N = t₁.N = b`, so that row is `y0 f1 n2 n3 n4`, not the printed
`n0 n1 n2 n3 f4`.
-/

/-- The five Figure-12 tile faces, with glue ids `0,1,2,3` representing its
four positive matching classes.  Seed data is irrelevant to a binding matrix
and is therefore empty in this pure target-data fixture. -/
def figure12Code : CanonicalTargetCode 2 where
  glueStrengths := [1, 1, 1, 1]
  tiles := [
    ⟨[none, none, none, some 0]⟩,
    ⟨[none, some 2, some 0, some 0]⟩,
    ⟨[none, some 3, some 0, none]⟩,
    ⟨[some 3, none, some 1, none]⟩,
    ⟨[some 2, none, some 0, some 1]⟩]
  seed := []
  temperature := 1

/-- Marker list of one owner/direction row, in candidate-id order. -/
def rowMarkers (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) : List Marker :=
  (List.range code.tiles.length).map (markerAt code owner slot)

/-- One of the twenty rows displayed in the worked Figure-13 encoding. -/
structure Row where
  /-- Index of the tile whose face is represented by this row. -/
  owner : ℕ
  /-- Cardinal direction of the represented owner face. -/
  direction : DirectionSlot
  /-- Candidate markers in increasing candidate-index order. -/
  markers : List Marker
  deriving DecidableEq, Repr

/-- Enumerate every owner/direction row of a target code. -/
def rows (code : CanonicalTargetCode 2) : List Row :=
  (List.range code.tiles.length).flatMap fun owner =>
    directionSlots.map fun direction =>
      ⟨owner, direction, rowMarkers code owner direction⟩

/-- The corrected twenty-row marker table for the paper's five-tile worked
example, in `N,E,S,W` order for each tile. -/
def figure12ExpectedRows : List Row := [
  ⟨0, .north, [.noBind, .binds, .binds, .noBind, .finalBind]⟩,
  ⟨0, .east,  [.noBind, .noBind, .noBind, .noBind, .noBind]⟩,
  ⟨0, .south, [.noBind, .noBind, .noBind, .noBind, .noBind]⟩,
  ⟨0, .west,  [.noBind, .noBind, .noBind, .noBind, .noBind]⟩,
  ⟨1, .north, [.noBind, .binds, .binds, .noBind, .finalBind]⟩,
  ⟨1, .east,  [.noBind, .noBind, .noBind, .noBind, .finalBind]⟩,
  ⟨1, .south, [.binds, .finalBind, .noBind, .noBind, .noBind]⟩,
  ⟨1, .west,  [.noBind, .noBind, .noBind, .noBind, .noBind]⟩,
  ⟨2, .north, [.noBind, .noBind, .noBind, .noBind, .noBind]⟩,
  ⟨2, .east,  [.noBind, .noBind, .noBind, .finalBind, .noBind]⟩,
  ⟨2, .south, [.binds, .finalBind, .noBind, .noBind, .noBind]⟩,
  ⟨2, .west,  [.noBind, .noBind, .noBind, .noBind, .noBind]⟩,
  ⟨3, .north, [.noBind, .noBind, .noBind, .noBind, .noBind]⟩,
  ⟨3, .east,  [.noBind, .noBind, .noBind, .noBind, .noBind]⟩,
  ⟨3, .south, [.noBind, .noBind, .noBind, .noBind, .finalBind]⟩,
  ⟨3, .west,  [.noBind, .noBind, .finalBind, .noBind, .noBind]⟩,
  ⟨4, .north, [.noBind, .noBind, .noBind, .finalBind, .noBind]⟩,
  ⟨4, .east,  [.noBind, .noBind, .noBind, .noBind, .noBind]⟩,
  ⟨4, .south, [.binds, .finalBind, .noBind, .noBind, .noBind]⟩,
  ⟨4, .west,  [.noBind, .finalBind, .noBind, .noBind, .noBind]⟩]

/-- All twenty worked-example fields are reproduced after correcting the
paper's `t₂`-South typo. -/
theorem figure12_all_twenty_rows_corrected :
    rows figure12Code = figure12ExpectedRows := by
  decide

/-- The corrected `t₂`-South field is `y0 f1 n2 n3 n4`. -/
theorem figure12_t2_south_corrected :
    rowMarkers figure12Code 2 .south =
      [.binds, .finalBind, .noBind, .noBind, .noBind] := by
  decide

/-- The executable encoder does not reproduce the printed bad `t₂`-South
field `n0 n1 n2 n3 f4`. -/
theorem figure12_t2_south_rejects_printed_field :
    rowMarkers figure12Code 2 .south ≠
      [.noBind, .noBind, .noBind, .noBind, .finalBind] := by
  decide

end Tile.Construction.Encoding.BindingMatrix
