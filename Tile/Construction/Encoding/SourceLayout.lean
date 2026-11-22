/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Encoding.BindingMatrix

/-!
# Grouped source layout for the Figure-13 binding table

`Tile.Construction.Encoding.BindingMatrix.encode` is a normalized record codec: it frames every
matrix entry separately and repeats the owner and direction fields.  The paper's
Figure 13 instead groups the same semantic entries.  It emits one owner word,
then the four direction rows in `N,E,S,W` order, then one owner delimiter `D`;
the whole table is enclosed by `B` and `F`.

This file implements that grouped layout directly.  Its parser is strict: it
checks fixed-width words, owner and candidate ranges, the four direction
headers, every owner delimiter, the final delimiter, and the absence of a
trailing suffix.  The public parser then compares the result with
`Tile.Construction.Encoding.BindingMatrix.semanticTable`, so a syntactically well-formed stream with
a false marker or reordered id is rejected.  The two codecs are connected by a
theorem saying that both parse to the same semantic binding table.

This is still target data.  No theorem here says that a tile assembly prints
or reads the stream.
-/

namespace Tile.Construction.Encoding.BindingMatrix.SourceLayout

open Simulation

/-! ## 1. Literal grouped tokens and encoder -/

/-- Tokens of the corrected grouped Figure-13 layout.

`tableOpen`, `ownerDone`, and `tableClose` represent the source delimiters
`B`, `D`, and `F`, respectively. -/
inductive Token where
  | tableOpen
  | invalid
  | bit (value : Bool)
  | direction (slot : DirectionSlot)
  | marker (slot : DirectionSlot) (value : Marker)
  | ownerDone
  | tableClose
  deriving DecidableEq, Repr

/-- Encode a fixed-width natural as little-endian source-layout bit tokens. -/
def encodeId (width value : ℕ) : List Token :=
  (Gadgets.CounterProbe.Binary.encode width value).map .bit

/-- Encode one marker/candidate pair after checking both natural-number ids.

The check happens before fixed-width binary encoding, so an overflowing
natural cannot alias an accepted in-range id. -/
def encodeCandidate (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (candidate : ℕ) : List Token :=
  if owner < code.tiles.length ∧ candidate < code.tiles.length then
    .marker slot (markerAt code owner slot candidate) ::
      encodeId (candidateIdWidth code.tiles.length) candidate
  else
    [.invalid]

/-- Encode one direction header followed by all candidate entries in order. -/
def encodeRow (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) : List Token :=
  .direction slot ::
    (List.range code.tiles.length).flatMap
      (encodeCandidate code owner slot)

/-- Encode a supplied list of direction rows without inserting owner data. -/
def encodeRows (code : CanonicalTargetCode 2) (owner : ℕ)
    (slots : List DirectionSlot) : List Token :=
  slots.flatMap (encodeRow code owner)

/-- Encode one checked owner block: one owner id, four grouped rows, and one
`D`.  An out-of-range owner emits `invalid` before its high bits can be
truncated. -/
def encodeOwner (code : CanonicalTargetCode 2) (owner : ℕ) : List Token :=
  if owner < code.tiles.length then
    encodeId (ownerIdWidth code.tiles.length) owner ++
      encodeRows code owner directionSlots ++ [.ownerDone]
  else
    [.invalid]

/-- Encode supplied owner blocks in their list order. -/
def encodeOwners (code : CanonicalTargetCode 2) (owners : List ℕ) : List Token :=
  owners.flatMap (encodeOwner code)

/-- The corrected source-layout stream: `B`, all grouped owner blocks, `F`. -/
def encode (code : CanonicalTargetCode 2) : List Token :=
  .tableOpen :: encodeOwners code (List.range code.tiles.length) ++
    [.tableClose]

/-! ## 2. Delimiter isolation in the emitted stream -/

private theorem tableOpen_not_mem_encodeCandidate
    (code : CanonicalTargetCode 2) (owner : ℕ) (slot : DirectionSlot)
    (candidate : ℕ) (howner : owner < code.tiles.length)
    (hcandidate : candidate < code.tiles.length) :
    .tableOpen ∉ encodeCandidate code owner slot candidate := by
  simp [encodeCandidate, howner, hcandidate, encodeId]

private theorem tableClose_not_mem_encodeCandidate
    (code : CanonicalTargetCode 2) (owner : ℕ) (slot : DirectionSlot)
    (candidate : ℕ) (howner : owner < code.tiles.length)
    (hcandidate : candidate < code.tiles.length) :
    .tableClose ∉ encodeCandidate code owner slot candidate := by
  simp [encodeCandidate, howner, hcandidate, encodeId]

private theorem tableOpen_not_mem_encodeRow
    (code : CanonicalTargetCode 2) (owner : ℕ) (slot : DirectionSlot)
    (howner : owner < code.tiles.length) :
    .tableOpen ∉ encodeRow code owner slot := by
  intro hmem
  simp only [encodeRow, List.mem_cons, List.mem_flatMap] at hmem
  rcases hmem with hdirection | ⟨candidate, hcandidate, hcandidateMem⟩
  · contradiction
  · exact tableOpen_not_mem_encodeCandidate code owner slot candidate howner
      (List.mem_range.mp hcandidate) hcandidateMem

private theorem tableClose_not_mem_encodeRow
    (code : CanonicalTargetCode 2) (owner : ℕ) (slot : DirectionSlot)
    (howner : owner < code.tiles.length) :
    .tableClose ∉ encodeRow code owner slot := by
  intro hmem
  simp only [encodeRow, List.mem_cons, List.mem_flatMap] at hmem
  rcases hmem with hdirection | ⟨candidate, hcandidate, hcandidateMem⟩
  · contradiction
  · exact tableClose_not_mem_encodeCandidate code owner slot candidate howner
      (List.mem_range.mp hcandidate) hcandidateMem

private theorem tableOpen_not_mem_encodeOwner
    (code : CanonicalTargetCode 2) (owner : ℕ)
    (howner : owner < code.tiles.length) :
    .tableOpen ∉ encodeOwner code owner := by
  intro hmem
  simp only [encodeOwner, howner, ↓reduceIte, List.mem_append,
    List.mem_singleton] at hmem
  rcases hmem with (hid | hrows) | hdone
  · simp [encodeId] at hid
  · unfold encodeRows at hrows
    rw [List.mem_flatMap] at hrows
    rcases hrows with ⟨slot, _hslot, hrow⟩
    exact tableOpen_not_mem_encodeRow code owner slot howner hrow
  · contradiction

private theorem tableClose_not_mem_encodeOwner
    (code : CanonicalTargetCode 2) (owner : ℕ)
    (howner : owner < code.tiles.length) :
    .tableClose ∉ encodeOwner code owner := by
  intro hmem
  simp only [encodeOwner, howner, ↓reduceIte, List.mem_append,
    List.mem_singleton] at hmem
  rcases hmem with (hid | hrows) | hdone
  · simp [encodeId] at hid
  · unfold encodeRows at hrows
    rw [List.mem_flatMap] at hrows
    rcases hrows with ⟨slot, _hslot, hrow⟩
    exact tableClose_not_mem_encodeRow code owner slot howner hrow
  · contradiction

/-- Dropping the unique opening delimiter leaves no second `tableOpen` token.
This makes the source suffix safe to append after an already placed opening
adapter. -/
theorem tableOpen_not_mem_encode_tail (code : CanonicalTargetCode 2) :
    .tableOpen ∉ (encode code).tail := by
  change .tableOpen ∉
    encodeOwners code (List.range code.tiles.length) ++ [.tableClose]
  intro hmem
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with howners | hclose
  · unfold encodeOwners at howners
    rw [List.mem_flatMap] at howners
    rcases howners with ⟨owner, howner, hownerMem⟩
    exact tableOpen_not_mem_encodeOwner code owner
      (List.mem_range.mp howner) hownerMem
  · contradiction

/-- No owner block contains the closing delimiter. Hence the sole
`tableClose` of the corrected stream is the final token appended by `encode`.
-/
theorem tableClose_not_mem_encodeOwners_range
    (code : CanonicalTargetCode 2) :
    .tableClose ∉ encodeOwners code (List.range code.tiles.length) := by
  intro hmem
  unfold encodeOwners at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨owner, howner, hownerMem⟩
  exact tableClose_not_mem_encodeOwner code owner
    (List.mem_range.mp howner) hownerMem

/-! ## 3. Strict parser -/

/-- Read exactly the requested number of source-layout bit tokens. -/
def readBits : ℕ → List Token → Option (List Bool × List Token)
  | 0, tokens => some ([], tokens)
  | width + 1, .bit value :: tokens =>
      match readBits width tokens with
      | none => none
      | some (bits, rest) => some (value :: bits, rest)
  | _ + 1, _ => none

/-- Parse one marker/candidate pair and reject either id when it is outside
the declared tile inventory. -/
def parseCandidate (tileCount owner : ℕ) (slot : DirectionSlot)
    (tokens : List Token) : Option (Entry × List Token) :=
  match tokens with
  | .marker actual marker :: rest =>
      if actual = slot then
        match readBits (candidateIdWidth tileCount) rest with
        | none => none
        | some (bits, tail) =>
            let candidate := Gadgets.CounterProbe.Binary.value bits
            if owner < tileCount ∧ candidate < tileCount then
              some (⟨owner, slot, candidate, marker⟩, tail)
            else
              none
      else
        none
  | _ => none

/-- A marker physically tagged for a different direction row is rejected
before its candidate word is read. -/
theorem parseCandidate_rejects_wrong_slot
    (tileCount owner : ℕ) (expected actual : DirectionSlot)
    (marker : Marker) (rest : List Token)
    (hne : actual ≠ expected) :
    parseCandidate tileCount owner expected
      (.marker actual marker :: rest) = none := by
  simp [parseCandidate, hne]

/-- Parse exactly `count` marker/candidate pairs in one row. -/
def parseCandidates (tileCount owner : ℕ) (slot : DirectionSlot) :
    ℕ → List Token → Option (List Entry × List Token)
  | 0, tokens => some ([], tokens)
  | count + 1, tokens =>
      match parseCandidate tileCount owner slot tokens with
      | none => none
      | some (entry, rest) =>
          match parseCandidates tileCount owner slot count rest with
          | none => none
          | some (entries, tail) => some (entry :: entries, tail)

/-- Parse one expected direction header and its complete candidate row. -/
def parseRow (tileCount owner : ℕ) (expected : DirectionSlot)
    (tokens : List Token) : Option (List Entry × List Token) :=
  match tokens with
  | .direction actual :: rest =>
      if actual = expected then
        parseCandidates tileCount owner expected tileCount rest
      else
        none
  | _ => none

/-- Parse the supplied direction order, concatenating its semantic rows. -/
def parseRows (tileCount owner : ℕ) :
    List DirectionSlot → List Token → Option (List Entry × List Token)
  | [], tokens => some ([], tokens)
  | slot :: slots, tokens =>
      match parseRow tileCount owner slot tokens with
      | none => none
      | some (row, rest) =>
          match parseRows tileCount owner slots rest with
          | none => none
          | some (rows, tail) => some (row ++ rows, tail)

/-- Parse one owner id, its four rows, and its unique `D` delimiter. -/
def parseOwner (tileCount : ℕ) (tokens : List Token) :
    Option (List Entry × List Token) :=
  match readBits (ownerIdWidth tileCount) tokens with
  | none => none
  | some (bits, rest) =>
      let owner := Gadgets.CounterProbe.Binary.value bits
      if owner < tileCount then
        match parseRows tileCount owner directionSlots rest with
        | some (rows, .ownerDone :: tail) => some (rows, tail)
        | _ => none
      else
        none

/-- Parse exactly `count` grouped owner blocks. -/
def parseOwners (tileCount : ℕ) :
    ℕ → List Token → Option (List Entry × List Token)
  | 0, tokens => some ([], tokens)
  | count + 1, tokens =>
      match parseOwner tileCount tokens with
      | none => none
      | some (ownerRows, rest) =>
          match parseOwners tileCount count rest with
          | none => none
          | some (rows, tail) => some (ownerRows ++ rows, tail)

/-- Strict grouped-syntax parser.  It consumes exactly the canonical number
of owner blocks and accepts only one final `F` with no trailing token. -/
def parseSyntax (code : CanonicalTargetCode 2) (tokens : List Token) :
    Option (List Entry) :=
  match tokens with
  | .tableOpen :: rest =>
      match parseOwners code.tiles.length code.tiles.length rest with
      | some (entries, [.tableClose]) => some entries
      | _ => none
  | _ => none

/-- The public grouped parser validates the parsed rows against the binding
relation computed from the target's actual glue physics. -/
def parse (code : CanonicalTargetCode 2) (tokens : List Token) :
    Option (List Entry) :=
  match parseSyntax code tokens with
  | none => none
  | some entries =>
      if entries = semanticTable code then some entries else none

/-! ## 4. Parser/encoder round trip -/

/-- Reading a source-layout encoded id returns its literal bit word and leaves
an arbitrary suffix untouched. -/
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

/-- Parsing one canonically encoded, in-range candidate recovers its semantic
entry and leaves an arbitrary suffix. -/
theorem parseCandidate_encode_append (code : CanonicalTargetCode 2)
    {owner candidate : ℕ} (slot : DirectionSlot)
    (howner : owner < code.tiles.length)
    (hcandidate : candidate < code.tiles.length) (suffix : List Token) :
    parseCandidate code.tiles.length owner slot
        (encodeCandidate code owner slot candidate ++ suffix) =
      some (⟨owner, slot, candidate,
        markerAt code owner slot candidate⟩, suffix) := by
  have hvalue : Gadgets.CounterProbe.Binary.value
      (Gadgets.CounterProbe.Binary.encode
        (candidateIdWidth code.tiles.length) candidate) = candidate := by
    apply Gadgets.CounterProbe.Binary.value_encode
    exact id_lt_two_pow_candidateIdWidth hcandidate
  simp [parseCandidate, encodeCandidate, readBits_encodeId_append,
    howner, hcandidate, hvalue]

/-- Parsing a concatenation of in-range encoded candidates returns the same
candidate-major semantic row. -/
theorem parseCandidates_encode_append (code : CanonicalTargetCode 2)
    {owner : ℕ} (slot : DirectionSlot) (candidates : List ℕ)
    (howner : owner < code.tiles.length)
    (hcandidates : ∀ candidate ∈ candidates,
      candidate < code.tiles.length) (suffix : List Token) :
    parseCandidates code.tiles.length owner slot candidates.length
        (candidates.flatMap (encodeCandidate code owner slot) ++ suffix) =
      some (candidates.map fun candidate =>
        ⟨owner, slot, candidate, markerAt code owner slot candidate⟩, suffix) := by
  induction candidates generalizing suffix with
  | nil => rfl
  | cons candidate candidates ih =>
      have hcandidate := hcandidates candidate (by simp)
      have htail : ∀ item ∈ candidates, item < code.tiles.length := by
        intro item hitem
        exact hcandidates item (by simp [hitem])
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc,
        parseCandidates, List.map_cons]
      rw [parseCandidate_encode_append code slot howner hcandidate]
      simp only
      rw [ih htail]

/-- Parsing one encoded row recovers the complete candidate-major semantic
row and consumes no token beyond it. -/
theorem parseRow_encode_append (code : CanonicalTargetCode 2) {owner : ℕ}
    (slot : DirectionSlot) (howner : owner < code.tiles.length)
    (suffix : List Token) :
    parseRow code.tiles.length owner slot (encodeRow code owner slot ++ suffix) =
      some ((List.range code.tiles.length).map fun candidate =>
        ⟨owner, slot, candidate, markerAt code owner slot candidate⟩, suffix) := by
  have hrange : ∀ candidate ∈ List.range code.tiles.length,
      candidate < code.tiles.length := by
    intro candidate hcandidate
    exact List.mem_range.mp hcandidate
  simp only [encodeRow, List.cons_append, parseRow, reduceIte]
  simpa using
    (parseCandidates_encode_append code slot
      (List.range code.tiles.length) howner hrange suffix)

/-- Parsing a list of encoded direction rows returns their semantic rows in
the same order. -/
theorem parseRows_encode_append (code : CanonicalTargetCode 2) {owner : ℕ}
    (slots : List DirectionSlot) (howner : owner < code.tiles.length)
    (suffix : List Token) :
    parseRows code.tiles.length owner slots
        (encodeRows code owner slots ++ suffix) =
      some (slots.flatMap fun slot =>
        (List.range code.tiles.length).map fun candidate =>
          ⟨owner, slot, candidate, markerAt code owner slot candidate⟩,
        suffix) := by
  induction slots generalizing suffix with
  | nil => rfl
  | cons slot slots ih =>
      simp only [encodeRows, List.flatMap_cons, List.append_assoc, parseRows]
      rw [parseRow_encode_append code slot howner]
      simp only
      change (match parseRows code.tiles.length owner slots
          (encodeRows code owner slots ++ suffix) with
        | none => none
        | some (rows, tail) =>
            some ((List.range code.tiles.length).map (fun candidate =>
              Entry.mk owner slot candidate
                (markerAt code owner slot candidate)) ++
              rows, tail)) = _
      rw [ih]

/-- Parsing one in-range encoded owner block recovers all four grouped rows
and consumes exactly its `D` delimiter. -/
theorem parseOwner_encode_append (code : CanonicalTargetCode 2) {owner : ℕ}
    (howner : owner < code.tiles.length) (suffix : List Token) :
    parseOwner code.tiles.length (encodeOwner code owner ++ suffix) =
      some (directionSlots.flatMap fun slot =>
        (List.range code.tiles.length).map fun candidate =>
          ⟨owner, slot, candidate, markerAt code owner slot candidate⟩,
        suffix) := by
  have hvalue : Gadgets.CounterProbe.Binary.value
      (Gadgets.CounterProbe.Binary.encode
        (ownerIdWidth code.tiles.length) owner) = owner := by
    apply Gadgets.CounterProbe.Binary.value_encode
    exact id_lt_two_pow_ownerIdWidth howner
  simp only [encodeOwner, howner, ↓reduceIte, List.append_assoc, parseOwner]
  rw [readBits_encodeId_append]
  simp only [hvalue, howner, ↓reduceIte]
  rw [parseRows_encode_append code directionSlots howner]
  simp

/-- Parsing encoded in-range owner blocks recovers their owner-major semantic
rows in order. -/
theorem parseOwners_encode_append (code : CanonicalTargetCode 2)
    (owners : List ℕ)
    (howners : ∀ owner ∈ owners, owner < code.tiles.length)
    (suffix : List Token) :
    parseOwners code.tiles.length owners.length
        (encodeOwners code owners ++ suffix) =
      some (owners.flatMap fun owner =>
        directionSlots.flatMap fun slot =>
          (List.range code.tiles.length).map fun candidate =>
            ⟨owner, slot, candidate, markerAt code owner slot candidate⟩,
        suffix) := by
  induction owners generalizing suffix with
  | nil => rfl
  | cons owner owners ih =>
      have howner := howners owner (by simp)
      have htail : ∀ item ∈ owners, item < code.tiles.length := by
        intro item hitem
        exact howners item (by simp [hitem])
      simp only [List.length_cons, encodeOwners, List.flatMap_cons,
        List.append_assoc, parseOwners]
      rw [parseOwner_encode_append code howner]
      simp only
      change (match parseOwners code.tiles.length owners.length
          (encodeOwners code owners ++ suffix) with
        | none => none
        | some (rows, tail) =>
            some ((directionSlots.flatMap fun slot =>
              (List.range code.tiles.length).map fun candidate =>
                Entry.mk owner slot candidate
                  (markerAt code owner slot candidate)) ++
              rows, tail)) = _
      rw [ih htail]

/-- Strict grouped parsing is a left inverse of the source-layout encoder. -/
@[simp]
theorem parseSyntax_encode (code : CanonicalTargetCode 2) :
    parseSyntax code (encode code) = some (semanticTable code) := by
  have howners : ∀ owner ∈ List.range code.tiles.length,
      owner < code.tiles.length := by
    intro owner howner
    exact List.mem_range.mp howner
  have hparse := parseOwners_encode_append code
    (List.range code.tiles.length) howners [.tableClose]
  simp only [List.length_range] at hparse
  simp only [parseSyntax, encode, List.cons_append]
  rw [hparse]
  rfl

/-- The validating grouped parser returns the target's semantic binding table. -/
@[simp]
theorem parse_encode (code : CanonicalTargetCode 2) :
    parse code (encode code) = some (semanticTable code) := by
  simp [parse]

/-- The normalized and grouped encoders decode to exactly the same semantic
binding table.  This is the certified equivalence between the implementation
normal form and the corrected source layout. -/
theorem normalized_and_source_parse_eq (code : CanonicalTargetCode 2) :
    Tile.Construction.Encoding.BindingMatrix.parse code
        (Tile.Construction.Encoding.BindingMatrix.encode code) =
      parse code (encode code) := by
  simp

/-! ## 5. Exact source-layout size and strict boundary checks -/

/-- A source-layout id word has exactly its prescribed bit width. -/
@[simp]
theorem length_encodeId (width value : ℕ) :
    (encodeId width value).length = width := by
  simp [encodeId]

/-- One grouped candidate contributes one marker and one candidate id word. -/
@[simp]
theorem length_encodeCandidate (code : CanonicalTargetCode 2)
    (owner : ℕ) (slot : DirectionSlot) (candidate : ℕ)
    (howner : owner < code.tiles.length)
    (hcandidate : candidate < code.tiles.length) :
    (encodeCandidate code owner slot candidate).length =
      1 + candidateIdWidth code.tiles.length := by
  simp [encodeCandidate, howner, hcandidate]
  omega

/-- A list of in-range candidates has the uniform grouped-candidate cost. -/
theorem length_flatMap_encodeCandidate (code : CanonicalTargetCode 2)
    (owner : ℕ) (slot : DirectionSlot) (candidates : List ℕ)
    (howner : owner < code.tiles.length)
    (hcandidates : ∀ candidate ∈ candidates,
      candidate < code.tiles.length) :
    (candidates.flatMap (encodeCandidate code owner slot)).length =
      candidates.length * (1 + candidateIdWidth code.tiles.length) := by
  induction candidates with
  | nil => simp
  | cons candidate candidates ih =>
      have hcandidate := hcandidates candidate (by simp)
      have htail : ∀ item ∈ candidates, item < code.tiles.length := by
        intro item hitem
        exact hcandidates item (by simp [hitem])
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [length_encodeCandidate code owner slot candidate howner hcandidate,
        ih htail]
      simp only [Nat.succ_mul]
      omega

/-- One grouped row contributes one direction token and all candidate pairs. -/
@[simp]
theorem length_encodeRow (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (howner : owner < code.tiles.length) :
    (encodeRow code owner slot).length =
      1 + code.tiles.length * (1 + candidateIdWidth code.tiles.length) := by
  have hrange : ∀ candidate ∈ List.range code.tiles.length,
      candidate < code.tiles.length := by
    intro candidate hcandidate
    exact List.mem_range.mp hcandidate
  simp [encodeRow,
    length_flatMap_encodeCandidate code owner slot
      (List.range code.tiles.length) howner hrange]
  omega

/-- The four fixed direction rows have four times the uniform row length. -/
theorem length_encodeRows_directionSlots (code : CanonicalTargetCode 2)
    (owner : ℕ) (howner : owner < code.tiles.length) :
    (encodeRows code owner directionSlots).length =
      4 * (1 + code.tiles.length *
        (1 + candidateIdWidth code.tiles.length)) := by
  simp [encodeRows, directionSlots, length_encodeRow code owner _ howner]
  omega

/-- One owner block contains one owner id, four rows, and one `D`. -/
@[simp]
theorem length_encodeOwner (code : CanonicalTargetCode 2) (owner : ℕ) :
    owner < code.tiles.length →
    (encodeOwner code owner).length =
      ownerIdWidth code.tiles.length +
        4 * (1 + code.tiles.length *
          (1 + candidateIdWidth code.tiles.length)) + 1 := by
  intro howner
  simp [encodeOwner, howner,
    length_encodeRows_directionSlots code owner howner]
  omega

/-- A list of in-range owners has the uniform grouped-owner cost. -/
theorem length_encodeOwners (code : CanonicalTargetCode 2)
    (owners : List ℕ)
    (howners : ∀ owner ∈ owners, owner < code.tiles.length) :
    (encodeOwners code owners).length =
      owners.length *
        (ownerIdWidth code.tiles.length +
          4 * (1 + code.tiles.length *
            (1 + candidateIdWidth code.tiles.length)) + 1) := by
  induction owners with
  | nil => simp [encodeOwners]
  | cons owner owners ih =>
      have howner := howners owner (by simp)
      have htail : ∀ item ∈ owners, item < code.tiles.length := by
        intro item hitem
        exact howners item (by simp [hitem])
      simp only [encodeOwners, List.flatMap_cons, List.length_append,
        List.length_cons]
      rw [length_encodeOwner code owner howner]
      have ih' := ih htail
      simp only [encodeOwners] at ih'
      rw [ih']
      simp only [Nat.succ_mul]
      omega

/-- Exact token length of the corrected grouped Figure-13 stream. -/
theorem length_encode (code : CanonicalTargetCode 2) :
    (encode code).length =
      2 + code.tiles.length *
        (ownerIdWidth code.tiles.length +
          4 * (1 + code.tiles.length *
            (1 + candidateIdWidth code.tiles.length)) + 1) := by
  have howners : ∀ owner ∈ List.range code.tiles.length,
      owner < code.tiles.length := by
    intro owner howner
    exact List.mem_range.mp howner
  simp [encode,
    length_encodeOwners code (List.range code.tiles.length) howners]
  omega

/-- Every non-opening first token is rejected by the grouped syntax parser. -/
theorem parseSyntax_rejects_wrong_opener (code : CanonicalTargetCode 2)
    (first : Token) (rest : List Token) (hfirst : first ≠ .tableOpen) :
    parseSyntax code (first :: rest) = none := by
  cases first <;> simp_all [parseSyntax]

/-- Any nonempty suffix after a canonical final `F` is rejected. -/
theorem parseSyntax_rejects_trailing_suffix (code : CanonicalTargetCode 2)
    (suffix : List Token) (hsuffix : suffix ≠ []) :
    parseSyntax code (encode code ++ suffix) = none := by
  have howners : ∀ owner ∈ List.range code.tiles.length,
      owner < code.tiles.length := by
    intro owner howner
    exact List.mem_range.mp howner
  have hparse := parseOwners_encode_append code
    (List.range code.tiles.length) howners (.tableClose :: suffix)
  simp only [List.length_range] at hparse
  simp only [encode, List.cons_append, List.append_assoc, parseSyntax]
  simp only [List.nil_append]
  rw [hparse]
  cases suffix with
  | nil => exact False.elim (hsuffix rfl)
  | cons token suffix => rfl

end Tile.Construction.Encoding.BindingMatrix.SourceLayout
