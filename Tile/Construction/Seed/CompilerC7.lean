/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.Supertile
import Tile.Construction.Seed.TraceDecoder
import Tile.Simulation.ConstructiveImageSound

/-!
# The C7 compiler over an abstract platform

This module assembles the Section 4 compiler from the three pieces that are
now available: the grid layout (`Tile.Construction.Encoding.GridLayout`), the abstract platform
interface (`PlatformSpec`), and the seed supertile (`Tile.Construction.Seed.Supertile`).  It
supplies the paper's §4.2.8 macroblock decoder as a pair of
`Tile.Construction.Seed.TraceDecoder.TraceReaders`, emits the runtime `ProgramData`, and proves the
two validity contracts and hypothesis H0.

## The owner alphabet, and how the seed block decodes

`Tile.Construction.Seed.TraceDecoder.traceDecode` fires when some side owns the block centre *and*
that side's selection row has completed.  The seed supertile has no probe and
no selection row, yet it must decode to the target seed tile.  Rather than
special-casing the decoder, the side alphabet is widened by one element:

    Owner = seed | side s

The centre reader returns `Owner.seed` exactly when the centre cell carries
the special seed centre tile, and the selection reader on `Owner.seed` is the
*constant* function naming the target's seed tile id.  Both clauses are
trivially monotone and trivially symbol-invariant, so the whole extension
costs nothing, and `Tile.Construction.Seed.TraceDecoder`'s generic theorems apply unchanged.

## Why the selection reader reads the whole marker row, not just the mark

A `TraceReaders.selectionComplete` must be a *function* of the block content
and *monotone* under content extension.  "The unique entry carrying a
selection marker" is not monotone on its own: a second marker may appear
later, and "exactly one" is destroyed by extension.  "The least marked entry"
is not monotone either: a *smaller* marked entry may appear later.

The reader therefore reads a **fixed** cell family and only then names an
entry.  `rowComplete` demands that *every* marker cell of the row —
`markerCell (nT code) s j` for all `j : Fin (nT code)` — carry a definite mark
(`markAtEntry` is `some`), and that the row's completion cell
`doneCell code hn s` carry `P.selDone`.  Each clause is a *positive occupancy*
fact, so once `rowComplete` holds it holds under every extension, and the set
`tookIdx` of entries marked `took` can no longer change.  `selectionComplete`
then fires exactly when that set is a singleton `[j]`, and returns `j`.

So the value read is a mark pattern over a fixed family, not an encoded
number: there is no identification-bit column here, and no bit tiles.  The
selection gadget's obligation is correspondingly that a completed row leaves a
definite mark on every entry, `took` on exactly one of them, and the
completion tile on the row's last cell.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.CompilerC7

open Tile.ATAM
open Tile.Geometry
open Tile.Simulation
open Tile.Construction.Encoding.GridLayout
open Tile.Construction.Encoding.SideEncoder (Mark TargetTile tileAt)
open Tile.Construction.Encoding.TileSetEncoder (Side4)

/-- The widened side alphabet of the macroblock decoder: either the special
seed centre, or one of the four competing sides. -/
inductive Owner where
  /-- The block is the seed supertile. -/
  | seed
  /-- Side `s`'s probe owns the block centre. -/
  | side (s : Side4)
  deriving DecidableEq

variable (P : Tile.Construction.Platform.Spec)

/-! ## 1. Reading one cell of a macroblock -/

/-- The runtime symbol map only distinguishes platform members, so every
reader must be blind to foreign occupants.  This is the generic step: a read
that returns `none` on foreign tiles factors through the symbol vector. -/
theorem read_congr {α : Type} (f : Tile.Construction.Platform.Spec.Tile' P → Option α)
    (hf : ∀ t, t ∉ P.platform.tileSet → f t = none)
    (c₁ c₂ : Option (Tile.Construction.Platform.Spec.Tile' P))
    (h : P.index.symbolOf c₁ = P.index.symbolOf c₂) :
    c₁.bind f = c₂.bind f := by
  have hzero : ∀ c : Option (Tile.Construction.Platform.Spec.Tile' P),
      P.index.symbolOf c = 0 → c.bind f = none := by
    intro c hc
    rcases (P.index.symbolOf_eq_zero_iff c).mp hc with rfl | ⟨t, rfl, ht⟩
    · rfl
    · simpa using hf t ht
  by_cases hc₁ : P.index.symbolOf c₁ = 0
  · rw [hzero c₁ hc₁, hzero c₂ (h ▸ hc₁)]
  · rcases c₁ with _ | t₁
    · exact absurd rfl hc₁
    rcases c₂ with _ | t₂
    · exact absurd (h.trans (P.index.symbolOf_none)) hc₁
    by_cases ht₁ : t₁ ∈ P.platform.tileSet
    · by_cases ht₂ : t₂ ∈ P.platform.tileSet
      · rw [P.index.symbolOf_some_of_mem ht₁,
          P.index.symbolOf_some_of_mem ht₂] at h
        have hid := Fin.succ_injective _ h
        have : t₁ = t₂ := by
          have h₁ := P.index.tileOf_idOf ht₁
          have h₂ := P.index.tileOf_idOf ht₂
          rw [← h₁, ← h₂, hid]
        rw [this]
      · rw [P.index.symbolOf_some_of_notMem ht₂] at h
        exact absurd h hc₁
    · exact absurd (P.index.symbolOf_some_of_notMem ht₁) hc₁

/-- A positive read is permanent under content extension. -/
theorem read_mono {α : Type} (f : Tile.Construction.Platform.Spec.Tile' P → Option α)
    {c₁ c₂ : Option (Tile.Construction.Platform.Spec.Tile' P)}
    (h : ∀ t, c₁ = some t → c₂ = some t) {a : α}
    (ha : c₁.bind f = some a) : c₂.bind f = some a := by
  rcases c₁ with _ | t
  · exact absurd ha (by simp)
  · rw [h t rfl]
    exact ha

/-! ## 2. The two cell readings the decoder performs -/

/-- Which owner a centre tile names.  Foreign tiles and every unnamed
platform tile read as `none`. -/
def ownerOfTile (t : Tile.Construction.Platform.Spec.Tile' P) : Option Owner :=
  if t = P.seedCenter then some .seed
  else if t = P.ownerTile .N then some (.side .N)
  else if t = P.ownerTile .E then some (.side .E)
  else if t = P.ownerTile .S then some (.side .S)
  else if t = P.ownerTile .W then some (.side .W)
  else none

theorem ownerOfTile_of_notMem {t : Tile.Construction.Platform.Spec.Tile' P}
    (ht : t ∉ P.platform.tileSet) : ownerOfTile P t = none := by
  have h0 : t ≠ P.seedCenter := fun h => ht (h ▸ P.seedCenter_mem)
  have h1 : ∀ s : Side4, t ≠ P.ownerTile s := fun s h => ht (h ▸ P.ownerTile_mem s)
  simp only [ownerOfTile, if_neg h0, if_neg (h1 .N), if_neg (h1 .E),
    if_neg (h1 .S), if_neg (h1 .W)]

@[simp]
theorem ownerOfTile_seedCenter : ownerOfTile P P.seedCenter = some .seed := by
  simp [ownerOfTile]

/-- The mark a selection-row marker cell carries.  All three marks are read as
*positive occupancy* facts, which is what makes the row reading monotone. -/
def readMark (t : Tile.Construction.Platform.Spec.Tile' P) :
    Option Tile.Construction.Platform.Spec.SelMark :=
  if t = P.selMarkTile .took then some .took
  else if t = P.selMarkTile .held then some .held
  else if t = P.selMarkTile .miss then some .miss
  else none

theorem readMark_of_notMem {t : Tile.Construction.Platform.Spec.Tile' P}
    (ht : t ∉ P.platform.tileSet) : readMark P t = none := by
  have h0 : ∀ m : Tile.Construction.Platform.Spec.SelMark, t ≠ P.selMarkTile m :=
    fun m h => ht (h ▸ P.selMarkTile_mem m)
  simp only [readMark, if_neg (h0 .took), if_neg (h0 .held), if_neg (h0 .miss)]

/-- The selection row's completion signal. -/
def readDone (t : Tile.Construction.Platform.Spec.Tile' P) : Option Unit :=
  if t = P.selDone then some () else none

theorem readDone_of_notMem {t : Tile.Construction.Platform.Spec.Tile' P}
    (ht : t ∉ P.platform.tileSet) : readDone P t = none := by
  have h0 : t ≠ P.selDone := fun h => ht (h ▸ P.selDone_mem)
  simp only [readDone, if_neg h0]

/-! ## 3. The two block readers -/

variable (code : CanonicalTargetCode 2)

/-- The number of target tile types. -/
abbrev nT : ℕ := code.tiles.length

/-- One macroblock of the platform, at the layout's scale. -/
abbrev Blk := Blocks.Content 3 (scale (nT code)) (Tile.Construction.Platform.Spec.Tile' P)

/-- Read the cell of the block at a block-local layout position. -/
def readCell (content : Blk P code) (p : Position 3) :
    Option (Tile.Construction.Platform.Spec.Tile' P) :=
  content (Blocks.offset (scale (nT code)) p)

/-- **The centre reader.**  The block's centre cell names its owner: the
special seed centre, or the centre tile a winning probe placed. -/
def centerOwner (content : Blk P code) : Option Owner :=
  (readCell P code content (centerCell (nT code))).bind (ownerOfTile P)

theorem entriesPerSide_pos {n : ℕ} (hn : 0 < n) : 0 < entriesPerSide n := by
  simp only [entriesPerSide]
  omega

/-- The selection row's completion cell of side `s`: the last cell of the
row. -/
def doneCell (hn : 0 < nT code) (s : Side4) : Position 3 :=
  selRowCell (nT code) s
    ⟨entriesPerSide (nT code) - 1, by
      have := entriesPerSide_pos hn
      omega⟩

/-- The mark published at entry `j` of side `s`'s selection row. -/
def markAtEntry (content : Blk P code) (s : Side4) (j : Fin (nT code)) :
    Option Tile.Construction.Platform.Spec.SelMark :=
  (readCell P code content (markerCell (nT code) s j)).bind (readMark P)

/-- The entries whose marker cell says `took`. -/
def tookIdx (content : Blk P code) (s : Side4) : List (Fin (nT code)) :=
  (List.finRange (nT code)).filter
    fun j => markAtEntry P code content s j = some .took

/-- Side `s`'s selection row has completed: **every** marker cell of the row
carries a definite mark, and the row's completion cell carries the completion
tile.  Reading the whole fixed marker family — rather than hunting for the one
marked entry — is what makes the reader monotone: each clause is a positive
occupancy fact, so a completed reading is permanent. -/
def rowComplete (hn : 0 < nT code) (content : Blk P code) (s : Side4) : Prop :=
  (∀ j : Fin (nT code), (markAtEntry P code content s j).isSome = true) ∧
    (readCell P code content (doneCell code hn s)).bind (readDone P) = some ()

instance instDecidableRowComplete (hn : 0 < nT code) (content : Blk P code)
    (s : Side4) : Decidable (rowComplete P code hn content s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The target tile id of the code's seed placement. -/
def seedTargetId : ℕ := (code.seed.map Prod.snd).headD 0

/-- **The selection reader.**  On `Owner.seed` it is the constant naming the
target's seed tile; on a compass side it is the unique entry whose marker cell
says `took`, once the row has completed. -/
def selectionComplete (content : Blk P code) : Owner → Option (Fin (nT code))
  | .seed => if h : seedTargetId code < nT code then some ⟨_, h⟩ else none
  | .side s =>
      if hn : 0 < nT code then
        if rowComplete P code hn content s then
          match tookIdx P code content s with
          | [j] => some j
          | _ => none
        else none
      else none

/-! ## 4. The reader obligations -/

theorem markAtEntry_mono {small large : Blk P code}
    (hsub : Configuration.IsSubconfiguration small large) (s : Side4)
    (j : Fin (nT code)) {m : Tile.Construction.Platform.Spec.SelMark}
    (h : markAtEntry P code small s j = some m) :
    markAtEntry P code large s j = some m :=
  read_mono P (readMark P) (fun t ht => hsub _ t ht) h

theorem markAtEntry_eq (hn : 0 < nT code) {small large : Blk P code}
    (hsub : Configuration.IsSubconfiguration small large) (s : Side4)
    (h : rowComplete P code hn small s) (j : Fin (nT code)) :
    markAtEntry P code large s j = markAtEntry P code small s j := by
  rcases hm : markAtEntry P code small s j with _ | m
  · have hi := h.1 j
    rw [hm] at hi
    exact absurd hi (by simp)
  · rw [markAtEntry_mono P code hsub s j hm]

theorem rowComplete_mono (hn : 0 < nT code) {small large : Blk P code}
    (hsub : Configuration.IsSubconfiguration small large) (s : Side4)
    (h : rowComplete P code hn small s) : rowComplete P code hn large s := by
  refine ⟨fun j => ?_,
    read_mono P (readDone P) (fun t ht => hsub _ t ht) h.2⟩
  rw [markAtEntry_eq P code hn hsub s h j]
  exact h.1 j

theorem tookIdx_mono (hn : 0 < nT code) {small large : Blk P code}
    (hsub : Configuration.IsSubconfiguration small large) (s : Side4)
    (h : rowComplete P code hn small s) :
    tookIdx P code large s = tookIdx P code small s := by
  refine List.filter_congr fun j _ => ?_
  rw [markAtEntry_eq P code hn hsub s h j]

theorem centerOwner_mono {small large : Blk P code}
    (hsub : Configuration.IsSubconfiguration small large) (o : Owner)
    (h : centerOwner P code small = some o) :
    centerOwner P code large = some o :=
  read_mono P (ownerOfTile P) (fun t ht => hsub _ t ht) h

theorem selectionComplete_mono {small large : Blk P code}
    (hsub : Configuration.IsSubconfiguration small large) (o : Owner)
    (i : Fin (nT code)) (h : selectionComplete P code small o = some i) :
    selectionComplete P code large o = some i := by
  cases o with
  | seed => exact h
  | side s =>
      simp only [selectionComplete] at h ⊢
      split at h
      · next hn =>
          rw [dif_pos hn]
          split at h
          · next hrow =>
              rw [if_pos (rowComplete_mono P code hn hsub s hrow),
                tookIdx_mono P code hn hsub s hrow]
              exact h
          · exact absurd h (by simp)
      · exact absurd h (by simp)

theorem readCell_congr {c₁ c₂ : Blk P code}
    (h : ∀ cell, P.index.symbolOf (c₁ cell) = P.index.symbolOf (c₂ cell))
    (p : Position 3) :
    P.index.symbolOf (readCell P code c₁ p)
      = P.index.symbolOf (readCell P code c₂ p) := h _

theorem centerOwner_symbols (c₁ c₂ : Blk P code)
    (h : ∀ cell, P.index.symbolOf (c₁ cell) = P.index.symbolOf (c₂ cell)) :
    centerOwner P code c₁ = centerOwner P code c₂ :=
  read_congr P (ownerOfTile P) (fun _ ht => ownerOfTile_of_notMem P ht) _ _
    (readCell_congr P code h _)

theorem selectionComplete_symbols (c₁ c₂ : Blk P code)
    (h : ∀ cell, P.index.symbolOf (c₁ cell) = P.index.symbolOf (c₂ cell)) :
    selectionComplete P code c₁ = selectionComplete P code c₂ := by
  have hmark : ∀ (s : Side4) (j : Fin (nT code)),
      markAtEntry P code c₁ s j = markAtEntry P code c₂ s j := by
    intro s j
    exact read_congr P (readMark P) (fun _ ht => readMark_of_notMem P ht) _ _
      (readCell_congr P code h _)
  have hdone : ∀ (hn : 0 < nT code) (s : Side4),
      (readCell P code c₁ (doneCell code hn s)).bind (readDone P)
        = (readCell P code c₂ (doneCell code hn s)).bind (readDone P) := by
    intro hn s
    exact read_congr P (readDone P) (fun _ ht => readDone_of_notMem P ht) _ _
      (readCell_congr P code h _)
  funext o
  cases o with
  | seed => rfl
  | side s =>
      simp only [selectionComplete]
      by_cases hn : 0 < nT code
      · rw [dif_pos hn, dif_pos hn]
        have hrow : rowComplete P code hn c₁ s ↔ rowComplete P code hn c₂ s := by
          unfold rowComplete
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨fun j => by rw [← hmark s j]; exact h1 j,
              by rw [← hdone hn s]; exact h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨fun j => by rw [hmark s j]; exact h1 j,
              by rw [hdone hn s]; exact h2⟩
        have htook : tookIdx P code c₁ s = tookIdx P code c₂ s :=
          List.filter_congr fun j _ => by rw [hmark s j]
        by_cases hr : rowComplete P code hn c₁ s
        · rw [if_pos hr, if_pos (hrow.mp hr), htook]
        · rw [if_neg hr, if_neg fun hc => hr (hrow.mpr hc)]
      · rw [dif_neg hn, dif_neg hn]

/-- **The paper's macroblock trace readers on the C7 grid.** -/
def readers : Tile.Construction.Seed.TraceDecoder.TraceReaders P.index (scale (nT code)) code Owner
    where
  centerOwner := centerOwner P code
  selectionComplete := selectionComplete P code
  centerOwner_mono := fun hsub s h => centerOwner_mono P code hsub s h
  selectionComplete_mono := fun hsub s i h =>
    selectionComplete_mono P code hsub s i h
  centerOwner_symbols := centerOwner_symbols P code
  selectionComplete_symbols := selectionComplete_symbols P code

/-! ## 5. The Figure 13 marks of the target's seed tile, without `hcode` -/

/-- Validity-free form of `Tile.Construction.Encoding.SideEncoder.Binds`.  The packaged system's
glue is definitionally the code's glue physics, so this is the same proposition with
the validity witness erased — which is what a *total* compiler map needs. -/
def BindsT (t' t : TargetTile code) (e : Direction 2) : Prop :=
  0 < bondStrength code.gluePhysics.interactionLaw t t' e

instance instDecidableBindsT (t' t : TargetTile code) (e : Direction 2) :
    Decidable (BindsT code t' t e) := Nat.decLt _ _

/-- Validity-free form of `Tile.Construction.Encoding.SideEncoder.LaterBinds`. -/
def LaterBindsT (t' : TargetTile code) (e : Direction 2)
    (j : Fin code.tiles.length) : Prop :=
  ∃ k : Fin code.tiles.length, j < k ∧ BindsT code t' (tileAt code k) e

instance instDecidableLaterBindsT (t' : TargetTile code) (e : Direction 2)
    (j : Fin code.tiles.length) : Decidable (LaterBindsT code t' e j) :=
  inferInstanceAs (Decidable (∃ k : Fin code.tiles.length,
    j < k ∧ BindsT code t' (tileAt code k) e))

/-- Validity-free form of `Tile.Construction.Encoding.SideEncoder.markAt`. -/
def markT (t' : TargetTile code) (e : Direction 2)
    (j : Fin code.tiles.length) : Mark :=
  if BindsT code t' (tileAt code j) e then
    if LaterBindsT code t' e j then Mark.y else Mark.f
  else Mark.n

/-- The total mark function is the paper's, on every valid code. -/
theorem markT_eq_markAt (hcode : code.Valid) (t' : TargetTile code)
    (e : Direction 2) (j : Fin code.tiles.length) :
    markT code t' e j = Tile.Construction.Encoding.SideEncoder.markAt code hcode t' e j := rfl

/-- The target tile the code's seed places. -/
def seedTargetTile : TargetTile code := code.tileOfId (seedTargetId code)

/-- The Figure 13 mark of entry `j` of the superside the seed writes on its
side `s`.

The side is `s.opp`, not `s`.  By `Tile.Construction.Encoding.GridLayout.neighbour_superside`, the
seed's side-`s` output row writes the *neighbour's* side-`s.opp` input word, and by
the orientation of `Tile.Construction.Encoding.SideEncoder.Binds` a block reading its side-`t` word
needs `bindingSet` of its neighbour's tile across `dir t`.  Here that neighbour is
the seed block, so the list is `bindingSet seedTile (dir s.opp)` — whose face
of the seed tile is `(dir s.opp).opposite = dir s`, the literal "side `s` of
the seed tile". -/
def markOf (s : Side4) (j : Fin (nT code)) : Mark :=
  markT code (seedTargetTile code) (Side4.dir s.opp) j

/-- §4.2.6's literal wording, "each side of `s` which has a glue": side `s` of
the target's seed tile carries a glue of positive strength.  This is *not* the
condition the compiler uses — see `writesSide`. -/
def hasGlue (s : Side4) : Bool :=
  match seedTargetTile code (Side4.dir s) with
  | none => false
  | some g => decide (0 < code.gluePhysics.strength g)

theorem bond_pos_right {Label : Type} [DecidableEq Label]
    (G : GluePhysics Label) {a b : GluePort Label} (h : 0 < G.bond a b) :
    ∃ g, b = some g ∧ 0 < G.strength g := by
  cases a with
  | none => simp [GluePhysics.bond] at h
  | some a =>
      cases b with
      | none => simp [GluePhysics.bond] at h
      | some b =>
          simp only [GluePhysics.bond] at h
          by_cases hab : a = b
          · subst hab
            rw [if_pos rfl] at h
            exact ⟨a, rfl, h⟩
          · simp [hab] at h

/-- **The paper's condition is the weaker one.**  If any target tile can bind
to the seed tile across side `s` — i.e. the Figure 13 list the seed writes on
that side is not all-`n` — then that side carries a glue, so the seed writes
it.  The converse fails: a side may carry a glue that no inventory tile
matches, and the seed then writes an all-`n` superside there. -/
theorem hasGlue_of_bindingSet_nonempty (hcode : code.Valid) (s : Side4)
    (h : (Tile.Construction.Encoding.SideEncoder.bindingSet code hcode (seedTargetTile code)
      (Side4.dir s.opp)).Nonempty) :
    hasGlue code s = true := by
  obtain ⟨t, ht⟩ := h
  have h0 := ((Tile.Construction.Encoding.SideEncoder.mem_bindingSet code hcode _ _ t).mp ht).2
  have hopp : (Side4.dir s.opp).opposite = Side4.dir s := by
    rw [Side4.dir_opp, Direction.opposite_opposite]
  have hb : 0 < code.gluePhysics.bond (t (Side4.dir s.opp))
      (seedTargetTile code (Side4.dir s)) := by
    rw [Tile.Construction.Encoding.SideEncoder.binds_iff] at h0
    rw [bondStrength, hopp] at h0
    exact h0
  obtain ⟨g, hg, hgs⟩ := bond_pos_right code.gluePhysics hb
  simp only [hasGlue, hg, decide_eq_true_eq]
  exact hgs

/-- **The condition the compiler actually uses.**  §4.2.6's "each side which
has a glue" is a slip.  The output layer's own rule (§4.2.5) terminates a
superside all of whose entries are marked `n`, and the selection row assumes
every input superside carries an `f`.  So the real condition is that the
Figure 13 list the seed writes on that side is nonempty, i.e. carries an `f`.

It differs from `hasGlue` exactly on a *dead* glue — positive strength, but no
inventory tile matches it.  Writing an all-`n` superside there is not inert:
it starts a probe in the neighbouring block, which wins that block's empty
competition and owns its centre, so the block never decodes even though a
legitimate superside may arrive later from another side.  The simulator then
has a terminal assembly whose image is not terminal in the target, breaking
the equivalent-productions clause. -/
def writesSide (s : Side4) : Bool :=
  decide (∃ j : Fin (nT code), markOf code s j = Mark.f)

/-- The compiler writes side `s` exactly when something can bind there. -/
theorem writesSide_iff_bindingSet (hcode : code.Valid) (s : Side4) :
    writesSide code s = true ↔
      (Tile.Construction.Encoding.SideEncoder.bindingSet code hcode (seedTargetTile code)
        (Side4.dir s.opp)).Nonempty := by
  rw [writesSide, decide_eq_true_eq]
  exact Tile.Construction.Encoding.SideEncoder.exists_f_iff code hcode (seedTargetTile code)
    (Side4.dir s.opp)

/-- The condition the compiler uses implies §4.2.6's literal one, and is
strictly stronger. -/
theorem hasGlue_of_writesSide (hcode : code.Valid) (s : Side4)
    (h : writesSide code s = true) : hasGlue code s = true :=
  hasGlue_of_bindingSet_nonempty code hcode s
    ((writesSide_iff_bindingSet code hcode s).mp h)

/-! ## 6. The emitted program -/

/-- The emitted macroblock scale predecessor. -/
def scalePred : ℕ := 8 * sideCols (nT code)

/-- The emitted seed placement list. -/
def seedPlacements : List SeedPlacementCode :=
  Tile.Construction.Seed.Supertile.seedPlacements (nT code) P (markOf code) (writesSide code)

/-- **The C7 compiler's data map.**  Everything is a fixed function of the
first-order target code: the scale is the layout's, the seed is the seed
supertile, and the decoder table is the compiled trace-reader table. -/
def compile (code : CanonicalTargetCode 2) : ProgramData :=
  Tile.Construction.Seed.TraceDecoder.traceProgram P.index (scalePred code) (readers P code)
    (seedPlacements P code)

@[simp]
theorem compile_scale : (compile P code).scale = scale (nT code) := rfl

@[simp]
theorem compile_seed :
    (compile P code).seed = seedPlacements P code := rfl

/-- **Seed validity of the emitted program.** -/
theorem seedValid : (compile P code).SeedValid P.index 1 :=
  Tile.Construction.Seed.Supertile.seedValid (nT code) P (markOf code) (writesSide code) rfl

/-- **Decoder validity of the emitted program.** -/
theorem decoderValid : (compile P code).DecoderValid P.index code :=
  Tile.Construction.Seed.TraceDecoder.traceProgram_decoderValid P.index (scalePred code)
    (readers P code) (seedPlacements P code)

/-- The emitted seed decodes to the seed supertile of `Tile.Construction.Seed.Supertile`. -/
theorem compile_decodeSeed :
    (compile P code).decodeSeed P.index
      = Tile.Construction.Seed.Supertile.rawSeed (nT code) P (markOf code) (writesSide code) :=
  ProgramData.decodeSeed_eq_of_seed_eq (d := 3) P.index (second :=
    ProgramData.mk 0 (seedPlacements P code) []) rfl

/-! ## 7. Reading a block off the grid -/

theorem centerCell_inBox (n : ℕ) : InBox n (centerCell n) := by
  have hmid := mid_eq n
  have hpos := Tile.Construction.Seed.Supertile.mid_pos n
  simp only [centerCell, InBox, physicalDepth, pt_apply_zero, pt_apply_one,
    pt_apply_two, zProbe]
  omega

/-- The block-local offset of a cell is unchanged by translating it into any
block: the block origin is an exact multiple of the edge length. -/
theorem offset_absCell (n : ℕ) (b : Position 2) (p : Position 3) :
    Blocks.offset (scale n) (absCell n b p) = Blocks.offset (scale n) p := by
  funext i
  apply Fin.ext
  have hcast : ((Blocks.offset (scale n) (absCell n b p) i : ℕ) : ℤ)
      = ((Blocks.offset (scale n) p i : ℕ) : ℤ) := by
    rw [Blocks.offset_coe, Blocks.offset_coe]
    change (absCell n b p i) % Blocks.scaleInt (scale n)
      = (p i) % Blocks.scaleInt (scale n)
    rw [scaleInt_scale]
    fin_cases i
    · change (side n * b 0 + p 0) % side n = p 0 % side n
      rw [add_comm]
      exact Int.add_mul_emod_self_left _ _ _
    · change (side n * b 1 + p 1) % side n = p 1 % side n
      rw [add_comm]
      exact Int.add_mul_emod_self_left _ _ _
    · change (0 + p 2) % side n = p 2 % side n
      rw [zero_add]
  exact_mod_cast hcast

/-- **Reading a declared cell of block `b` off the grid.** -/
theorem extract_absCell (n : ℕ) (raw : RawAssembly 3 (GluePort P.Label))
    (b : Position 2) (p : Position 3) (hp : InBox n p) :
    Blocks.extract (scale n) raw (Tile.Construction.Encoding.GridLayout.slice.embed b)
        (Blocks.offset (scale n) p) = raw (absCell n b p) := by
  calc Blocks.extract (scale n) raw (Tile.Construction.Encoding.GridLayout.slice.embed b)
        (Blocks.offset (scale n) p)
      = raw (Blocks.cellOf (scale n) (Tile.Construction.Encoding.GridLayout.slice.embed b)
          (Blocks.offset (scale n) p)) := rfl
    _ = raw (Blocks.cellOf (scale n)
          (Blocks.blockIndex (scale n) (absCell n b p))
          (Blocks.offset (scale n) (absCell n b p))) := by
        rw [blockIndex_abs n b p hp, offset_absCell]
    _ = raw (absCell n b p) := by rw [Blocks.cellOf_address]

/-- Reading the seed block's centre cell off the grid. -/
theorem extract_centre (raw : RawAssembly 3 (GluePort P.Label))
    (q : Position 2) :
    readCell P code (Blocks.extract (compile P code).scale raw
        (Tile.Construction.Encoding.GridLayout.slice.embed q)) (centerCell (nT code))
      = raw (absCell (nT code) q (centerCell (nT code))) :=
  extract_absCell P (nT code) raw q (centerCell (nT code))
    (centerCell_inBox (nT code))

theorem centerOwner_extract (raw : RawAssembly 3 (GluePort P.Label))
    (q : Position 2) :
    centerOwner P code (Blocks.extract (compile P code).scale raw
        (Tile.Construction.Encoding.GridLayout.slice.embed q))
      = (raw (absCell (nT code) q (centerCell (nT code)))).bind
          (ownerOfTile P) :=
  congrArg (fun c => Option.bind c (ownerOfTile P))
    (extract_centre P code raw q)

/-- The compiled decoder table reads exactly the trace window. -/
theorem compile_decoder :
    (compile P code).decoder
      = Tile.Construction.Seed.TraceDecoder.traceRows P.index (compile P code).scale
          (readers P code) :=
  Tile.Construction.Seed.TraceDecoder.traceProgram_decoder P.index (scalePred code) (readers P code)
    (seedPlacements P code)

theorem decodeBlock_eq
    (content : Blocks.Content 3 (compile P code).scale
      (Tile.Construction.Platform.Spec.Tile' P)) :
    (compile P code).decodeBlock P.index code content
      = (Tile.Construction.Seed.TraceDecoder.traceDecode (readers P code) content).map
          (Tile.Construction.Seed.TraceDecoder.decodedTile code) :=
  Tile.Construction.Seed.TraceDecoder.decodeBlock_trace (program := compile P code) (readers P code)
    (compile_decoder P code) content

theorem traceDecode_extract (raw : RawAssembly 3 (GluePort P.Label))
    (q : Position 2) :
    Tile.Construction.Seed.TraceDecoder.traceDecode (readers P code)
        (Blocks.extract (compile P code).scale raw
            (Tile.Construction.Encoding.GridLayout.slice.embed q))
      = (raw (absCell (nT code) q (centerCell (nT code)))).bind
          (fun t => (ownerOfTile P t).bind
            (selectionComplete P code
              (Blocks.extract (compile P code).scale raw
                (Tile.Construction.Encoding.GridLayout.slice.embed q)))) := by
  change (centerOwner P code _).bind _ = _
  rw [centerOwner_extract P code raw q]
  cases raw (absCell (nT code) q (centerCell (nT code))) <;> rfl

/-! ## 8. H0: the seed block decodes to the target seed tile -/

/-- The paper's scope for the seed: a single target tile at the origin. -/
def Admissible (code : CanonicalTargetCode 2) : Prop :=
  ∃ tid : ℕ, code.seed = [(⟨[0, 0]⟩, tid)]

theorem absCell_zero (n : ℕ) (p : Position 3) : absCell n 0 p = p := by
  refine pos_ext ?_ ?_ ?_ <;>
    simp only [absCell, blockOrigin, Position.translate_apply, pt_apply_zero,
      pt_apply_one, pt_apply_two, Pi.zero_apply, mul_zero, zero_add]

/-- Only the seed block's centre cell is occupied: every other block's centre
is vacant in the placed seed. -/
theorem seedPos_ne_other_centre (n : ℕ) (b : Position 2) (hb : b ≠ 0)
    (c : Tile.Construction.Seed.Supertile.SeedCell n) :
    Tile.Construction.Seed.Supertile.seedPos n c ≠ absCell n b (centerCell n) := by
  have habs : absCell n b (centerCell n)
      = pt (side n * b 0 + mid n) (side n * b 1 + mid n) 0 := by
    refine pos_ext ?_ ?_ ?_ <;> rfl
  have hside := side_ge_six n
  intro h
  rw [habs] at h
  cases c with
  | stem k =>
      simp only [Tile.Construction.Seed.Supertile.seedPos, pt_eq_iff] at h
      obtain ⟨h0, h1, -⟩ := h
      apply hb
      have hb0 : b 0 = 0 := by
        rcases mul_eq_zero.mp (by omega : side n * b 0 = 0) with hz | hz
        · omega
        · exact hz
      have hb1 : b 1 = 0 := by
        rcases mul_eq_zero.mp (by omega : side n * b 1 = 0) with hz | hz
        · omega
        · exact hz
      funext i
      fin_cases i
      · exact hb0
      · exact hb1
  | radial s k =>
      exfalso
      cases s <;>
        (simp only [Tile.Construction.Seed.Supertile.seedPos, pt_eq_iff, zStrip] at h; omega)
  | band s k =>
      exfalso
      cases s <;>
        (simp only [Tile.Construction.Seed.Supertile.seedPos, pt_eq_iff, zStrip] at h; omega)

theorem decode_origin :
    (PositionCode.mk [0, 0]).decode 2 = (0 : Position 2) := by
  funext i
  fin_cases i <;> rfl

theorem seedTargetId_lt (hadm : Admissible code) (hcode : code.Valid) :
    seedTargetId code < nT code := by
  obtain ⟨tid, hs⟩ := hadm
  have hmem : (⟨[0, 0]⟩, tid) ∈ code.seed := by rw [hs]; simp
  have hlt := hcode.tileId_lt _ hmem
  simpa [seedTargetId, hs] using hlt

theorem code_decodeSeed_apply (hadm : Admissible code) (q : Position 2) :
    code.decodeSeed q =
      if q = 0 then some (code.tileOfId (seedTargetId code)) else none := by
  obtain ⟨tid, hs⟩ := hadm
  have hid : seedTargetId code = tid := by simp [seedTargetId, hs]
  simp only [CanonicalTargetCode.decodeSeed, hs, List.find?_cons,
    List.find?_nil, decode_origin, hid]
  by_cases hq : q = 0
  · subst hq
    simp
  · simp [Ne.symm hq, hq]

theorem decodedTile_eq (tid : ℕ) (h : tid < nT code) :
    Tile.Construction.Seed.TraceDecoder.decodedTile code ⟨tid, h⟩ = code.tileOfId tid := by
  simp only [Tile.Construction.Seed.TraceDecoder.decodedTile, CanonicalTargetCode.tileOfId]
  congr 1
  rw [List.getD_eq_getElem _ _ h]

/-- **H0.**  The compiled program's decoded seed represents exactly the
target's decoded seed: the seed block decodes to the target's seed tile, and
every other block decodes to `none`. -/
theorem seed_decodes (hadm : Admissible code) (hcode : code.Valid) :
    ((compile P code).representation P.index code
        (decoderValid P code)).represented Tile.Construction.Encoding.GridLayout.slice
        ((compile P code).decodeSeed P.index) = code.decodeSeed := by
  have hlt := seedTargetId_lt code hadm hcode
  funext q
  rw [Blocks.Representation.represented_apply,
    ProgramData.representation_decode, decodeBlock_eq P code,
    compile_decodeSeed, traceDecode_extract P code _ q,
    code_decodeSeed_apply code hadm q]
  by_cases hq : q = 0
  · subst hq
    rw [absCell_zero]
    have hseed : Tile.Construction.Seed.Supertile.rawSeed (nT code) P (markOf code)
        (writesSide code) (centerCell (nT code)) = some P.seedCenter :=
      Tile.Construction.Seed.Supertile.rawSeed_apply (nT code) P (markOf code) (writesSide code)
        (c := Tile.Construction.Seed.Supertile.centre (nT code)) rfl
    rw [hseed, if_pos rfl]
    simp only [Option.bind_some, ownerOfTile_seedCenter, selectionComplete,
      dif_pos hlt, Option.map_some]
    rw [decodedTile_eq code (seedTargetId code) hlt]
  · have hnone : Tile.Construction.Seed.Supertile.rawSeed (nT code) P (markOf code)
      (writesSide code)
        (absCell (nT code) q (centerCell (nT code))) = none :=
      Tile.Construction.Seed.Supertile.rawSeed_eq_none (nT code) P (markOf code) (writesSide code)
        (fun c _ => seedPos_ne_other_centre (nT code) q hq c)
    rw [hnone, if_neg hq]
    rfl

/-! ## 9. The decoded seed witness -/

/-- The target-side witness `ConstructiveImageSound` needs for the seed: the
represented image of the compiled seed is the target's own producible seed
state. -/
theorem decodedSeedWitness (hadm : Admissible code) (hcode : code.Valid) :
    ConstructiveImageSound.DecodedSeedWitness
      ((compile P code).representation P.index code (decoderValid P code))
      Tile.Construction.Encoding.GridLayout.slice
      ((compile P code).system P.index 1 Nat.one_pos (seedValid P code))
      (code.system hcode) := by
  exact ⟨(code.system hcode).seedState, System.seed_producible _,
    (seed_decodes P code hadm hcode).symm⟩

/-! ## 10. The compiler record -/

/-- `Simulation.ProgramAdequate` minus its `simulates` field: everything about
the emitted program that does not mention the simulator's dynamics. -/
structure SeedAdequate (P : Tile.Construction.Platform.Spec) (code : CanonicalTargetCode 2)
    (program : ProgramData) : Prop where
  /-- The emitted seed is a legal stable temperature-one simulator seed. -/
  seedValid : program.SeedValid P.index 1
  /-- The emitted decoder table is complete, in range, and monotone. -/
  decoderValid : program.DecoderValid P.index code
  /-- H0: the emitted seed represents exactly the target's decoded seed. -/
  seed_decodes :
    (program.representation P.index code decoderValid).represented
      Tile.Construction.Encoding.GridLayout.slice (program.decodeSeed P.index) = code.decodeSeed

/-- The `Simulation.ExecutableCompiler` record minus `simulates` (and minus
the `Computable` certificate, which is unavailable over an *abstract*
platform: `compile` routes tile names through `PlatformTileIndex.idOf`, a
`Fintype.choose` over an inventory with no first-order presentation). -/
structure PartialCompiler (P : Tile.Construction.Platform.Spec) where
  /-- The literal first-order data map. -/
  compile : CanonicalTargetCode 2 → ProgramData
  /-- Correctness on every admissible valid code, minus `simulates`. -/
  correct : ∀ code, Admissible code → code.Valid →
    SeedAdequate P code (compile code)

/-- **The C7 compiler.** -/
def c7Compiler : PartialCompiler P where
  compile := compile P
  correct := fun code hadm hcode =>
    { seedValid := seedValid P code
      decoderValid := decoderValid P code
      seed_decodes := seed_decodes P code hadm hcode }

/-! ## 11. Axiom audit -/

section Audit

#print axioms decoderValid
#print axioms seedValid
#print axioms seed_decodes
#print axioms decodedSeedWitness
#print axioms c7Compiler
#print axioms markT_eq_markAt
#print axioms hasGlue_of_bindingSet_nonempty
#print axioms writesSide_iff_bindingSet
#print axioms hasGlue_of_writesSide

end Audit

end Tile.Construction.Seed.CompilerC7
