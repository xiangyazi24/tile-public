/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.PlatformIndex
import Tile.Construction.Encoding.TileSetEncoder
import Tile.Construction.Seed.SocketAlphabet
import Tile.Construction.Seed.SiteGeometry

/-!
# The abstract C7 platform specification

The Section 4 compiler places, and its macroblock decoder reads, a small
fixed family of *named* platform tiles: the fixture blocker that writes a bit
geometrically, the spoke that wires the seed supertile together, the special
seed centre, the four centre tiles a winning probe places, the selection
marker, the selection-row completion tile, the two identification bit tiles,
and the three superside mark tiles of Figure 13.

This module fixes exactly that interface and nothing else.  A `PlatformSpec`
is an abstract platform (glue physics and inventory), its runtime numbering,
and a `Named`-indexed family of inventory tiles which is injective — that
single field is the "pairwise distinct" clause of every named tile at once.
Glue values are deliberately invisible here, with one exception: the seed
supertile has to be *stable at temperature one*, which by
`ATAM.stable_one_of_bindingConnected` is exactly positive-bond connectivity of
the placed fixture, and no amount of geometry can produce that from nothing.

That hypothesis used to be a single field `seedBond`, indexed by an inductive
`SeedBondSpec` listing five (tile, tile, direction) triples.  ERRATA F5 records
why it had to go: three of its clauses bond a tile to *a copy of itself* in a
fixed direction, so any platform satisfying them grows an unbounded column or
ray out of its own seed, and the launch discipline is refuted outright.  What
replaces it is the boundary-pattern interface below: the seed places at each
cell the tile of that cell's own six-face pattern (`seedTemplate`, decorated by
`seedMarkedTile`), two internal faces stick (`seedTemplate_bond`), and a
terminal cell is blank outward, so there is nothing to extend.

Everything else about the dynamics — what the transducer rows do, which glues
the probes carry, how the selection automaton runs — is outside this file and
belongs to the gadget layer, which will instantiate this record.
-/

set_option autoImplicit false

namespace Tile.Construction.Platform.Spec

open Tile.ATAM
open Tile.Geometry
open Tile.Simulation
open Tile.Construction.Encoding.SideEncoder (Mark)
open Tile.Construction.Encoding.TileSetEncoder (Side4)
open Tile.Construction.Seed.ContainedGrowth
  (a62_Label a62_template a62_cap a62_stock a62_stock_receiver)

/-- What one entry of a completed selection row did, as published at its
`markerCell`.  The selection gadget always fills every `markerCell`, with
`took` at the selected entry and `held`/`miss` elsewhere; that is what makes
the decoder's row reading monotone. -/
inductive SelMark
  /-- This entry took the selection. -/
  | took
  /-- The row was already holding a selection when it passed this entry. -/
  | held
  /-- This entry did not match. -/
  | miss
  deriving DecidableEq

/-- The names of the platform tiles the compiler places or reads.  Making the
named family a function out of this index type turns "the named tiles are
pairwise distinct" into a single injectivity field. -/
inductive Named
  /-- The fixture blocker: occupancy-only filler of a written superside. -/
  | blocker
  /-- The seed spoke, wiring a written superside to the seed centre. -/
  | spoke
  /-- The special seed centre tile, which the decoder maps to the seed tile. -/
  | seedCenter
  /-- The mark a completed selection row leaves at each entry. -/
  | selMark (m : SelMark)
  /-- The tile a completed selection row leaves at its completion cell. -/
  | selDone
  /-- The centre tile the winning probe of side `s` places. -/
  | owner (s : Side4)
  /-- The identification bit tile carrying bit `b`. -/
  | bit (b : Bool)
  /-- The superside tile carrying Figure 13's mark `m`. -/
  | mark (m : Mark)
  deriving DecidableEq

/-- The face of a band cell reserved for its Figure 13 payload.  Band cells lie
in the top plane of the strip and the seed places nothing above them, so this
face is free; reserving it is what lets the repaired boundary-pattern tiles
carry target-dependent data without carrying a role. -/
def seedUp : Direction 3 := ⟨2, .positive⟩

/-- The tiles a written superside band carries: the fixture blocker at the
filler cells, and a Figure 13 mark tile at each superside entry. -/
def IsBandTile {Label : Type} (tile : Named → TileType 3 (GluePort Label))
    (t : TileType 3 (GluePort Label)) : Prop :=
  t = tile .blocker ∨ ∃ m : Mark, t = tile (.mark m)

/-- The abstract C7 platform: an aTAM platform at temperature one, a runtime
numbering of its inventory, and the named tile family the compiler uses. -/
structure _root_.Tile.Construction.Platform.Spec where
  /-- The platform's glue alphabet. -/
  Label : Type
  /-- Decidable equality of the glue alphabet. -/
  labelDecEq : DecidableEq Label
  /-- The fixed simulator platform: glue physics together with the inventory. -/
  platform : @TilePlatform 3 Label labelDecEq
  /-- The runtime numbering of the inventory. -/
  index : @PlatformTileIndex 3 Label labelDecEq platform
  /-- The advertised operating temperature. -/
  temperature : ℕ
  /-- The paper's class is temperature one. -/
  temperature_one : temperature = 1
  /-- The named tiles the compiler places or reads. -/
  tile : Named → TileType 3 (GluePort Label)
  /-- Every named tile is a platform inventory member. -/
  tile_mem : ∀ k, tile k ∈ platform.tileSet
  /-- The named tiles are pairwise distinct. -/
  tile_injective : Function.Injective tile
  /-- The physical marker tile used by the selection row placed on side `s`.
  A fixed-orientation aTAM tile has to turn with the row, so the four sides
  cannot in general share the single legacy name `tile (.selMark m)`. -/
  sideSelMark : Side4 → SelMark → TileType 3 (GluePort Label)
  /-- The physical successful-completion tile used by the row on side `s`. -/
  sideSelDone : Side4 → TileType 3 (GluePort Label)
  /-- Every side-specific marker is stocked by the platform. -/
  sideSelMark_mem : ∀ s m, sideSelMark s m ∈ platform.tileSet
  /-- Every side-specific completion tile is stocked by the platform. -/
  sideSelDone_mem : ∀ s, sideSelDone s ∈ platform.tileSet
  /-- A physical marker tile determines both its side orientation and its
  decision. -/
  sideSelMark_injective :
    Function.Injective (fun sm : Side4 × SelMark => sideSelMark sm.1 sm.2)
  /-- A physical completion tile determines its side orientation. -/
  sideSelDone_injective : Function.Injective sideSelDone
  /-- No physical marker is a physical completion tile. -/
  sideSelMark_ne_done : ∀ s m s', sideSelMark s m ≠ sideSelDone s'
  /-- **The repaired seed interface.**  The seven socket labels of
  `Tile/Construction/Seed/SocketAlphabet.lean`, embedded in this platform's
  glue alphabet.  `seedEncode none` is the internal identity shared by every
  face that looks at another placed seed cell; `seedEncode (some e)` is the
  outward socket a declared port opens along `e`. -/
  seedEncode : a62_Label → Label
  /-- Distinct socket labels stay distinct in the platform's alphabet. -/
  seedEncode_injective : Function.Injective seedEncode
  /-- Every socket label actually sticks. -/
  seedStrength_pos : ∀ l, 0 < platform.glue.strength (seedEncode l)
  /-- **The seed's centre meets the cell above it.**  The repaired seed places
  the platform's own `seedCenter` at the base of the stem -- that is what the
  block decoder reads to recognize the seed macroblock -- and a pattern tile
  one plane above.  This single face equation is everything the two need of
  each other, and, unlike the refuted `SeedBondSpec.stemUp`, it is not a bond
  of a tile with a copy of itself, so no column can grow out of it.

  A platform that also wants its centre tile *sealed* on the other five faces
  asks for `tile .seedCenter = seedTemplate Tile.Construction.Seed.Supertile.stemBasePattern`;
  the record does not demand that, so the centre cell is the one cell of the
  seed whose outward faces are the platform's own business. -/
  seedCenter_up : tile .seedCenter (⟨2, .positive⟩ : Direction 3)
    = some (seedEncode none)
  /-- The seed tile whose six faces follow the pattern `f`: blank where
  `f e = 0`, internal where `f e = 1`, an outward socket where `f e = 2`.
  Indexing by the *local boundary pattern* rather than by a role is the whole
  content of the F5 repair: a cell at the end of the stem or of an arm shows a
  blank outward face, so it cannot extend itself, while the old single `spoke`
  tile showed the same glue at both ends of the column and grew a tower. -/
  seedTemplate : (Direction 3 → Fin 3) → TileType 3 (GluePort Label)
  /-- The one-face receiver that answers the socket a port opened along `a`. -/
  seedCap : Direction 3 → TileType 3 (GluePort Label)
  /-- Every pattern tile is stocked. -/
  seedTemplate_mem : ∀ f, seedTemplate f ∈ platform.tileSet
  /-- Every receiver is stocked. -/
  seedCap_mem : ∀ a, seedCap a ∈ platform.tileSet
  /-- The pattern tiles are the socket alphabet's templates, relabelled. -/
  seedTemplate_face : ∀ f e, seedTemplate f e = (a62_template f e).map seedEncode
  /-- The receivers are the socket alphabet's caps, relabelled. -/
  seedCap_face : ∀ a e, seedCap a e = (a62_cap a e).map seedEncode
  /-- **Nothing in the whole inventory can impersonate a receiver.**  This is
  the field that makes the repaired seed sealed: a stocked tile offering the
  socket of `e.opposite` on its face `e` is that receiver and nothing else, so
  a declared port admits exactly one attachment and the produced assembly stays
  inside the seed's fixed region. -/
  seedStock_receiver : ∀ t ∈ platform.tileSet, ∀ e : Direction 3,
    t e = some (seedEncode (some e.opposite)) → t = seedCap e.opposite
  /-- The payload labels, one per Figure 13 mark. -/
  seedMark : Mark → Label
  /-- Distinct marks stay distinct. -/
  seedMark_injective : Function.Injective seedMark
  /-- A payload label is never a socket label, so a decoder reading a reserved
  face cannot mistake a socket for a mark. -/
  seedMark_ne_encode : ∀ m l, seedMark m ≠ seedEncode l
  /-- The seed tile with boundary pattern `f` carrying payload `m`.  It is the
  pattern tile with the reserved face overwritten, and nothing else. -/
  seedMarkedTile : (Direction 3 → Fin 3) → Option Mark → TileType 3 (GluePort Label)
  /-- Every payload tile is stocked. -/
  seedMarkedTile_mem : ∀ f m, seedMarkedTile f m ∈ platform.tileSet
  /-- The payload tiles are the pattern tiles with the reserved face carrying
  the mark, and only when the pattern left that face blank. -/
  seedMarkedTile_face : ∀ f m e, seedMarkedTile f m e =
    if a62_template f e = none ∧ e = seedUp then m.map seedMark
    else (a62_template f e).map seedEncode
  /-- **The payload is inert.**  No stocked tile shows a payload label anywhere
  but on the reserved face, so no payload label ever meets its mate and no
  payload can create a bond.  This is what makes the data layer free: every
  containment result about the pattern tiles carries over unchanged. -/
  seedMark_only_up : ∀ t ∈ platform.tileSet, ∀ (e : Direction 3) (m : Mark),
    t e = some (seedMark m) → e = seedUp
  /-- **Where this platform's seed opens.**  For every macroblock size and every
  pattern of written sides, the finite set of faces at which the computation is
  allowed to leave the seed, with the two geometric conditions: the face belongs
  to an occupied seed cell, and the cell it points at is not itself a seed cell.

  The repaired seed is sealed -- every face not facing another seed cell is
  blank unless it is declared here -- so a platform has to say where its own
  seed hands off.  The refuted interface could not: it gave the arm's four
  horizontal faces one promiscuous glue unconditionally, which is exactly why
  its rays and towers had nothing to stop them. -/
  seedPorts : ∀ (n : ℕ) (present : Side4 → Bool),
    Tile.Construction.Seed.OpenSeedFrontier.a61_Ports n present

end Tile.Construction.Platform.Spec

namespace Tile.Construction.Platform.Spec

open Tile.ATAM
open Tile.Geometry
open Tile.Simulation
open Tile.Construction.Encoding.SideEncoder (Mark)
open Tile.Construction.Encoding.TileSetEncoder (Side4)
open Tile.Construction.Seed.ContainedGrowth (a62_Label a62_template a62_cap)

variable (P : Tile.Construction.Platform.Spec)

instance instLabelDecEq : DecidableEq P.Label := P.labelDecEq

/-- The simulator tile type of the platform. -/
abbrev Tile' := TileType 3 (GluePort P.Label)

/-- The fixture blocker. -/
def blocker : Tile' P := P.tile .blocker

/-- The seed spoke. -/
def spoke : Tile' P := P.tile .spoke

/-- The special seed centre tile. -/
def seedCenter : Tile' P := P.tile .seedCenter

/-- The mark a completed selection row leaves at an entry. -/
def selMarkTile (m : SelMark) : Tile' P := P.tile (.selMark m)

/-- The selection-row completion tile. -/
def selDone : Tile' P := P.tile .selDone

/-- The physical marker tile at side `s`.  Unlike `selMarkTile`, this follows
the face rotation of the placed selection row. -/
def selMarkTileAt (s : Side4) (m : SelMark) : Tile' P := P.sideSelMark s m

/-- The physical successful-completion tile at side `s`. -/
def selDoneAt (s : Side4) : Tile' P := P.sideSelDone s

/-- The centre tile the winning probe of side `s` places. -/
def ownerTile (s : Side4) : Tile' P := P.tile (.owner s)

/-- The identification bit tile carrying bit `b`. -/
def bitTile (b : Bool) : Tile' P := P.tile (.bit b)

/-- The superside tile carrying Figure 13's mark `m`. -/
def markTile (m : Mark) : Tile' P := P.tile (.mark m)

@[simp] theorem blocker_mem : P.blocker ∈ P.platform.tileSet := P.tile_mem _
@[simp] theorem spoke_mem : P.spoke ∈ P.platform.tileSet := P.tile_mem _
@[simp] theorem seedCenter_mem : P.seedCenter ∈ P.platform.tileSet := P.tile_mem _
@[simp] theorem selMarkTile_mem (m : SelMark) :
    P.selMarkTile m ∈ P.platform.tileSet := P.tile_mem _
@[simp] theorem selDone_mem : P.selDone ∈ P.platform.tileSet := P.tile_mem _

@[simp] theorem selMarkTileAt_mem (s : Side4) (m : SelMark) :
    P.selMarkTileAt s m ∈ P.platform.tileSet := P.sideSelMark_mem s m

@[simp] theorem selDoneAt_mem (s : Side4) :
    P.selDoneAt s ∈ P.platform.tileSet := P.sideSelDone_mem s

@[simp] theorem ownerTile_mem (s : Side4) :
    P.ownerTile s ∈ P.platform.tileSet := P.tile_mem _

@[simp] theorem bitTile_mem (b : Bool) :
    P.bitTile b ∈ P.platform.tileSet := P.tile_mem _

@[simp] theorem markTile_mem (m : Mark) :
    P.markTile m ∈ P.platform.tileSet := P.tile_mem _

theorem seedCenter_ne_ownerTile (s : Side4) : P.seedCenter ≠ P.ownerTile s :=
  fun h => by simpa using P.tile_injective h

theorem ownerTile_injective : Function.Injective P.ownerTile := by
  intro s t h
  simpa using P.tile_injective h

theorem bitTile_injective : Function.Injective P.bitTile := by
  intro a b h
  simpa using P.tile_injective h

theorem selMarkTile_injective : Function.Injective P.selMarkTile := by
  intro a b h
  simpa using P.tile_injective h

theorem selMarkTileAt_injective :
    Function.Injective (fun sm : Side4 × SelMark => P.selMarkTileAt sm.1 sm.2) :=
  P.sideSelMark_injective

theorem selDoneAt_injective : Function.Injective P.selDoneAt :=
  P.sideSelDone_injective

theorem selMarkTileAt_ne_selDoneAt (s : Side4) (m : SelMark) (s' : Side4) :
    P.selMarkTileAt s m ≠ P.selDoneAt s' :=
  P.sideSelMark_ne_done s m s'

theorem markTile_injective : Function.Injective P.markTile := by
  intro a b h
  simpa using P.tile_injective h

theorem ownerTile_ne_bitTile (s : Side4) (b : Bool) :
    P.ownerTile s ≠ P.bitTile b := fun h => by simpa using P.tile_injective h

theorem seedCenter_ne_bitTile (b : Bool) : P.seedCenter ≠ P.bitTile b :=
  fun h => by simpa using P.tile_injective h

/-- The fixture alphabet the seed supertile places. -/
def SeedFixture (t : Tile' P) : Prop :=
  t = P.blocker ∨ t = P.spoke ∨ t = P.seedCenter ∨ ∃ m, t = P.markTile m

theorem seedFixture_blocker : P.SeedFixture P.blocker := Or.inl rfl
theorem seedFixture_spoke : P.SeedFixture P.spoke := Or.inr (Or.inl rfl)

theorem seedFixture_seedCenter : P.SeedFixture P.seedCenter :=
  Or.inr (Or.inr (Or.inl rfl))

theorem seedFixture_markTile (m : Mark) : P.SeedFixture (P.markTile m) :=
  Or.inr (Or.inr (Or.inr ⟨m, rfl⟩))

theorem seedFixture_mem {t : Tile' P} (h : P.SeedFixture t) :
    t ∈ P.platform.tileSet := by
  rcases h with rfl | rfl | rfl | ⟨m, rfl⟩
  · exact P.blocker_mem
  · exact P.spoke_mem
  · exact P.seedCenter_mem
  · exact P.markTile_mem m

/-- The band tiles are exactly the blocker and the three mark tiles. -/
theorem isBandTile_blocker : IsBandTile P.tile P.blocker := Or.inl rfl

theorem isBandTile_markTile (m : Mark) : IsBandTile P.tile (P.markTile m) :=
  Or.inr ⟨m, rfl⟩

theorem isBandTile_seedFixture {t : Tile' P} (h : IsBandTile P.tile t) :
    P.SeedFixture t := by
  rcases h with rfl | ⟨m, rfl⟩
  · exact P.seedFixture_blocker
  · exact P.seedFixture_markTile m

/-- The platform's interaction law. -/
abbrev law := P.platform.glue.interactionLaw

/-! ## The repaired seed's two bonds

The whole seed physics is these two facts.  Neither mentions a role, so
neither can be turned into an unbounded self-bond: a tile extends upward only
when its own pattern says a seed cell is there, and answers a socket only when
a port declared one. -/

/-- **Internal faces stick.**  Two pattern tiles that both call the shared face
internal are positively bonded across it. -/
theorem seedTemplate_bond {f g : Direction 3 → Fin 3} {e : Direction 3}
    (hf : f e = 1) (hg : g e.opposite = 1) :
    0 < bondStrength P.law (P.seedTemplate f) (P.seedTemplate g) e := by
  have hfe : P.seedTemplate f e = some (P.seedEncode none) := by
    rw [P.seedTemplate_face, a62_template, if_neg (by rw [hf]; decide),
      if_pos hf]
    rfl
  have hge : P.seedTemplate g e.opposite = some (P.seedEncode none) := by
    rw [P.seedTemplate_face, a62_template, if_neg (by rw [hg]; decide),
      if_pos hg]
    rfl
  show 0 < P.platform.glue.bond (P.seedTemplate f e) (P.seedTemplate g e.opposite)
  rw [hfe, hge]
  exact (GluePhysics.bond_pos_iff _ _ _).mpr
    ⟨P.seedEncode none, rfl, rfl, P.seedStrength_pos none⟩

/-- **A declared port is answered by its receiver.**  A pattern tile opening a
socket along `e` is positively bonded to the cap for `e` placed across that
face. -/
theorem seedCap_bond {f : Direction 3 → Fin 3} {e : Direction 3} (hf : f e = 2) :
    0 < bondStrength P.law (P.seedTemplate f) (P.seedCap e) e := by
  have hfe : P.seedTemplate f e = some (P.seedEncode (some e)) := by
    rw [P.seedTemplate_face, a62_template, if_neg (by rw [hf]; decide),
      if_neg (by rw [hf]; decide)]
    rfl
  have hce : P.seedCap e e.opposite = some (P.seedEncode (some e)) := by
    rw [P.seedCap_face, a62_cap, if_pos rfl]
    rfl
  show 0 < P.platform.glue.bond (P.seedTemplate f e) (P.seedCap e e.opposite)
  rw [hfe, hce]
  exact (GluePhysics.bond_pos_iff _ _ _).mpr
    ⟨P.seedEncode (some e), rfl, rfl, P.seedStrength_pos _⟩

/-- An unmarked payload tile is its pattern tile: on the reserved face the
pattern was blank and the payload is absent, so both read `none`. -/
theorem seedMarkedTile_none (f : Direction 3 → Fin 3) :
    P.seedMarkedTile f none = P.seedTemplate f := by
  funext e
  rw [P.seedMarkedTile_face, P.seedTemplate_face]
  split_ifs with h
  · rw [h.1]; rfl
  · rfl

/-- **The centre of the seed bonds to the cell above it.**  Read off
`seedCenter_up` and the pattern tile's downward internal face; no clause, no
self-bond. -/
theorem seedCenter_bond {g : Direction 3 → Fin 3}
    (hg : g (⟨2, .negative⟩ : Direction 3) = 1) :
    0 < bondStrength P.law P.seedCenter (P.seedTemplate g)
      (⟨2, .positive⟩ : Direction 3) := by
  have hd : P.seedTemplate g (⟨2, .negative⟩ : Direction 3)
      = some (P.seedEncode none) := by
    rw [P.seedTemplate_face, a62_template, if_neg (by rw [hg]; decide),
      if_pos hg]
    rfl
  show 0 < P.platform.glue.bond (P.seedCenter (⟨2, .positive⟩ : Direction 3))
      (P.seedTemplate g (⟨2, .negative⟩ : Direction 3))
  rw [show P.seedCenter = P.tile .seedCenter from rfl, P.seedCenter_up, hd]
  exact (GluePhysics.bond_pos_iff _ _ _).mpr
    ⟨P.seedEncode none, rfl, rfl, P.seedStrength_pos none⟩

/-- Blank faces are blank. -/
theorem seedTemplate_none {f : Direction 3 → Fin 3} {e : Direction 3}
    (hf : f e = 0) : P.seedTemplate f e = none := by
  rw [P.seedTemplate_face, a62_template, if_pos hf]
  rfl

/-- A receiver shows nothing except on the face aimed back at its source. -/
theorem seedCap_none {a : Direction 3} {d : Direction 3} (h : d ≠ a.opposite) :
    P.seedCap a d = none := by
  rw [P.seedCap_face, a62_cap, if_neg h]
  rfl

/-! ## The payload layer is inert

A band cell has to carry target-dependent data, and its boundary pattern does
not determine that data, so the pattern tiles alone cannot express it.  The
payload rides on the reserved face and changes no bond at all: away from that
face a payload tile is its pattern tile, and on that face it meets nothing. -/

/-- Away from the reserved face a payload tile is its pattern tile. -/
theorem seedMarkedTile_off_up (f : Direction 3 → Fin 3) (m : Option Mark)
    {e : Direction 3} (he : e ≠ seedUp) :
    P.seedMarkedTile f m e = P.seedTemplate f e := by
  rw [P.seedMarkedTile_face, if_neg (by tauto), P.seedTemplate_face]

/-- On the reserved face a payload tile shows the mark, provided the pattern
left that face blank -- which is what reserving it means. -/
theorem seedMarkedTile_up (f : Direction 3 → Fin 3) (m : Option Mark)
    (hres : f seedUp = 0) :
    P.seedMarkedTile f m seedUp = m.map P.seedMark := by
  rw [P.seedMarkedTile_face, if_pos ⟨by rw [a62_template, if_pos hres], rfl⟩]

/-- **The mark is readable.**  Distinct payloads give distinct tiles at a
reserved pattern, so a decoder recovers the data it was handed. -/
theorem seedMarkedTile_injective_mark (f : Direction 3 → Fin 3)
    (hres : f seedUp = 0) {m m' : Option Mark}
    (h : P.seedMarkedTile f m = P.seedMarkedTile f m') : m = m' := by
  have hm := congrFun h seedUp
  rw [P.seedMarkedTile_up f m hres, P.seedMarkedTile_up f m' hres] at hm
  cases m with
  | none => cases m' with
    | none => rfl
    | some a => exact absurd hm.symm (by simp)
  | some a => cases m' with
    | none => exact absurd hm (by simp)
    | some b =>
        simp only [Option.map_some, Option.some.injEq] at hm
        rw [P.seedMark_injective hm]

/-- The payload tile carries no payload label anywhere but the reserved face. -/
theorem seedMarkedTile_mark_only_up (f : Direction 3 → Fin 3) (m : Option Mark)
    {e : Direction 3} {k : Mark} (h : P.seedMarkedTile f m e = some (P.seedMark k)) :
    e = seedUp :=
  P.seedMark_only_up _ (P.seedMarkedTile_mem f m) e k h

/-- A payload label never meets a pattern face. -/
theorem bond_mark_template_zero (m : Mark) (g : Direction 3 → Fin 3)
    (d : Direction 3) :
    P.platform.glue.bond (some (P.seedMark m)) (P.seedTemplate g d) = 0 := by
  by_contra hne
  obtain ⟨l, hleft, hright, -⟩ :=
    (GluePhysics.bond_pos_iff _ _ _).mp (Nat.pos_of_ne_zero hne)
  rw [P.seedTemplate_face] at hright
  cases h : a62_template g d with
  | none => rw [h] at hright; simp at hright
  | some a =>
      rw [h] at hright
      have hl : P.seedEncode a = l := by simpa using hright
      exact P.seedMark_ne_encode m a ((Option.some.inj hleft).trans hl.symm)

/-- The same, read from the other side. -/
theorem bond_template_mark_zero (m : Mark) (g : Direction 3 → Fin 3)
    (d : Direction 3) :
    P.platform.glue.bond (P.seedTemplate g d) (some (P.seedMark m)) = 0 := by
  by_contra hne
  obtain ⟨l, hleft, hright, -⟩ :=
    (GluePhysics.bond_pos_iff _ _ _).mp (Nat.pos_of_ne_zero hne)
  rw [P.seedTemplate_face] at hleft
  cases h : a62_template g d with
  | none => rw [h] at hleft; simp at hleft
  | some a =>
      rw [h] at hleft
      have hl : P.seedEncode a = l := by simpa using hleft
      exact P.seedMark_ne_encode m a ((Option.some.inj hright).trans hl.symm)

/-- **The payload changes no bond at all.**  Away from the reserved face a
payload tile is its pattern tile; on the reserved face the pattern was blank,
so the pattern bond is zero, and the payload label meets no pattern face, so
the payload bond is zero too.

This is what makes the data layer free: the seed's stability, connectivity,
containment and sealing are the pattern tiles' own, and carrying Figure 13's
marks costs none of them. -/
theorem seedMarkedTile_bond_eq (f g : Direction 3 → Fin 3) (m m' : Option Mark)
    (e : Direction 3) :
    bondStrength P.law (P.seedMarkedTile f m) (P.seedMarkedTile g m') e
      = bondStrength P.law (P.seedTemplate f) (P.seedTemplate g) e := by
  have hopp : (seedUp : Direction 3).opposite ≠ seedUp := by decide
  show P.platform.glue.bond (P.seedMarkedTile f m e) (P.seedMarkedTile g m' e.opposite)
      = P.platform.glue.bond (P.seedTemplate f e) (P.seedTemplate g e.opposite)
  by_cases he : e = seedUp
  · subst he
    rw [P.seedMarkedTile_off_up g m' hopp]
    by_cases hres : a62_template f seedUp = none
    · have hL : P.seedMarkedTile f m seedUp = m.map P.seedMark := by
        rw [P.seedMarkedTile_face, if_pos ⟨hres, rfl⟩]
      have hR : P.seedTemplate f seedUp = none := by
        rw [P.seedTemplate_face, hres]; rfl
      rw [hL, hR, GluePhysics.bond_none_left]
      cases m with
      | none => rw [Option.map_none, GluePhysics.bond_none_left]
      | some k => rw [Option.map_some]; exact P.bond_mark_template_zero k g _
    · have hL : P.seedMarkedTile f m seedUp = P.seedTemplate f seedUp := by
        rw [P.seedMarkedTile_face, if_neg (by tauto), P.seedTemplate_face]
      rw [hL]
  · by_cases he' : e.opposite = seedUp
    · rw [P.seedMarkedTile_off_up f m he, he']
      by_cases hres : a62_template g seedUp = none
      · have hL : P.seedMarkedTile g m' seedUp = m'.map P.seedMark := by
          rw [P.seedMarkedTile_face, if_pos ⟨hres, rfl⟩]
        have hR : P.seedTemplate g seedUp = none := by
          rw [P.seedTemplate_face, hres]; rfl
        rw [hL, hR, GluePhysics.bond_none_right]
        cases m' with
        | none => rw [Option.map_none, GluePhysics.bond_none_right]
        | some k => rw [Option.map_some]; exact P.bond_template_mark_zero k f _
      · have hL : P.seedMarkedTile g m' seedUp = P.seedTemplate g seedUp := by
          rw [P.seedMarkedTile_face, if_neg (by tauto), P.seedTemplate_face]
        rw [hL]
    · rw [P.seedMarkedTile_off_up f m he, P.seedMarkedTile_off_up g m' he']

/-- **Nothing bonds across a reserved face.**  The payload label would have to
meet itself on the neighbour's opposite face, and no stocked tile carries a
payload label there. -/
theorem seedMarkedTile_up_bond_zero (f : Direction 3 → Fin 3) (m : Mark)
    (hres : f seedUp = 0) (u : TileType 3 (GluePort P.Label))
    (hu : u ∈ P.platform.tileSet) :
    bondStrength P.law (P.seedMarkedTile f (some m)) u seedUp = 0 := by
  by_contra hne
  have hpos : 0 < P.platform.glue.bond
      (P.seedMarkedTile f (some m) seedUp) (u seedUp.opposite) :=
    Nat.pos_of_ne_zero hne
  obtain ⟨l, hleft, hright, -⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hpos
  rw [P.seedMarkedTile_up f (some m) hres] at hleft
  have hl : l = P.seedMark m := by
    simpa using hleft.symm
  rw [hl] at hright
  have := P.seedMark_only_up u hu seedUp.opposite m hright
  exact absurd this (by decide)

end Tile.Construction.Platform.Spec
