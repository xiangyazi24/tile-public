/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Terminal
public import Tile.ATAM.SingletonRoot

@[expose] public section


/-!
# Relabeling a tile system through its finite used-glue alphabet

A canonical target code decodes to a system over the concrete alphabet
`Fin n`, while a semantic target may carry any ambient label type in any
universe.  The two describe the same physics whenever the glue labels that
*actually occur* — on a face of an inventory tile — correspond bijectively
with matching strengths.  This module formalizes exactly that comparison.

`System.UsedLabel` picks out the labels appearing on some face of some
inventory tile; zero-strength used labels remain used, and labels occurring
nowhere in the inventory are irrelevant (the seed needs no separate alphabet
because `System.seed_usesOnly` confines it to inventory tiles).  A
`UsedGlueMap` renames only that finite used subtype, injectively, into an
arbitrary carrier; no equivalence of ambient carriers is ever assumed.  Its
induced port/tile/assembly maps are *total with checked defaults*: a face
carrying an unused or foreign label relabels to the blank port.  Accordingly,
support equality holds unconditionally (cell occupancy is preserved), while
every inverse law and every dynamics transport below is stated at its explicit
legal boundary — `UsesOnly`, `FacesUsed`, or legality of a system state.

`SystemRelabeling S T` asserts that `T` is literally `S` with used glues
renamed: used strengths, the exact tile-set image, the exact seed image, and
the temperature are preserved.  From this single piece of data the module
derives, in order: bond/attachment transport, stability and legality
transport, a state equivalence, one-step transport, finite production,
strict-omega sequences and their pointwise-union limits, broad `Produces`,
producibility, and terminality.  The inverse relabeling `symm` exists for
every relabeling, so each forward theorem also yields the converse.

Everything here is semantic infrastructure: no computability claim is made or
needed at this layer.
-/

namespace Tile

/-! ## 0. Payload-mapped omega chains

The strict-omega limit transport needs one generic fact about pointwise
unions: mapping every payload through a total function commutes with the
`OmegaChain` limit.  This is the smallest truthful helper for that step and
is independent of the tile model.
-/

namespace Configuration
namespace OmegaChain

variable {location payloadA payloadB : Type*}

/-- Map every payload of an immutable chain through a total function.  The
stages keep their support, so monotonicity is inherited pointwise. -/
def mapPayload (chain : OmegaChain location payloadA) (g : payloadA → payloadB) :
    OmegaChain location payloadB where
  state n := fun p => (chain.state n p).map g
  mono_succ n := by
    intro p b hb
    change (chain.state n p).map g = some b at hb
    show (chain.state (n + 1) p).map g = some b
    cases hstage : chain.state n p with
    | none => rw [hstage] at hb; exact absurd hb (by simp)
    | some a =>
        rw [hstage] at hb
        rw [chain.mono_succ n p a hstage]
        exact hb

@[simp]
theorem mapPayload_state (chain : OmegaChain location payloadA)
    (g : payloadA → payloadB) (n : ℕ) :
    (chain.mapPayload g).state n = fun p => (chain.state n p).map g := rfl

/-- The pointwise union of a payload-mapped chain is the payload-mapped
pointwise union.  Both sides occupy the same cells, and each occupied value
has a finite birth stage on either side. -/
theorem limit_mapPayload (chain : OmegaChain location payloadA)
    (g : payloadA → payloadB) :
    (chain.mapPayload g).limit = fun p => (chain.limit p).map g := by
  funext p
  cases hlim : chain.limit p with
  | some a =>
      rcases (chain.limit_eq_some_iff p a).mp hlim with ⟨n, hn⟩
      have hstage : (chain.mapPayload g).state n p = some (g a) := by
        simp [hn]
      have hvalue := (chain.mapPayload g).stage_le_limit n p (g a) hstage
      simp [hvalue]
  | none =>
      cases hlim' : (chain.mapPayload g).limit p with
      | none => simp
      | some b =>
          rcases ((chain.mapPayload g).limit_eq_some_iff p b).mp hlim' with
            ⟨n, hn⟩
          simp only [mapPayload_state] at hn
          cases hstage : chain.state n p with
          | none => rw [hstage] at hn; exact absurd hn (by simp)
          | some a =>
              have hval := chain.stage_le_limit n p a hstage
              rw [hlim] at hval
              exact absurd hval (by simp)

end OmegaChain
end Configuration

namespace ATAM

universe u v

variable {d : ℕ} {LabelA : Type u} {LabelB : Type v}

/-! ## 1. Used glue labels

Used glues are exactly the labels appearing on a face of an inventory tile.
The definition is by occurrence, not by strength, so zero-strength used
labels remain used.  The finite `usedLabels` Finset makes the predicate
decidable and finite without any assumption on the ambient carrier.
-/

namespace System

variable [DecidableEq LabelA]

/-- The finite set of glue labels occurring on a face of an inventory tile. -/
def usedLabels (S : System d LabelA) : Finset LabelA :=
  S.tileSet.biUnion fun tile =>
    (Finset.univ : Finset (Geometry.Direction d)).biUnion fun e =>
      (tile e).toFinset

/-- A glue label is used when some inventory tile shows it on some face.
Zero-strength used labels are deliberately included: renaming must preserve
them because they still participate in (null) interactions. -/
def UsedLabel (S : System d LabelA) (label : LabelA) : Prop :=
  ∃ tile ∈ S.tileSet, ∃ e : Geometry.Direction d, tile e = some label

/-- The executable Finset and the semantic predicate agree. -/
theorem mem_usedLabels_iff (S : System d LabelA) (label : LabelA) :
    label ∈ S.usedLabels ↔ S.UsedLabel label := by
  simp [usedLabels, UsedLabel, Option.mem_toFinset, Option.mem_def]

instance (S : System d LabelA) : DecidablePred S.UsedLabel := fun label =>
  decidable_of_iff (label ∈ S.usedLabels) (S.mem_usedLabels_iff label)

/-- Every face label of an inventory tile is used. -/
theorem usedLabel_of_mem_tileSet (S : System d LabelA)
    {tile : TileType d (GluePort LabelA)} (htile : tile ∈ S.tileSet)
    {e : Geometry.Direction d} {label : LabelA} (hface : tile e = some label) :
    S.UsedLabel label :=
  ⟨tile, htile, e, hface⟩

/-- A tile whose nonblank faces all carry used glues.  This is the legal
boundary of every relabeling inverse law: inventory tiles satisfy it by
definition, and assemblies satisfy it cellwise under `UsesOnly`. -/
def FacesUsed (S : System d LabelA) (tile : TileType d (GluePort LabelA)) :
    Prop :=
  ∀ (e : Geometry.Direction d) (label : LabelA),
    tile e = some label → S.UsedLabel label

/-- Inventory tiles have only used faces. -/
theorem facesUsed_of_mem_tileSet (S : System d LabelA)
    {tile : TileType d (GluePort LabelA)} (htile : tile ∈ S.tileSet) :
    S.FacesUsed tile :=
  fun _ _ hface => S.usedLabel_of_mem_tileSet htile hface

/-- Every cell of an inventory-legal assembly holds a tile with only used
faces. -/
theorem facesUsed_of_usesOnly (S : System d LabelA)
    {assembly : RawAssembly d (GluePort LabelA)}
    (huses : UsesOnly S.tileSet assembly) {p : Geometry.Position d}
    {tile : TileType d (GluePort LabelA)} (hcell : assembly p = some tile) :
    S.FacesUsed tile :=
  S.facesUsed_of_mem_tileSet (huses p tile hcell)

end System

/-! ## 2. Checked used-glue maps

A `UsedGlueMap` renames the used subtype only.  Its induced total maps
sanitize everything else: an unused or foreign face label relabels to the
blank port.  Cell occupancy is untouched, so raw support is preserved with no
hypothesis; face information is preserved exactly at the `FacesUsed`/
`UsesOnly` boundary.
-/

variable [DecidableEq LabelA]

/-- An injective renaming of the used glues of `S` into an arbitrary carrier.
Only the finite used subtype is mapped; no ambient-carrier equivalence and no
value on unused labels is ever demanded. -/
structure UsedGlueMap (S : System d LabelA) (LabelB : Type v) where
  map : ∀ label, S.UsedLabel label → LabelB
  map_injective : ∀ {a : LabelA} (ha : S.UsedLabel a) {b : LabelA}
    (hb : S.UsedLabel b), map a ha = map b hb → a = b

namespace UsedGlueMap

variable {S : System d LabelA}

/-- Total checked port relabeling: a used label renames, a blank port stays
blank, and an unused label sanitizes to the blank port.  The sanitizing
branch never fires on faces of inventory tiles. -/
def relabelPort (rho : UsedGlueMap S LabelB) (port : GluePort LabelA) :
    GluePort LabelB :=
  port.bind fun label =>
    if h : S.UsedLabel label then some (rho.map label h) else none

@[simp]
theorem relabelPort_none (rho : UsedGlueMap S LabelB) :
    rho.relabelPort none = none := rfl

theorem relabelPort_some_of_used (rho : UsedGlueMap S LabelB) {label : LabelA}
    (h : S.UsedLabel label) :
    rho.relabelPort (some label) = some (rho.map label h) := dif_pos h

theorem relabelPort_some_of_not_used (rho : UsedGlueMap S LabelB)
    {label : LabelA} (h : ¬S.UsedLabel label) :
    rho.relabelPort (some label) = none := dif_neg h

/-- Total checked tile relabeling, face by face. -/
def relabelTile (rho : UsedGlueMap S LabelB)
    (tile : TileType d (GluePort LabelA)) : TileType d (GluePort LabelB) :=
  fun e => rho.relabelPort (tile e)

@[simp]
theorem relabelTile_apply (rho : UsedGlueMap S LabelB)
    (tile : TileType d (GluePort LabelA)) (e : Geometry.Direction d) :
    rho.relabelTile tile e = rho.relabelPort (tile e) := rfl

/-- Total checked assembly relabeling.  Occupied cells stay occupied — a
foreign tile keeps its cell and merely loses its unused face labels — so this
map never changes which cells exist. -/
def relabelAssembly (rho : UsedGlueMap S LabelB)
    (assembly : RawAssembly d (GluePort LabelA)) :
    RawAssembly d (GluePort LabelB) :=
  fun p => (assembly p).map rho.relabelTile

/-- Occupancy inversion: every occupied relabeled cell comes from an occupied
original cell with the corresponding tile.  No legality is needed. -/
theorem relabelAssembly_eq_some (rho : UsedGlueMap S LabelB)
    {assembly : RawAssembly d (GluePort LabelA)} {p : Geometry.Position d}
    {tile : TileType d (GluePort LabelB)}
    (h : rho.relabelAssembly assembly p = some tile) :
    ∃ tileA, assembly p = some tileA ∧ rho.relabelTile tileA = tile := by
  cases hcell : assembly p with
  | none => rw [relabelAssembly, hcell] at h; exact absurd h (by simp)
  | some tileA =>
      rw [relabelAssembly, hcell] at h
      exact ⟨tileA, rfl, Option.some.inj h⟩

@[simp]
theorem relabelAssembly_apply_none (rho : UsedGlueMap S LabelB)
    {assembly : RawAssembly d (GluePort LabelA)} {p : Geometry.Position d}
    (h : assembly p = none) : rho.relabelAssembly assembly p = none := by
  rw [relabelAssembly, h]; rfl

@[simp]
theorem relabelAssembly_apply_some (rho : UsedGlueMap S LabelB)
    {assembly : RawAssembly d (GluePort LabelA)} {p : Geometry.Position d}
    {tile : TileType d (GluePort LabelA)} (h : assembly p = some tile) :
    rho.relabelAssembly assembly p = some (rho.relabelTile tile) := by
  rw [relabelAssembly, h]; rfl

/-- Raw support equality, with no legality hypothesis: checked relabeling
sanitizes faces, never cells. -/
theorem relabelAssembly_support (rho : UsedGlueMap S LabelB)
    (assembly : RawAssembly d (GluePort LabelA)) :
    (rho.relabelAssembly assembly).support = assembly.support := by
  ext p
  cases hcell : assembly p <;>
    simp [Configuration.support, relabelAssembly, hcell]

/-- Vacancy is preserved and reflected, with no legality hypothesis. -/
theorem vacant_relabelAssembly_iff (rho : UsedGlueMap S LabelB)
    (assembly : RawAssembly d (GluePort LabelA)) (p : Geometry.Position d) :
    Configuration.Vacant (rho.relabelAssembly assembly) p ↔
      Configuration.Vacant assembly p := by
  unfold Configuration.Vacant
  cases hcell : assembly p <;> simp [relabelAssembly, hcell]

/-- Checked relabeling commutes with one-tile placement. -/
theorem relabelAssembly_place (rho : UsedGlueMap S LabelB)
    (assembly : RawAssembly d (GluePort LabelA)) (p : Geometry.Position d)
    (tile : TileType d (GluePort LabelA)) :
    rho.relabelAssembly (assembly.place p tile) =
      (rho.relabelAssembly assembly).place p (rho.relabelTile tile) := by
  funext q
  by_cases hq : q = p
  · subst hq
    simp [relabelAssembly, Configuration.place]
  · simp [relabelAssembly, Configuration.place, hq]

end UsedGlueMap

/-! ## 3. System relabelings

`SystemRelabeling S T` is the data comparing two systems over different
ambient carriers: an injective used-glue map under which used strengths, the
exact tile-set image, the exact seed image, and the temperature agree.  Tile
and state correspondences are derived, never stored.
-/

variable [DecidableEq LabelB]

/-- `T` is `S` with used glues injectively renamed: used strengths are
preserved, `T`'s inventory is the exact image of `S`'s, `T`'s seed is the
exact relabeled seed, and the temperatures are equal.  No hypothesis relates
the ambient carriers, and unused labels of either side are unconstrained. -/
structure SystemRelabeling (S : System d LabelA) (T : System d LabelB)
    extends UsedGlueMap S LabelB where
  strength_eq : ∀ label (h : S.UsedLabel label),
    T.glue.strength (toUsedGlueMap.map label h) = S.glue.strength label
  tileSet_eq : T.tileSet = S.tileSet.image toUsedGlueMap.relabelTile
  seed_eq : T.seed = toUsedGlueMap.relabelAssembly S.seed
  temperature_eq : T.temperature = S.temperature

namespace SystemRelabeling

variable {S : System d LabelA} {T : System d LabelB}

/-! ### 3a. Bond and attachment transport

The physics of a configuration is carried entirely by used labels, so every
strength computation transports exactly across the legal boundary: candidate
tiles must have used faces (`FacesUsed`) and ambient assemblies must use the
inventory (`UsesOnly`).
-/

/-- Bond transport for checked ports.  Both ports must carry used labels;
injectivity turns a target-side match back into a source-side match, and
strength preservation identifies the matched weights.  Mismatches and blanks
contribute zero on both sides. -/
theorem bond_relabelPort (rho : SystemRelabeling S T)
    {portA portB : GluePort LabelA}
    (ha : ∀ label, portA = some label → S.UsedLabel label)
    (hb : ∀ label, portB = some label → S.UsedLabel label) :
    T.glue.bond (rho.relabelPort portA) (rho.relabelPort portB) =
      S.glue.bond portA portB := by
  cases portA with
  | none => simp
  | some a =>
      cases portB with
      | none => simp
      | some b =>
          have hua := ha a rfl
          have hub := hb b rfl
          rw [rho.relabelPort_some_of_used hua,
            rho.relabelPort_some_of_used hub]
          by_cases hab : a = b
          · subst hab
            calc
              T.glue.bond (some (rho.map a hua)) (some (rho.map a hub)) =
                  T.glue.strength (rho.map a hua) :=
                GluePhysics.bond_same T.glue (rho.map a hua)
              _ = S.glue.strength a := rho.strength_eq a hua
              _ = S.glue.bond (some a) (some a) :=
                (GluePhysics.bond_same S.glue a).symm
          · have hmapne : rho.map a hua ≠ rho.map b hub := fun heq =>
              hab (rho.map_injective hua hub heq)
            rw [GluePhysics.bond_mismatch T.glue hmapne,
              GluePhysics.bond_mismatch S.glue hab]

/-- Bond-strength transport for checked tiles with used faces. -/
theorem bondStrength_relabelTile (rho : SystemRelabeling S T)
    {tile neighbor : TileType d (GluePort LabelA)}
    (htile : S.FacesUsed tile) (hneighbor : S.FacesUsed neighbor)
    (e : Geometry.Direction d) :
    bondStrength T.glue.interactionLaw (rho.relabelTile tile)
        (rho.relabelTile neighbor) e =
      bondStrength S.glue.interactionLaw tile neighbor e :=
  rho.bond_relabelPort (fun _ h => htile e _ h)
    (fun _ h => hneighbor e.opposite _ h)

/-- One-side attachment contribution transports over an inventory-legal
ambient assembly and a used-face candidate tile. -/
theorem contribution_relabelAssembly (rho : SystemRelabeling S T)
    {assembly : RawAssembly d (GluePort LabelA)}
    (huses : UsesOnly S.tileSet assembly) {p : Geometry.Position d}
    {tile : TileType d (GluePort LabelA)} (htile : S.FacesUsed tile)
    (e : Geometry.Direction d) :
    contribution T.glue.interactionLaw (rho.relabelAssembly assembly) p
        (rho.relabelTile tile) e =
      contribution S.glue.interactionLaw assembly p tile e := by
  unfold contribution
  cases hneighbor : assembly (Geometry.Position.translate e.step p) with
  | none => rw [rho.relabelAssembly_apply_none hneighbor]
  | some neighbor =>
      rw [rho.relabelAssembly_apply_some hneighbor]
      exact rho.bondStrength_relabelTile htile
        (S.facesUsed_of_usesOnly huses hneighbor) e

/-- Total attachment strength transports at the same legal boundary. -/
theorem attachmentStrength_relabelAssembly (rho : SystemRelabeling S T)
    {assembly : RawAssembly d (GluePort LabelA)}
    (huses : UsesOnly S.tileSet assembly) {p : Geometry.Position d}
    {tile : TileType d (GluePort LabelA)} (htile : S.FacesUsed tile) :
    attachmentStrength T.glue.interactionLaw (rho.relabelAssembly assembly) p
        (rho.relabelTile tile) =
      attachmentStrength S.glue.interactionLaw assembly p tile := by
  unfold attachmentStrength
  exact Finset.sum_congr rfl fun e _ =>
    rho.contribution_relabelAssembly huses htile e

/-- The local threshold test transports for inventory candidates over legal
assemblies. -/
theorem enabledAt_relabelAssembly (rho : SystemRelabeling S T)
    {assembly : RawAssembly d (GluePort LabelA)}
    (huses : UsesOnly S.tileSet assembly) {p : Geometry.Position d}
    {tile : TileType d (GluePort LabelA)} (htile : S.FacesUsed tile)
    (henabled : EnabledAt S.temperature S.glue.interactionLaw assembly p tile) :
    EnabledAt T.temperature T.glue.interactionLaw
      (rho.relabelAssembly assembly) p (rho.relabelTile tile) := by
  refine ⟨(rho.vacant_relabelAssembly_iff assembly p).mpr henabled.1, ?_⟩
  rw [rho.temperature_eq,
    rho.attachmentStrength_relabelAssembly huses htile]
  exact henabled.2

/-! ### 3b. Stability and legality transport -/

/-- Oriented-face strength transports over inventory-legal assemblies. -/
theorem faceStrength_relabelAssembly (rho : SystemRelabeling S T)
    {assembly : RawAssembly d (GluePort LabelA)}
    (huses : UsesOnly S.tileSet assembly) (f : Geometry.Face d) :
    faceStrength T.glue.interactionLaw (rho.relabelAssembly assembly) f =
      faceStrength S.glue.interactionLaw assembly f := by
  unfold faceStrength
  cases hcell : assembly f.cell with
  | none =>
      cases hneighbor : assembly f.neighbor with
      | none =>
          rw [rho.relabelAssembly_apply_none hcell,
            rho.relabelAssembly_apply_none hneighbor]
      | some neighbor =>
          rw [rho.relabelAssembly_apply_none hcell,
            rho.relabelAssembly_apply_some hneighbor]
  | some tile =>
      cases hneighbor : assembly f.neighbor with
      | none =>
          rw [rho.relabelAssembly_apply_some hcell,
            rho.relabelAssembly_apply_none hneighbor]
      | some neighbor =>
          rw [rho.relabelAssembly_apply_some hcell,
            rho.relabelAssembly_apply_some hneighbor]
          exact rho.bondStrength_relabelTile
            (S.facesUsed_of_usesOnly huses hcell)
            (S.facesUsed_of_usesOnly huses hneighbor) f.direction

/-- Weighted-cut stability transports over inventory-legal assemblies: cuts
are support-level data, and every crossing face keeps its exact weight. -/
theorem stable_relabelAssembly (rho : SystemRelabeling S T)
    {assembly : RawAssembly d (GluePort LabelA)}
    (huses : UsesOnly S.tileSet assembly) {temperature : ℕ}
    (hstable : Stable temperature S.glue.interactionLaw assembly) :
    Stable temperature T.glue.interactionLaw
      (rho.relabelAssembly assembly) := by
  intro side hcut
  have hcutA : NontrivialCut assembly side := by
    rcases hcut with ⟨⟨p, hp, hpside⟩, ⟨q, hq, hqside⟩⟩
    rw [rho.relabelAssembly_support] at hp hq
    exact ⟨⟨p, hp, hpside⟩, ⟨q, hq, hqside⟩⟩
  rcases hstable side hcutA with ⟨edges, hedges, hweight⟩
  refine ⟨edges, ?_, ?_⟩
  · intro f hf
    rcases hedges f hf with ⟨hfalse, htrue, hpositive⟩
    refine ⟨hfalse, htrue, ?_⟩
    unfold PositiveBond
    rw [rho.faceStrength_relabelAssembly huses f]
    exact hpositive
  · calc
      temperature ≤
          ∑ f ∈ edges, faceStrength S.glue.interactionLaw assembly f :=
        hweight
      _ = ∑ f ∈ edges,
          faceStrength T.glue.interactionLaw (rho.relabelAssembly assembly)
            f :=
        Finset.sum_congr rfl fun f _ =>
          (rho.faceStrength_relabelAssembly huses f).symm

/-- Inventory use transports: a relabeled legal cell holds the relabeled
inventory tile, which belongs to the exact image inventory of `T`. -/
theorem usesOnly_relabelAssembly (rho : SystemRelabeling S T)
    {assembly : RawAssembly d (GluePort LabelA)}
    (huses : UsesOnly S.tileSet assembly) :
    UsesOnly T.tileSet (rho.relabelAssembly assembly) := by
  intro p tile htile
  rcases rho.relabelAssembly_eq_some htile with ⟨tileA, hcell, rfl⟩
  rw [rho.tileSet_eq]
  exact Finset.mem_image_of_mem _ (huses p tileA hcell)

/-- Assemblyhood transports unconditionally: it is a property of the
preserved support. -/
theorem isAssembly_relabelAssembly (rho : SystemRelabeling S T)
    {assembly : RawAssembly d (GluePort LabelA)} (h : IsAssembly assembly) :
    IsAssembly (rho.relabelAssembly assembly) := by
  refine ⟨?_, ?_⟩
  · rw [rho.relabelAssembly_support]; exact h.1
  · rw [rho.relabelAssembly_support]; exact h.2

/-- Legal system states transport: inventory use, assemblyhood, and
stability at the shared temperature all transport at the legal boundary. -/
theorem isLegalAssembly_relabelAssembly (rho : SystemRelabeling S T)
    {assembly : RawAssembly d (GluePort LabelA)}
    (hlegal : S.IsLegalAssembly assembly) :
    T.IsLegalAssembly (rho.relabelAssembly assembly) := by
  obtain ⟨huses, hassembly, hstable⟩ := hlegal
  refine ⟨rho.usesOnly_relabelAssembly huses,
    rho.isAssembly_relabelAssembly hassembly, ?_⟩
  rw [rho.temperature_eq]
  exact rho.stable_relabelAssembly huses hstable

/-- The derived map on legal system states. -/
def relabelState (rho : SystemRelabeling S T) (state : S.State) : T.State :=
  ⟨rho.relabelAssembly state.1, rho.isLegalAssembly_relabelAssembly state.2⟩

@[simp]
theorem relabelState_val (rho : SystemRelabeling S T) (state : S.State) :
    (rho.relabelState state).1 = rho.relabelAssembly state.1 := rfl

/-- The distinguished seeds correspond exactly. -/
theorem relabelState_seedState (rho : SystemRelabeling S T) :
    rho.relabelState S.seedState = T.seedState :=
  Subtype.ext rho.seed_eq.symm

/-! ### 3c. The inverse relabeling

Used labels of `T` are exactly the images of used labels of `S`, so the
used-glue map inverts on its legal domain.  The inverse is packaged as
`symm`, from which every forward transport theorem yields its converse.
-/

/-- Images of used labels are used on the target side. -/
theorem usedLabel_map (rho : SystemRelabeling S T) {label : LabelA}
    (h : S.UsedLabel label) : T.UsedLabel (rho.map label h) := by
  rcases h with ⟨tile, htile, e, hface⟩
  refine ⟨rho.relabelTile tile, ?_, e, ?_⟩
  · rw [rho.tileSet_eq]
    exact Finset.mem_image_of_mem _ htile
  · rw [UsedGlueMap.relabelTile_apply, hface,
      rho.relabelPort_some_of_used ⟨tile, htile, e, hface⟩]

/-- Used labels of the target are exactly images of used labels of the
source. -/
theorem usedLabel_iff_exists_map (rho : SystemRelabeling S T)
    (label : LabelB) :
    T.UsedLabel label ↔
      ∃ labelA, ∃ h : S.UsedLabel labelA, rho.map labelA h = label := by
  constructor
  · rintro ⟨tileB, htileB, e, hface⟩
    rw [rho.tileSet_eq] at htileB
    rcases Finset.mem_image.mp htileB with ⟨tileA, htileA, rfl⟩
    rw [UsedGlueMap.relabelTile_apply] at hface
    cases hcell : tileA e with
    | none => rw [hcell] at hface; exact absurd hface (by simp)
    | some labelA =>
        have hused : S.UsedLabel labelA :=
          S.usedLabel_of_mem_tileSet htileA hcell
        rw [hcell, rho.relabelPort_some_of_used hused] at hface
        exact ⟨labelA, hused, Option.some.inj hface⟩
  · rintro ⟨labelA, h, rfl⟩
    exact rho.usedLabel_map h

/-- The inverse used-glue map, selecting the unique preimage of each used
target label.  Classical choice is confined to this selection; injectivity
makes the choice unique, hence the definition sound. -/
noncomputable def invMap (rho : SystemRelabeling S T) (label : LabelB)
    (h : T.UsedLabel label) : LabelA :=
  ((rho.usedLabel_iff_exists_map label).mp h).choose

theorem invMap_used (rho : SystemRelabeling S T) (label : LabelB)
    (h : T.UsedLabel label) : S.UsedLabel (rho.invMap label h) :=
  ((rho.usedLabel_iff_exists_map label).mp h).choose_spec.choose

theorem map_invMap (rho : SystemRelabeling S T) (label : LabelB)
    (h : T.UsedLabel label) :
    rho.map (rho.invMap label h) (rho.invMap_used label h) = label :=
  ((rho.usedLabel_iff_exists_map label).mp h).choose_spec.choose_spec

theorem invMap_map (rho : SystemRelabeling S T) {label : LabelA}
    (h : S.UsedLabel label) (h' : T.UsedLabel (rho.map label h)) :
    rho.invMap (rho.map label h) h' = label := by
  apply rho.map_injective (rho.invMap_used _ h') h
  exact rho.map_invMap (rho.map label h) h'

/-- The inverse checked used-glue map. -/
noncomputable def invGlueMap (rho : SystemRelabeling S T) :
    UsedGlueMap T LabelA where
  map := rho.invMap
  map_injective := by
    intro a ha b hb h
    calc
      a = rho.map (rho.invMap a ha) (rho.invMap_used a ha) :=
        (rho.map_invMap a ha).symm
      _ = rho.map (rho.invMap b hb) (rho.invMap_used b hb) := by
        have hpair : (⟨rho.invMap a ha, rho.invMap_used a ha⟩ :
            {label // S.UsedLabel label}) =
              ⟨rho.invMap b hb, rho.invMap_used b hb⟩ :=
          Subtype.ext h
        exact congrArg
          (fun z : {label // S.UsedLabel label} => rho.map z.1 z.2) hpair
      _ = b := rho.map_invMap b hb

@[simp]
theorem invGlueMap_map (rho : SystemRelabeling S T) (label : LabelB)
    (h : T.UsedLabel label) : rho.invGlueMap.map label h = rho.invMap label h :=
  rfl

/-- Source-side port round trip on used ports. -/
theorem invGlueMap_relabelPort_relabelPort (rho : SystemRelabeling S T)
    {port : GluePort LabelA}
    (hport : ∀ label, port = some label → S.UsedLabel label) :
    rho.invGlueMap.relabelPort (rho.relabelPort port) = port := by
  cases port with
  | none => rfl
  | some label =>
      have hused := hport label rfl
      rw [rho.relabelPort_some_of_used hused,
        UsedGlueMap.relabelPort_some_of_used _ (rho.usedLabel_map hused)]
      rw [invGlueMap_map, rho.invMap_map hused]

/-- Target-side port round trip on used ports. -/
theorem relabelPort_invGlueMap_relabelPort (rho : SystemRelabeling S T)
    {port : GluePort LabelB}
    (hport : ∀ label, port = some label → T.UsedLabel label) :
    rho.relabelPort (rho.invGlueMap.relabelPort port) = port := by
  cases port with
  | none => rfl
  | some label =>
      have hused := hport label rfl
      rw [UsedGlueMap.relabelPort_some_of_used _ hused, invGlueMap_map,
        rho.relabelPort_some_of_used (rho.invMap_used label hused),
        rho.map_invMap label hused]

/-- Source-side tile round trip on used-face tiles. -/
theorem invGlueMap_relabelTile_relabelTile (rho : SystemRelabeling S T)
    {tile : TileType d (GluePort LabelA)} (htile : S.FacesUsed tile) :
    rho.invGlueMap.relabelTile (rho.relabelTile tile) = tile :=
  funext fun e =>
    rho.invGlueMap_relabelPort_relabelPort fun _ h => htile e _ h

/-- Target-side tile round trip on used-face tiles. -/
theorem relabelTile_invGlueMap_relabelTile (rho : SystemRelabeling S T)
    {tile : TileType d (GluePort LabelB)} (htile : T.FacesUsed tile) :
    rho.relabelTile (rho.invGlueMap.relabelTile tile) = tile :=
  funext fun e =>
    rho.relabelPort_invGlueMap_relabelPort fun _ h => htile e _ h

/-- Source-side assembly round trip at the `UsesOnly` boundary. -/
theorem invGlueMap_relabelAssembly_relabelAssembly (rho : SystemRelabeling S T)
    {assembly : RawAssembly d (GluePort LabelA)}
    (huses : UsesOnly S.tileSet assembly) :
    rho.invGlueMap.relabelAssembly (rho.relabelAssembly assembly) =
      assembly := by
  funext p
  cases hcell : assembly p with
  | none =>
      rw [UsedGlueMap.relabelAssembly_apply_none _
        (rho.relabelAssembly_apply_none hcell)]
  | some tile =>
      rw [UsedGlueMap.relabelAssembly_apply_some _
        (rho.relabelAssembly_apply_some hcell),
        rho.invGlueMap_relabelTile_relabelTile
          (S.facesUsed_of_usesOnly huses hcell)]

/-- Target-side assembly round trip at the `UsesOnly` boundary. -/
theorem relabelAssembly_invGlueMap_relabelAssembly (rho : SystemRelabeling S T)
    {assembly : RawAssembly d (GluePort LabelB)}
    (huses : UsesOnly T.tileSet assembly) :
    rho.relabelAssembly (rho.invGlueMap.relabelAssembly assembly) =
      assembly := by
  funext p
  cases hcell : assembly p with
  | none =>
      rw [rho.relabelAssembly_apply_none
        (UsedGlueMap.relabelAssembly_apply_none _ hcell)]
  | some tile =>
      rw [rho.relabelAssembly_apply_some
        (UsedGlueMap.relabelAssembly_apply_some _ hcell),
        rho.relabelTile_invGlueMap_relabelTile
          (T.facesUsed_of_usesOnly huses hcell)]

/-- The inverse system relabeling.  Its used-glue map is the choice-based
inverse; every compatibility field follows from the forward fields and the
round trips at the legal boundary (the seed is legal by `seed_usesOnly`, and
inventory tiles have used faces by definition). -/
noncomputable def symm (rho : SystemRelabeling S T) : SystemRelabeling T S where
  toUsedGlueMap := rho.invGlueMap
  strength_eq := fun label h => by
    have hstrength := rho.strength_eq (rho.invMap label h)
      (rho.invMap_used label h)
    rw [rho.map_invMap label h] at hstrength
    exact hstrength.symm
  tileSet_eq := by
    rw [rho.tileSet_eq, Finset.image_image]
    have hcongr :
        S.tileSet.image (rho.invGlueMap.relabelTile ∘ rho.relabelTile) =
          S.tileSet.image id :=
      Finset.image_congr fun tile htile =>
        rho.invGlueMap_relabelTile_relabelTile
          (S.facesUsed_of_mem_tileSet htile)
    rw [hcongr, Finset.image_id]
  seed_eq := by
    rw [rho.seed_eq]
    exact
      (rho.invGlueMap_relabelAssembly_relabelAssembly S.seed_usesOnly).symm
  temperature_eq := rho.temperature_eq.symm

/-- Source-side assembly round trip, phrased through `symm`. -/
theorem symm_relabelAssembly_relabelAssembly (rho : SystemRelabeling S T)
    {assembly : RawAssembly d (GluePort LabelA)}
    (huses : UsesOnly S.tileSet assembly) :
    rho.symm.relabelAssembly (rho.relabelAssembly assembly) = assembly :=
  rho.invGlueMap_relabelAssembly_relabelAssembly huses

/-- Target-side assembly round trip, phrased through `symm`. -/
theorem relabelAssembly_symm_relabelAssembly (rho : SystemRelabeling S T)
    {assembly : RawAssembly d (GluePort LabelB)}
    (huses : UsesOnly T.tileSet assembly) :
    rho.relabelAssembly (rho.symm.relabelAssembly assembly) = assembly :=
  rho.relabelAssembly_invGlueMap_relabelAssembly huses

/-- Checked assembly relabeling is injective at the `UsesOnly` boundary. -/
theorem relabelAssembly_inj (rho : SystemRelabeling S T)
    {c c' : RawAssembly d (GluePort LabelA)}
    (hc : UsesOnly S.tileSet c) (hc' : UsesOnly S.tileSet c')
    (h : rho.relabelAssembly c = rho.relabelAssembly c') : c = c' := by
  rw [← rho.symm_relabelAssembly_relabelAssembly hc, h,
    rho.symm_relabelAssembly_relabelAssembly hc']

/-- State-level source round trip.  Legality supplies the boundary. -/
theorem symm_relabelState_relabelState (rho : SystemRelabeling S T)
    (state : S.State) :
    rho.symm.relabelState (rho.relabelState state) = state :=
  Subtype.ext (rho.symm_relabelAssembly_relabelAssembly state.2.1)

/-- State-level target round trip. -/
theorem relabelState_symm_relabelState (rho : SystemRelabeling S T)
    (state : T.State) :
    rho.relabelState (rho.symm.relabelState state) = state :=
  Subtype.ext (rho.relabelAssembly_symm_relabelAssembly state.2.1)

/-- The legal state spaces of relabeled systems are equivalent.  Both
directions are the derived checked relabelings; classical choice enters only
through the inverse used-glue selection. -/
noncomputable def stateEquiv (rho : SystemRelabeling S T) :
    S.State ≃ T.State where
  toFun := rho.relabelState
  invFun := rho.symm.relabelState
  left_inv := rho.symm_relabelState_relabelState
  right_inv := rho.relabelState_symm_relabelState

/-! ### 3d. Dynamics transport

One-tile steps, finite histories, strict-omega sequences with their
pointwise-union limits, the broad finite-or-omega production relation,
producibility from the seed, and terminality all transport along
`relabelState`.  Backward directions are obtained from the same theorems
applied to `symm` plus the state round trips.
-/

/-- One-tile production transports: the fresh tile relabels into the image
inventory, vacancy is support-level, and placement commutes with checked
relabeling. -/
theorem oneStep_relabelState (rho : SystemRelabeling S T)
    {before after : S.State} (hstep : S.OneStep before after) :
    T.OneStep (rho.relabelState before) (rho.relabelState after) := by
  rcases hstep with ⟨p, tile, htile, hfree, hafter⟩
  refine ⟨p, rho.relabelTile tile, ?_, ?_, ?_⟩
  · rw [rho.tileSet_eq]
    exact Finset.mem_image_of_mem _ htile
  · exact (rho.vacant_relabelAssembly_iff before.1 p).mpr hfree
  · show rho.relabelAssembly after.1 =
      (rho.relabelAssembly before.1).place p (rho.relabelTile tile)
    rw [hafter, rho.relabelAssembly_place]

/-- Finite production transports step by step. -/
theorem finiteProduces_relabelState (rho : SystemRelabeling S T)
    {before after : S.State} (h : S.FiniteProduces before after) :
    T.FiniteProduces (rho.relabelState before) (rho.relabelState after) := by
  change Relation.ReflTransGen S.OneStep before after at h
  change Relation.ReflTransGen T.OneStep _ _
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (rho.oneStep_relabelState hstep)

/-- A strict-omega assembly sequence transports stage by stage. -/
def relabelOmegaSequence (rho : SystemRelabeling S T) {initial : S.State}
    (run : S.OmegaSequence initial) :
    T.OmegaSequence (rho.relabelState initial) where
  state n := rho.relabelState (run.state n)
  start := by rw [run.start]
  step n := rho.oneStep_relabelState (run.step n)

@[simp]
theorem relabelOmegaSequence_state (rho : SystemRelabeling S T)
    {initial : S.State} (run : S.OmegaSequence initial) (n : ℕ) :
    (rho.relabelOmegaSequence run).state n = rho.relabelState (run.state n) :=
  rfl

/-- The raw chain of a relabeled run is the payload-mapped raw chain. -/
theorem relabelOmegaSequence_toOmegaChain (rho : SystemRelabeling S T)
    {initial : S.State} (run : S.OmegaSequence initial) :
    (rho.relabelOmegaSequence run).toOmegaChain T =
      (run.toOmegaChain S).mapPayload rho.relabelTile := rfl

/-- Strict-omega limit transport: the pointwise union of the relabeled run
is the checked relabeling of the original pointwise union. -/
theorem relabelOmegaSequence_limitRaw (rho : SystemRelabeling S T)
    {initial : S.State} (run : S.OmegaSequence initial) :
    (rho.relabelOmegaSequence run).limitRaw T =
      rho.relabelAssembly (run.limitRaw S) := by
  unfold System.OmegaSequence.limitRaw
  rw [rho.relabelOmegaSequence_toOmegaChain run,
    Configuration.OmegaChain.limit_mapPayload]
  rfl

/-- Strict-omega limit-state transport. -/
theorem relabelOmegaSequence_limitState (rho : SystemRelabeling S T)
    {initial : S.State} (run : S.OmegaSequence initial) :
    (rho.relabelOmegaSequence run).limitState T =
      rho.relabelState (run.limitState S) :=
  Subtype.ext (rho.relabelOmegaSequence_limitRaw run)

/-- Omega production transports. -/
theorem omegaProduces_relabelState (rho : SystemRelabeling S T)
    {before after : S.State} (h : S.OmegaProduces before after) :
    T.OmegaProduces (rho.relabelState before) (rho.relabelState after) := by
  rcases h with ⟨run, hresult⟩
  exact ⟨rho.relabelOmegaSequence run, by
    rw [rho.relabelOmegaSequence_limitState run, hresult]⟩

/-- The paper's broad finite-or-omega production relation transports. -/
theorem produces_relabelState (rho : SystemRelabeling S T)
    {before after : S.State} (h : S.Produces before after) :
    T.Produces (rho.relabelState before) (rho.relabelState after) :=
  h.elim (fun hfinite => Or.inl (rho.finiteProduces_relabelState hfinite))
    (fun homega => Or.inr (rho.omegaProduces_relabelState homega))

/-- Broad production reflects along the relabeling: both directions hold at
the legal state boundary. -/
theorem produces_relabelState_iff (rho : SystemRelabeling S T)
    (before after : S.State) :
    T.Produces (rho.relabelState before) (rho.relabelState after) ↔
      S.Produces before after := by
  constructor
  · intro h
    have hback := rho.symm.produces_relabelState h
    rwa [rho.symm_relabelState_relabelState,
      rho.symm_relabelState_relabelState] at hback
  · exact rho.produces_relabelState

/-- Producibility from the distinguished seed transports. -/
theorem producible_relabelState (rho : SystemRelabeling S T)
    {state : S.State} (h : S.Producible state) :
    T.Producible (rho.relabelState state) := by
  have hproduces := rho.produces_relabelState h
  rwa [rho.relabelState_seedState] at hproduces

/-- Producibility reflects along the relabeling. -/
theorem producible_relabelState_iff (rho : SystemRelabeling S T)
    (state : S.State) :
    T.Producible (rho.relabelState state) ↔ S.Producible state := by
  constructor
  · intro h
    have hback := rho.symm.producible_relabelState h
    rwa [rho.symm_relabelState_relabelState] at hback
  · exact rho.producible_relabelState

/-- Terminality transports and reflects: outgoing one-tile steps correspond
exactly through the relabeling and its inverse. -/
theorem terminal_relabelState_iff (rho : SystemRelabeling S T)
    (state : S.State) :
    T.Terminal (rho.relabelState state) ↔ S.Terminal state := by
  constructor
  · intro hterminal after hstep
    exact hterminal (rho.relabelState after) (rho.oneStep_relabelState hstep)
  · intro hterminal after hstep
    have hback := rho.symm.oneStep_relabelState hstep
    rw [rho.symm_relabelState_relabelState] at hback
    exact hterminal (rho.symm.relabelState after) hback

/-! ### 3e. The checked target tile map

The block-representation transport consumes a target relabeling through one
checked map on decoded tiles: inventory tiles relabel, foreign decoder
outputs sanitize to `none`.  The sanitizing branch never fires on a
representation whose range lies in the legal inventory.
-/

/-- Checked tile map for representation transport: inventory tiles relabel,
foreign tiles are rejected. -/
def checkedTile (rho : SystemRelabeling S T)
    (tile : TileType d (GluePort LabelA)) :
    Option (TileType d (GluePort LabelB)) :=
  if tile ∈ S.tileSet then some (rho.relabelTile tile) else none

theorem checkedTile_of_mem (rho : SystemRelabeling S T)
    {tile : TileType d (GluePort LabelA)} (h : tile ∈ S.tileSet) :
    rho.checkedTile tile = some (rho.relabelTile tile) := if_pos h

theorem checkedTile_of_notMem (rho : SystemRelabeling S T)
    {tile : TileType d (GluePort LabelA)} (h : tile ∉ S.tileSet) :
    rho.checkedTile tile = none := if_neg h

end SystemRelabeling

/-! ## 4. Regressions

Two concrete systems witness the interface at its intended generality:

* the ambient carriers differ (`Fin 3` versus the infinite carrier `ℕ`) and
  both sides have unused labels, which the relabeling never touches;
* the two used source glues carry *equal* strengths yet remain distinct in
  the image — renaming is by identity of labels, never by strength.

Both systems are singleton-seed temperature-one systems built from the
repository's `SingletonRoot` kit.
-/

namespace SystemRelabeling

/-- Regression tile over the ambient carrier `Fin 3`: glue `0` east, glue
`1` west, so exactly the labels `0` and `1` are used and `2` is not. -/
def regressionTileA : TileType 1 (GluePort (Fin 3)) := fun e =>
  match e.sign with
  | .positive => some 0
  | .negative => some 1

/-- Regression tile over the infinite ambient carrier `ℕ`: the intended
image of `regressionTileA` under `0 ↦ 10`, `1 ↦ 20`. -/
def regressionTileB : TileType 1 (GluePort ℕ) := fun e =>
  match e.sign with
  | .positive => some 10
  | .negative => some 20

/-- Source regression system: ambient alphabet `Fin 3`, all strengths `1`
(so the two used glues have duplicate strengths), singleton seed. -/
def regressionSystemA : System 1 (Fin 3) where
  glue := ⟨fun _ => 1⟩
  tileSet := {regressionTileA}
  seed := System.SingletonRoot.raw Geometry.Position.origin regressionTileA
  temperature := 1
  temperature_pos := one_pos
  seed_finite := by
    rw [System.SingletonRoot.raw_support]
    exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p tile htile
    by_cases hp : p = Geometry.Position.origin
    · subst hp
      rw [System.SingletonRoot.raw_root] at htile
      rw [Finset.mem_singleton]
      exact (Option.some.inj htile).symm
    · rw [System.SingletonRoot.raw_of_ne _ hp] at htile
      exact absurd htile (by simp)
  seed_stable :=
    stable_one_of_bindingConnected
      (System.SingletonRoot.raw_bindingConnected _ _ _)

/-- Target regression system over the infinite ambient carrier `ℕ`. -/
def regressionSystemB : System 1 ℕ where
  glue := ⟨fun _ => 1⟩
  tileSet := {regressionTileB}
  seed := System.SingletonRoot.raw Geometry.Position.origin regressionTileB
  temperature := 1
  temperature_pos := one_pos
  seed_finite := by
    rw [System.SingletonRoot.raw_support]
    exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p tile htile
    by_cases hp : p = Geometry.Position.origin
    · subst hp
      rw [System.SingletonRoot.raw_root] at htile
      rw [Finset.mem_singleton]
      exact (Option.some.inj htile).symm
    · rw [System.SingletonRoot.raw_of_ne _ hp] at htile
      exact absurd htile (by simp)
  seed_stable :=
    stable_one_of_bindingConnected
      (System.SingletonRoot.raw_bindingConnected _ _ _)

@[simp]
theorem regressionSystemA_tileSet :
    regressionSystemA.tileSet = {regressionTileA} := rfl

@[simp]
theorem regressionSystemB_tileSet :
    regressionSystemB.tileSet = {regressionTileB} := rfl

/-- Glue `0` is used: it sits on the positive face of the inventory tile. -/
theorem regressionA_used_zero : regressionSystemA.UsedLabel 0 :=
  ⟨regressionTileA, Finset.mem_singleton_self _, ⟨0, .positive⟩, rfl⟩

/-- Glue `1` is used: it sits on the negative face of the inventory tile. -/
theorem regressionA_used_one : regressionSystemA.UsedLabel 1 :=
  ⟨regressionTileA, Finset.mem_singleton_self _, ⟨0, .negative⟩, rfl⟩

/-- The used alphabet of the source regression system is exactly `{0, 1}`. -/
theorem regressionA_usedLabel_cases {label : Fin 3}
    (h : regressionSystemA.UsedLabel label) : label = 0 ∨ label = 1 := by
  rcases h with ⟨tile, htile, e, hface⟩
  rw [regressionSystemA_tileSet, Finset.mem_singleton] at htile
  subst htile
  cases hsign : e.sign
  · rw [show regressionTileA e = some 1 by
      rw [regressionTileA, hsign]] at hface
    exact Or.inr (Option.some.inj hface).symm
  · rw [show regressionTileA e = some 0 by
      rw [regressionTileA, hsign]] at hface
    exact Or.inl (Option.some.inj hface).symm

/-- The ambient label `2` is unused: the relabeling never inspects it. -/
theorem regressionA_not_used_two : ¬regressionSystemA.UsedLabel 2 := by
  intro h
  rcases regressionA_usedLabel_cases h with h2 | h2 <;>
    exact absurd h2 (by decide)

/-- Duplicate strengths on distinct used labels: the regression map must
separate `0` and `1` even though both carry strength `1`. -/
theorem regressionA_duplicate_strengths :
    regressionSystemA.glue.strength 0 = regressionSystemA.glue.strength 1 :=
  rfl

/-- The regression used-glue map `0 ↦ 10`, `1 ↦ 20` into the infinite
carrier `ℕ`.  Injectivity is by identity of used labels, not by strength. -/
def regressionGlueMap : UsedGlueMap regressionSystemA ℕ where
  map label _ := if label = 0 then 10 else 20
  map_injective := by
    intro a ha b hb h
    rcases regressionA_usedLabel_cases ha with rfl | rfl <;>
      rcases regressionA_usedLabel_cases hb with rfl | rfl <;>
        first
          | rfl
          | (revert h; decide)

/-- The checked tile relabeling sends the source regression tile exactly to
the target regression tile. -/
theorem regression_relabelTile :
    regressionGlueMap.relabelTile regressionTileA = regressionTileB := by
  funext e
  rw [UsedGlueMap.relabelTile_apply]
  cases hsign : e.sign
  · rw [show regressionTileA e = some 1 by rw [regressionTileA, hsign],
      regressionGlueMap.relabelPort_some_of_used regressionA_used_one,
      show regressionTileB e = some 20 by rw [regressionTileB, hsign]]
    rfl
  · rw [show regressionTileA e = some 0 by rw [regressionTileA, hsign],
      regressionGlueMap.relabelPort_some_of_used regressionA_used_zero,
      show regressionTileB e = some 10 by rw [regressionTileB, hsign]]
    rfl

/-- The complete carrier-change regression: a `SystemRelabeling` from the
`Fin 3` system onto the `ℕ` system.  It exercises a different ambient
carrier with unused labels on both sides and duplicate used strengths. -/
def regressionRelabeling :
    SystemRelabeling regressionSystemA regressionSystemB where
  toUsedGlueMap := regressionGlueMap
  strength_eq := fun _ _ => rfl
  tileSet_eq := by
    rw [show regressionSystemB.tileSet = {regressionTileB} from rfl,
      show regressionSystemA.tileSet = {regressionTileA} from rfl,
      Finset.image_singleton, regression_relabelTile]
  seed_eq := by
    show System.SingletonRoot.raw Geometry.Position.origin regressionTileB =
      regressionGlueMap.relabelAssembly
        (System.SingletonRoot.raw Geometry.Position.origin regressionTileA)
    funext p
    by_cases hp : p = Geometry.Position.origin
    · subst hp
      rw [System.SingletonRoot.raw_root,
        UsedGlueMap.relabelAssembly_apply_some _
          (System.SingletonRoot.raw_root _ _),
        regression_relabelTile]
    · rw [System.SingletonRoot.raw_of_ne _ hp,
        UsedGlueMap.relabelAssembly_apply_none _
          (System.SingletonRoot.raw_of_ne _ hp)]
  temperature_eq := rfl

/-- Transport regression: the relabeled source seed state is producible in
the target regression system. -/
theorem regression_producible_transport :
    regressionSystemB.Producible
      (regressionRelabeling.relabelState regressionSystemA.seedState) :=
  regressionRelabeling.producible_relabelState
    regressionSystemA.seed_producible

end SystemRelabeling

end ATAM
end Tile
