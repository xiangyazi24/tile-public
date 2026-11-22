/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.GateFibre
public import Tile.Construction.Labels.LabelOwnershipR1FrameZero
public import Tile.Construction.FrameZero.ReaderDrop
public import Tile.Construction.Labels.LabelOwnershipR1Seed
public import Tile.Construction.Labels.LabelOwnershipR1DRP
public import Tile.Construction.Prefix.EvenSourceLabels
import all Init.Data.Repr

@[expose] public section


/-!
# GateFibre, part 2: the structural families `.f`, `.drp`, `.seed`, `.z10b`; the codebook facts

`Tile.Construction.Family.GateFibre` reduced `GateFibre` to 8 family exclusions (`GateFreeRest`).
This file closes the structural ones and splits the rest to one hypothesis per generated table.

## Proved free of the gate label (every frame and side)

* `.f` (`f_free`): the five frame-zero components TRV, DELAY, LFT, TDM, TDN and the TDN.12
  runtime image — the census walk of `Tile.Construction.Seed.ForeignLabelCensusHard`
  (§FLCTrv…FLCTdn) ported verbatim with the separator `Sep`/`Stem` re-targeted to the gate head
  `c43-r1-ret[D,gate]#side` (prefix-incomparable stems); every literal stem check is re-run against
  the new target.
* `.z10b` (`z10b_free`): the `Head` machinery of
  `Tile.Construction.Seed.ForeignLabelCensusFrameZero`, re-targeted (one character, at some position
  `< 23`, differs from the gate head).
* `.seed` (`seed_free`): `SEED:` bonds, the DRP launch `c43-r1-DRP:…` and the TDN launch
  `c43-r1-north[…`, through the source normalization (new; the census excluded `.seed`).
* `.drp` (`drp_free`): the PROBE spellings relabelled `c43-r1- ↦ c43-r1-DRP:` (`replace_keep`,
  `replace_hit`), the DRP serial route, forks, heads and launches (new; the census excluded
  `.drp`).

## Generated tables (one named hypothesis each; `GateTables`, `gateFibre_of_tables`)

* RET label table `Tile.Construction.Return.RoleData.labelName`: `RetLabelsSep`,
  `RetStrippedNoHash`, `RetSideRename`, `RetGateIndex kG`;
* RET row table `Tile.Construction.Return.Generated.tileRows`: `RetRowsNoGateInput kG`;
* SELECT codebooks `Tile.Construction.Family.SelectSpelling.evenTemplates`, `oddTemplates`,
  `evenPrivate`, `oddPrivate`: `CbpEvenTemplates`, `CbpOddTemplates`, `CbpEvenPrivate`,
  `CbpOddPrivate`;
* Q6E codebook `Tile.Construction.Prefix.EvenLabelData.labelAt`: `Q6ECodebookGate`.

**Correction to `Tile.Construction.Family.GateFibre.GateFreeRest`.**  Its fields `ret`/`retSide`
asked the RET family to carry the gate label on *no* face.  That is false for the owner's side and
frame: DSTOP carries exactly `c43-r1-ret[D,gate]#side<s>@F<frame>` on its producing face
(`RET-BGATE-SEAM.md`: each tagged gate label has one producer, `RET_DSTOP`).  The fibre only needs
the gate's input face; here the RET exclusion is face-aware (`GateFreeAt`, `ret_freeAt`,
`retSide_freeAt`): a tagged RET label equal to the target forces its side, frame and gate index
(`tag_parse`), and then its source face is `+y`, excluded by the row table.

## LaunchFibre and the pin of `a.f`

`famNS2` (`Tile.Construction.Family.FamNativeSelected2.SelArg2`) leaves `a.f` free; the pin is
`R5PinnedRenderers.PinnedSel` (`a.f = renderSelect (sideIdx a.d) odd`).  For a pinned argument
`hpin_pinned` holds by definition, and `launchFibre_pinned` reduces `LaunchFibre` to the
installed launch fibre being the render of the header LU.  The indices agree structurally
(`bfIndex_sideIdx`, `cbpFrame_sideIdx`, `totalFrame_tie`).  `launchFibre_conflict`: the fibre is a
singleton, so `LaunchFibre` for two arguments of one gate forces equal first tiles — the pinned
family admits both parities, while the gate launches only the even `lo[e,e:kH.sel,3]`; so
`LaunchFibre` can hold for both parities only if the even and odd LU renders coincide.

No `sorry`, `axiom` or `native_decide`; `decide` only on literal strings and fixed small cases.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.GateFibre2

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Seed.RootedNative (replace_keep replace_hit NoStartIn)
open Tile.Construction.Family.GateFibre (G inputLabel_eq GateFree)

/-! ## 0. Separating stems for the gate target

The census machinery of `Tile.Construction.Seed.ForeignLabelCensusHard` (`Sep`, `Stem`, the stem
tactics) with the target namespace `c43-r1-ret[D,gate]#side` in place of `SEED:`/`c43-r1-DRP:`: a
stem separates when it is nonempty and prefix-incomparable with `G`. -/

/-- The target head as a character list. -/
def gStem : List Char := G.toList

/-- A literal stem `p` separates from the gate target. -/
def Sep (p : String) : Prop :=
  p.toList ≠ [] ∧ ¬ p.toList <+: gStem ∧ ¬ gStem <+: p.toList

instance (p : String) : Decidable (Sep p) := by unfold Sep gStem G; infer_instance

/-- A separating stem followed by anything is not the target. -/
theorem ne_of_sep {p rest : String} (hp : Sep p) (s frame : Fin 4) :
    p ++ rest ≠ Tile.Construction.Frames.FrozenBgateSides.inputLabel s frame := by
  obtain ⟨-, hD1, hD2⟩ := hp
  intro hout
  rw [inputLabel_eq] at hout
  have h := congrArg String.toList hout
  rw [String.toList_append, String.toList_append] at h
  have hp1 : p.toList <+: gStem ++ (toString s.val ++
      Tile.Construction.Frames.Frozen.suffix frame).toList :=
    ⟨rest.toList, h⟩
  have hp2 : gStem <+: gStem ++ (toString s.val ++ Tile.Construction.Frames.Frozen.suffix
      frame).toList :=
    List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hp1 hp2 with h' | h'
  · exact hD1 h'
  · exact hD2 h'

/-- `ℓ` begins with a separating literal stem. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p ∧ ℓ = p ++ rest

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem Stem.ne {ℓ : String} (h : Stem ℓ) (s frame : Fin 4) :
    ℓ ≠ Tile.Construction.Frames.FrozenBgateSides.inputLabel s frame := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ne_of_sep hp s frame

theorem str_toString (s : String) : toString s = s := rfl

macro "gstem_tac" : tactic =>
  `(tactic| repeat (first | exact Stem.lit (by decide) | apply Stem.append))


/-! ### Component `TRV` (separating stems on every face) -/
/-!
# Separating stems of the TRAVEL (TRV) and DELAY component labels

Every face label of the frame-zero TRAVEL family `trvFamily` and every
(tagged) face label of the DELAY family `delayFamily` begins with a
separating literal stem (`Stem`): a literal that does not start with `S`
and is prefix-incomparable with `c43-r1-DRP:`.

The proof is a structural walk over the source generators.  Every TRV
label is one of
* a north17 station port `northPortSpell g` (head `c43-r1-north[north17[`),
* a guide port `guidePortSpell` (heads `c43-r1-guide-in[`, `c43-r1-edge[`,
  `c43-r1-guide-fork[`),
* a reset start (`c43-r1-reset-start[`),
* a keyed route label `routeLabel k family fields` with a literal family
  (`c43-r1-edge`, `c43-r1-reset-…`),
* a receiver launch `nextLaunch p k` (a TRV, DELAY, TDM or TDN north17 `lo`
  port, all with head `c43-r1-north[north17[base,`).
Every DELAY label constructor is spelled with one of the analogous heads,
the unused excursion fallback `UNUSED-EXCURSION-LABEL`, or the gate base
`c43-r1-north[north17[base,lo[e,e:kTRV.H`.
-/

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-! ## Tiles and placed lists all of whose labels have a stem -/

/-! ## TRAVEL label spellings -/

/-! ## TRAVEL station tiles -/

/-! ## TRAVEL keyed return routes -/

/-! ## DELAY labels -/

end FLCTrv


/-! ### Component `LFT` (separating stems on every face) -/
/-!
# Separating stems of every LFT face label

Every face label of the R5 LFT String family (`lftFamily`: the sheared LIFT_1
station and keyed-route families, and the LFT.2/3 copy passes) begins with a
separating literal stem (`Stem`).

Proof architecture.
* `Good p` strengthens `Sep p` by asking that neither LFT1 renaming pattern
  (`LFT1.END.LFT1D`, `LFT1D`) can start inside `p`; `LStem` is the matching
  stem predicate.  Every LIFT_1 source label (north17 ports, guide ports,
  reset start, keyed route labels, receiver launch, shear bridge labels) is an
  `LStem`, by its literal head.
* `TileIn P t` says every present face of `t` satisfies `P`; `AllIn P xs`
  lifts it to placed-tile lists.  The source constructors (`tile2`,
  `serialTile`, `setFace`, the station edits, the shear) preserve `AllIn P`
  whenever their new labels satisfy `P`.
* The copy spelling `copySpell` (two `String.replace`s, then a mode suffix)
  sends an `LStem` label to a `Stem` label: `replace_keep` keeps the good
  literal stem.
-/


namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control
open Tile.Construction.Passes.Lift.Lft1Spelling
open Tile.Construction.Passes.Lift.Lft1Reader
open Tile.Construction.Passes.Lift.Lft1Store
open Tile.Construction.Passes.Lift.Lft1Return
open Tile.Construction.Passes.Lift.Lft1Guide
open Tile.Construction.Passes.Lift.Lft1Station
open Tile.Construction.Passes.Lift.Lft1Route
open Tile.Construction.Passes.Lift.Lft1Shear

/-! ## Rename-stable stems -/

/-- A separating literal stem in which no LFT1 renaming pattern can start. -/
def LftGood (p : String) : Prop :=
  Sep p ∧ NoStartIn p "LFT1.END.LFT1D" ∧ NoStartIn p "LFT1D"

instance (p : String) : Decidable (LftGood p) := by unfold LftGood; infer_instance

/-- `ℓ` begins with a rename-stable separating literal stem. -/
def LStem (ℓ : String) : Prop := ∃ p rest, LftGood p ∧ ℓ = p ++ rest

theorem LStem.lit {ℓ : String} (h : LftGood ℓ) : LStem ℓ := ⟨ℓ, "", h, by simp⟩

theorem LStem.append {ℓ : String} (h : LStem ℓ) (x : String) : LStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem LStem.stem {ℓ : String} (h : LStem ℓ) : Stem ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest, hp.1, rfl⟩

macro "glstem_tac" : tactic =>
  `(tactic| repeat (first | exact LStem.lit (by decide) | apply LStem.append))

/-! ## LIFT_1 source labels -/

theorem northPort_lstem (g : NorthPort) : LStem (northPortSpell g) := by
  cases g <;>
    (dsimp only [northPortSpell, northBase]; try simp only [← String.append_assoc]) <;>
    glstem_tac

/-! ## Face predicates on tiles and placed lists -/

/-- Every present face of `t` carries a label satisfying `P`. -/
def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

section Generic
variable {P : String → Prop}

theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : P g₁) (h₂ : P g₂) : TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

/-! ### The +7 shear -/

variable (hsh : ∀ g k, P (shearLabel g k))
include hsh

end Generic

/-! ## LIFT_1 stations -/

/-- Close a `TileIn LStem` goal for a two-face tile of north17 ports. -/
macro "gnorth2_tac" : tactic =>
  `(tactic| exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))

/-! ## LIFT_1 keyed routes -/

/-! ## LFT.2/3 copy passes -/

/-! ## The headline -/

end FLCLft


/-! ### Component `TDM` (separating stems on every face) -/
/-!
# Separating stems on every face of the TDM component

Every nonblank face label of every physical tile of
`Tile.Construction.Passes.Tdm.PassFamily.componentFamily` (stations with their north17 and
outer-shear bridges, the 63-tile guide, the decision fork, and the sheared
keyed return route) begins with a separating literal stem in the sense of
`Stem`.  The proof is structural: each label constructor of the TDM source
grammar is shown to begin with one of the literals
`c43-r1-north[`, `c43-r1-guide-in[`, `c43-r1-edge[`, `c43-r1-guide-fork[`,
`c43-r1-shear[`, `c43-r1-reset-…`, and each tile constructor is shown to
place only such labels on its faces.  No stock or index type is enumerated.
-/


namespace FLCTdm

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-! ## Label constructors -/

theorem modeSpell_stem {a : String} (h : Stem a) (μ : Mode) : Stem (modeSpell μ a) :=
  h.append _

theorem baseLab_stem (μ : Mode) (family : String) (fields : List String) :
    Stem (Tile.Construction.Passes.Tdm.North.baseLab μ family fields) := by
  unfold Tile.Construction.Passes.Tdm.North.baseLab
  apply modeSpell_stem
  gstem_tac

theorem localLab_stem (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String) : Stem (Tile.Construction.Passes.Tdm.North.localLab j μ p family
        fields) :=
  baseLab_stem _ _ _

theorem transitionLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String) :
    Stem (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family fields) :=
  baseLab_stem _ _ _

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    Stem (Tile.Construction.Passes.Tdm.North.lo j μ p k) := localLab_stem _ _ _ _ _

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    Stem (Tile.Construction.Passes.Tdm.North.sa j μ p b) := localLab_stem _ _ _ _ _

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : Stem (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n o) := by
  unfold Tile.Construction.Passes.Tdm.North.bridgeLab
  apply modeSpell_stem
  gstem_tac

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    Stem (guidePortSpell j p g) := by
  cases g <;> (dsimp only [guidePortSpell]; try simp only []) <;> gstem_tac

theorem shearSpelling_stem (c : String) (k : Nat) :
    Stem (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  gstem_tac

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.resetStart
  apply modeSpell_stem
  gstem_tac

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · (dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase]; try simp only [])
    gstem_tac

/-! ## Tiles whose every face carries a stem -/

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : Stem g) :
    TileStem (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

/-! ## Lists of placed tiles -/

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : Tile.Construction.Passes.Tdm.North.Move}
    {L : List Tile.Construction.Passes.Tdm.North.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List Tile.Construction.Passes.Tdm.North.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α) (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

/-- Discharge a label-stem goal produced by the station grammar. -/
macro "glab_tac" : tactic =>
  `(tactic| with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _
    | exact transitionLab_stem _ _ _ _ _ _
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)

/-- Discharge a tile-stem goal built from `tile2`/`tile3`/`withFace`/`if`. -/
macro "gtile_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | glab_tac))

/-- Peel a list of placed tiles. -/
macro "gmoves_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; gtile_tac)))

/-! ## Station -/

/-! ## Guide and fork -/

/-! ## Sheared keyed return route -/

/-- Discharge a keyed route label of a literal family. -/
macro "groute_lab" : tactic =>
  `(tactic| first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
        Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend]
       apply modeSpell_stem
       gstem_tac))

end TdmHard

end FLCTdm


/-! ### Component `TDN` (separating stems on every face) -/
/-! # Separating stems for the R5 F0 TDN component

Every face label of every tile of the F0 TDN component
(`Tile.Construction.Family.F0Tdn.componentFamily`: the sheared copy stations, the
63-cell guide, the decision fork and the keyed return route) begins with a
separating literal stem in the sense of `Sep`.

All TDN spellings are source formulas whose head is one of the literals
`c43-r1-north[north17[base,` (the `northBase` wrapping of every station
label, including `lo` launches and the pass-12 `Q6SER` launch),
`c43-r1-north[north17[bridge,` (cut bridges), `c43-r1-shear[tdn,` (outer
shear chains), `c43-r1-guide-in[`, `c43-r1-edge[guide,`, `c43-r1-guide-fork[`,
`c43-r1-reset-start[`, and `c43-r1-<family>` for the keyed route families
`edge`, `reset-tail-fork`, `reset-lower`, `reset-west-in`, `reset-arrive`,
`reset-upper`.  None begins with `S` and none is comparable with
`c43-r1-DRP:`.

The proof is structural: a tile predicate `TS` ("every present face is
`Stem`") is closed under the tile constructors (`tile2`, `tile3`, `withFace`,
`serialTile`, `if`), and each source generator is walked by its definition.
-/


namespace FLCTdn

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-! ## Tile-level closure -/

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Stem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Stem l

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : Stem g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TS (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TS (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (Tile.Construction.Family.F0Tdm.withFace t f v) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-! ## Label stems -/

theorem northBase_stem (raw : String) : Stem (northBase raw) := by
  unfold northBase; gstem_tac

theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : Stem (lo j p k) := by
  unfold Tile.Construction.Passes.Tdn.Core.lo; exact northBase_stem _

theorem q6serLaunch_stem (p : Parity) : Stem (q6serLaunch p) := by
  unfold q6serLaunch; exact northBase_stem _

theorem nextLaunch_stem (j : Pass) (p : Parity) : Stem (nextLaunch j p) := by
  unfold nextLaunch; split
  · exact lo_stem _ _ _
  · exact q6serLaunch_stem _

theorem shear_stem (crossed : String) (k : Nat) : Stem (shearSpelling crossed k) := by
  unfold shearSpelling; gstem_tac

theorem guideIn_stem (j : Pass) (p : Parity) : Stem (guideIn j p) := by
  unfold guideIn; gstem_tac

theorem guideEdge_stem (j : Pass) (p : Parity) (k : Fin 62) : Stem (guideEdge j p k) := by
  unfold guideEdge; gstem_tac

theorem guideFork_stem (j : Pass) (p : Parity) : Stem (guideFork j p) := by
  unfold guideFork; gstem_tac

theorem resetStart_stem (j : Pass) (p : Parity) : Stem (resetStart j p) := by
  unfold resetStart; gstem_tac

theorem baseLab_stem (family : String) (fields : List String) :
    Stem (Tile.Construction.Passes.Tdn.Station.baseLab family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.baseLab; exact northBase_stem _

theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String) :
    Stem (Tile.Construction.Passes.Tdn.Station.localLab j p family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.localLab; exact baseLab_stem _ _

theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String) :
    Stem (Tile.Construction.Passes.Tdn.Station.transitionLab j p b family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.transitionLab; exact baseLab_stem _ _

theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.sa j p b) := by
  unfold Tile.Construction.Passes.Tdn.Station.sa; exact localLab_stem _ _ _ _

theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b n o) := by
  unfold Tile.Construction.Passes.Tdn.Station.bridgeLab; gstem_tac

/-- A keyed route label stems as soon as `c43-r1-` followed by its family
separates. -/
theorem routeLabel_stem (j : Pass) (family : String) (fields : List String)
    (h : Sep ("c43-r1-" ++ family)) :
    Stem (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel Tile.Construction.Passes.Tdn.Route.keyed
  exact (((((Stem.lit h).append _).append _).append _).append _).append _

theorem tailEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.tailEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

theorem tailFork_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.tailFork j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerStart_stem (j : Pass) (p : Parity) (f : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Route.lowerStart j p f) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerEdge_stem (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.lowerEdge j p f i) :=
  routeLabel_stem _ _ _ (by decide)

theorem westIn_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.westIn j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem westEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.westEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

theorem westArrive_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.westArrive j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem upperStart_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.upperStart j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem headEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.headEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

/-- Close every `Stem`/`TS`/`OS` goal built from the TDN constructors. -/
macro "gts_tac" : tactic =>
  `(tactic| repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _
      | exact transitionLab_stem _ _ _ _ _
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

/-! ## Stations -/

/-! ## Guide and fork -/

/-! ## Keyed return route -/

/-! ## Assembly -/

end TdnStem

end FLCTdn

/-! ## 1. `.f`: the five structural components and the TDN.12 runtime image -/

/-! ## 2. `.z10b`: one separating character

The `Head` machinery of `Tile.Construction.Seed.ForeignLabelCensusFrameZero` with the gate target: a
label has a character, at some position `k < 23`, different from `c43-r1-ret[D,gate]#side`'s. -/

namespace FLCZ10B

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- The target head, spelled out. -/
abbrev gList : List Char :=
  ['c','4','3','-','r','1','-','r','e','t','[','D',',','g','a','t','e',']','#','s','i','d','e']

theorem gList_eq : G.toList = gList := by decide

/-- One separating character from the gate target. -/
def Head (ℓ : String) : Prop :=
  ∃ k, k < 23 ∧ ∃ c, ℓ.toList[k]? = some c ∧ some c ≠ gList[k]?

theorem Head.ne {ℓ : String} (h : Head ℓ) (s frame : Fin 4) :
    ℓ ≠ Tile.Construction.Frames.FrozenBgateSides.inputLabel s frame := by
  obtain ⟨k, hk, c, hc, hne⟩ := h
  intro he
  apply hne
  rw [← hc, he, inputLabel_eq, String.toList_append, gList_eq,
    List.getElem?_append_left (by simpa using hk)]

theorem Head.append {ℓ : String} (h : Head ℓ) (x : String) : Head (ℓ ++ x) := by
  obtain ⟨k, hk, c, hc, hne⟩ := h
  refine ⟨k, hk, c, ?_, hne⟩
  rw [String.toList_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]

theorem head_at (ℓ : String) (k : Nat) (hk : k < 23)
    (hkn : ℓ.toList[k]? ≠ none) (hkd : ℓ.toList[k]? ≠ gList[k]?) : Head ℓ := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hkn
  exact ⟨k, hk, c, hc, fun h => hkd (by rw [hc, h])⟩

macro "ghead_tac" : tactic => `(tactic| first
  | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
  | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
  | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
  | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
  | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
  | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
  | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done)))

/-! ## Seed block: LEG support/controller roles, the gate predecessor, the
private DROP7 root -/

/-! ## DROP block: the old (B0) and private (Q6SER) DROP7 writers -/

/-! ## Core: odd stations, working reset, return, seal, repaired PROBE -/

end FLCZ10B

/-! ## 3. `.seed`: `SEED:` bonds and the DRP/TDN launches -/

/-! ## 4. `.drp`: the DRP relabel `c43-r1- ↦ c43-r1-DRP:` and the DRP route spellings -/

/-! ## 5. `.cbp`: the side rename on the four SELECT codebooks (one fact per codebook) -/

section CBP

open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Seed.RootedNative (CBPNative cbpLft CBPCodebookNamespaced
  cbp_native_class Pre)

/-- Codebook `Tile.Construction.Family.SelectSpelling.evenTemplates`: every class template is
`c43-r1-BF0:`-rooted. -/
def CbpEvenTemplates : Prop :=
  ∀ (i : Nat) (t : Nat × Bool × String), evenTemplates[i]? = some t → Pre "c43-r1-BF0:" t.2.2
/-- Codebook `Tile.Construction.Family.SelectSpelling.oddTemplates`. -/
def CbpOddTemplates : Prop :=
  ∀ (i : Nat) (t : Nat × Bool × String), oddTemplates[i]? = some t → Pre "c43-r1-BF0:" t.2.2
/-- Codebook `Tile.Construction.Family.SelectSpelling.evenPrivate`: every route-private entry is
CBP-native. -/
def CbpEvenPrivate : Prop := ∀ (i : Nat) (x : String), evenPrivate[i]? = some x → CBPNative x
/-- Codebook `Tile.Construction.Family.SelectSpelling.oddPrivate`. -/
def CbpOddPrivate : Prop := ∀ (i : Nat) (x : String), oddPrivate[i]? = some x → CBPNative x

end CBP

/-! ## 6. `.q6e`: one fact on the Q6E codebook -/

section Q6E

/-- Codebook `Tile.Construction.Prefix.EvenLabelData.labelAt`: every entry has a gate-separated stem
or is the lookup default `""`. -/
def Q6ECodebookGate : Prop :=
  ∀ k : Nat, Stem (Tile.Construction.Prefix.EvenLabelData.labelAt k) ∨
      Tile.Construction.Prefix.EvenLabelData.labelAt k = ""

end Q6E

/-! ## 7. The RET families: direction-aware, from one fact per generated RET table

The RET stock spells exactly the gate namespace: DSTOP (a `realD` row) carries
`c43-r1-ret[D,gate]#side<s>@F<frame>` on its producing face (`RET-BGATE-SEAM.md`: each tagged
gate label has one producer, `RET_DSTOP`).  So the direction-blind `GateFree` is **false** for
the RET family of the owner's side and frame (this was
`Tile.Construction.Family.GateFibre.GateFreeRest.ret/retSide`); the fibre only needs the
gate's *input* face `rotD frame s yp`, which is `GateFreeAt`. -/

section Ret

open Tile.Construction.Return.SourceDecomposition
open Tile.Construction.Return.RetNativeJ (rotD)
open Tile.Construction.Native.QT (rhoPow)
open Tile.Construction.Return.Generated (Label)

abbrev ypC : Direction 3 := Tile.Construction.Labels.CDprime.yp

/-- A family carries the target label on no face that is the gate's input face. -/
def GateFreeAt (s frame : Fin 4) (f : Fam) : Prop :=
  (r5Inventory.family f).FaceLabelsIn
    (fun e l => e = rotD frame s ypC → l ≠ Tile.Construction.Frames.FrozenBgateSides.inputLabel s
        frame)

theorem GateFree.at {s frame : Fin 4} {f : Fam} (h : GateFree s frame f) : GateFreeAt s frame f :=
  fun i e l hl _ => h i e l hl

/-- Table `Tile.Construction.Return.RoleData.labelName`: every RET source label begins with a
gate-separated stem (they are `c43-r1-RET:…` or the PRB literal). -/
def RetLabelsSep : Prop := ∀ k : Label, Stem (Tile.Construction.Return.RoleData.labelName k)

/-- Table `Tile.Construction.Return.RoleData.labelName`: no stripped label contains `#`. -/
def RetStrippedNoHash : Prop := ∀ k : Label, '#' ∉ (stripDriver (sourceName k)).toList

/-- Table `Tile.Construction.Return.RoleData.labelName`: the side rename rewrites exactly the
trailing `#side0`. -/
def RetSideRename : Prop :=
  ∀ (k : Label) (s : Fin 4), s ≠ 0 →
    Tile.Construction.Return.Side.sideLabel s (repairName k) =
      stripDriver (sourceName k) ++ ("#side" ++ toString s.val)

/-- Table `Tile.Construction.Return.RoleData.labelName`: one index strips to the gate stem. -/
def RetGateIndex (kG : Label) : Prop :=
  ∀ k : Label, stripDriver (sourceName k) = "c43-r1-ret[D,gate]" → k = kG

/-- Table `Tile.Construction.Return.Generated.tileRows`: no RET row carries the gate label on
`+y`. -/
def RetRowsNoGateInput (kG : Label) : Prop :=
  ∀ (i : Fin 305) (t : PhysicalTile 3 Label), sourceTile? i = some t → t ypC ≠ some kG

theorem split_hash : ∀ {a1 a2 b1 b2 : List Char}, '#' ∉ a1 → '#' ∉ a2 →
    a1 ++ '#' :: b1 = a2 ++ '#' :: b2 → a1 = a2 ∧ b1 = b2
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], c :: a2, _, _, _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h2
  | c :: a1, [], _, _, h1, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1.symm ▸ List.mem_cons_self) h1
  | c :: a1, c' :: a2, _, _, h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨e1, e2⟩ := split_hash (fun hm => h1 (List.mem_cons_of_mem _ hm))
      (fun hm => h2 (List.mem_cons_of_mem _ hm)) h
    exact ⟨by rw [e1], e2⟩

theorem tag_digit (s' j s frame : Fin 4)
    (h : toString s'.val ++ Tile.Construction.Frames.Frozen.suffix j = toString s.val ++
        Tile.Construction.Frames.Frozen.suffix frame) :
    s' = s ∧ j = frame := by
  revert h
  fin_cases s' <;> fin_cases j <;> fin_cases s <;> fin_cases frame <;> decide

theorem perm_symm_rot (j : Fin 4) (x : Direction 3) :
    (Tile.Construction.Family.FrameAction.dirPerm (rhoPow j.val)).symm
      ((rhoPow j.val).rotateDirection x) = x := by
  change (rhoPow j.val).inverse.rotateDirection _ = _
  rw [QuarterTurn.rotateDirection_inverse]

end Ret

/-! ## 8. Pinning `a.f`: the installed CBP renderer -/

/-! ## 9. Assembly: `GateFibre` from one fact per generated table -/

section Assembly

open Tile.Construction.Return.Generated (Label)

/-- **The generated-table facts `GateFibre` needs**, one field per generated table:
the RET label table `Tile.Construction.Return.RoleData.labelName` (four facts), the RET row table
`Tile.Construction.Return.Generated.tileRows` (one), the four SELECT codebooks
`Tile.Construction.Family.SelectSpelling.{even,odd}{Templates,Private}`, the Q6E codebook
`Tile.Construction.Prefix.EvenLabelData.labelAt`. -/
structure GateTables (kG : Label) : Prop where
  retLabelsSep : RetLabelsSep
  retNoHash : RetStrippedNoHash
  retSideRename : RetSideRename
  retGateIndex : RetGateIndex kG
  retRows : RetRowsNoGateInput kG
  cbpEvenTemplates : CbpEvenTemplates
  cbpOddTemplates : CbpOddTemplates
  cbpEvenPrivate : CbpEvenPrivate
  cbpOddPrivate : CbpOddPrivate
  q6e : Q6ECodebookGate

end Assembly


end Tile.Construction.Family.GateFibre2
