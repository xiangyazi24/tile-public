/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5GateFibre
public import Tile.Section4.U4.R5LabelOwnershipR1Z10B
public import Tile.Section4.U4.Z10BStructuralReaderDrop
public import Tile.Section4.U4.R5LabelOwnershipR1Seed
public import Tile.Section4.U4.R5LabelOwnershipR1DRP
public import Tile.Section4.U4.Q6ESourceLabels
import all Init.Data.Repr

@[expose] public section


/-!
# GateFibre, part 2: the structural families `.f`, `.drp`, `.seed`, `.z10b`; the codebook facts

`R5GateFibre` reduced `GateFibre` to 8 family exclusions (`GateFreeRest`).  This file closes the
structural ones and splits the rest to one hypothesis per generated table.

## Proved free of the gate label (every frame and side)

* `.f` (`f_free`): the five frame-zero components TRV, DELAY, LFT, TDM, TDN and the TDN.12
  runtime image — the census walk of `R5ForeignLabelCensusHard` (§FLCTrv…FLCTdn) ported verbatim
  with the separator `Sep`/`Stem` re-targeted to the gate head `c43-r1-ret[D,gate]#side`
  (prefix-incomparable stems); every literal stem check is re-run against the new target.
* `.z10b` (`z10b_free`): the `Head` machinery of `R5ForeignLabelCensusZ10B`, re-targeted (one
  character, at some position `< 23`, differs from the gate head).
* `.seed` (`seed_free`): `SEED:` bonds, the DRP launch `c43-r1-DRP:…` and the TDN launch
  `c43-r1-north[…`, through the source normalization (new; the census excluded `.seed`).
* `.drp` (`drp_free`): the PROBE spellings relabelled `c43-r1- ↦ c43-r1-DRP:` (`replace_keep`,
  `replace_hit`), the DRP serial route, forks, heads and launches (new; the census excluded
  `.drp`).

## Generated tables (one named hypothesis each; `GateTables`, `gateFibre_of_tables`)

* RET label table `ReturnRoleData.labelName`: `RetLabelsSep`, `RetStrippedNoHash`,
  `RetSideRename`, `RetGateIndex kG`;
* RET row table `PassDriverReturnGenerated.tileRows`: `RetRowsNoGateInput kG`;
* SELECT codebooks `FamilySelectSpelling.evenTemplates`, `oddTemplates`, `evenPrivate`,
  `oddPrivate`: `CbpEvenTemplates`, `CbpOddTemplates`, `CbpEvenPrivate`, `CbpOddPrivate`;
* Q6E codebook `Q6EvenLabelData.labelAt`: `Q6ECodebookGate`.

**Correction to `R5GateFibre.GateFreeRest`.**  Its fields `ret`/`retSide` asked the RET family to
carry the gate label on *no* face.  That is false for the owner's side and frame: DSTOP carries
exactly `c43-r1-ret[D,gate]#side<s>@F<frame>` on its producing face (`RET-BGATE-SEAM.md`: each
tagged gate label has one producer, `RET_DSTOP`).  The fibre only needs the gate's input face;
here the RET exclusion is face-aware (`GateFreeAt`, `ret_freeAt`, `retSide_freeAt`): a tagged
RET label equal to the target forces its side, frame and gate index (`tag_parse`), and then its
source face is `+y`, excluded by the row table.

## LaunchFibre and the pin of `a.f`

`famNS2` (`R5FamNativeSelected2.SelArg2`) leaves `a.f` free; the pin is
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

namespace Tile.Section4.Round3.R5GateFibre2

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.Round3.R5SeedRootedNative (replace_keep replace_hit NoStartIn)
open Tile.Section4.Round3.R5GateFibre (G inputLabel_eq GateFree)

/-! ## 0. Separating stems for the gate target

The census machinery of `R5ForeignLabelCensusHard` (`Sep`, `Stem`, the stem tactics) with the
target namespace `c43-r1-ret[D,gate]#side` in place of `SEED:`/`c43-r1-DRP:`: a stem separates
when it is nonempty and prefix-incomparable with `G`. -/

/-- The target head as a character list. -/
def gStem : List Char := G.toList

/-- A literal stem `p` separates from the gate target. -/
def Sep (p : String) : Prop :=
  p.toList ≠ [] ∧ ¬ p.toList <+: gStem ∧ ¬ gStem <+: p.toList

instance (p : String) : Decidable (Sep p) := by unfold Sep gStem G; infer_instance

/-- A separating stem followed by anything is not the target. -/
theorem ne_of_sep {p rest : String} (hp : Sep p) (s frame : Fin 4) :
    p ++ rest ≠ FrozenBgateSideFrames.inputLabel s frame := by
  obtain ⟨-, hD1, hD2⟩ := hp
  intro hout
  rw [inputLabel_eq] at hout
  have h := congrArg String.toList hout
  rw [String.toList_append, String.toList_append] at h
  have hp1 : p.toList <+: gStem ++ (toString s.val ++ FrozenFrames.suffix frame).toList :=
    ⟨rest.toList, h⟩
  have hp2 : gStem <+: gStem ++ (toString s.val ++ FrozenFrames.suffix frame).toList :=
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
    ℓ ≠ FrozenBgateSideFrames.inputLabel s frame := by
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
open Tile.Section4.U4

/-! ## Tiles and placed lists all of whose labels have a stem -/

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

theorem allStem_nil : AllStem [] := by intro x hx; simp at hx

theorem allStem_append {a b : List (Position 3 × PhysicalTile 3 String)}
    (ha : AllStem a) (hb : AllStem b) : AllStem (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem allStem_cons {x : Position 3 × PhysicalTile 3 String}
    {l : List (Position 3 × PhysicalTile 3 String)}
    (hx : TileStem x.2) (hl : AllStem l) : AllStem (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hl y h

theorem allStem_map {α : Type} (l : List α)
    (f : α → Position 3 × PhysicalTile 3 String)
    (h : ∀ a ∈ l, TileStem (f a).2) : AllStem (l.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem allStem_flatMap {α : Type} (l : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String))
    (h : ∀ a ∈ l, AllStem (f a)) : AllStem (l.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

/-- A stem for `"c43-r1-" ++ family ++ …` from a separating literal
`"c43-r1-" ++ family`. -/
theorem stem_c43 {family : String} (h : Sep ("c43-r1-" ++ family)) (rest : String) :
    Stem ("c43-r1-" ++ family ++ rest) :=
  Stem.append (Stem.lit h) rest

/-! ## TRAVEL label spellings -/

section TRV

open TravelTrvR5Spelling TravelTrvR5Route

/-- Every north17 station port of TRAVEL begins with `c43-r1-north[north17[`. -/
theorem trv_northPort_stem (g : NorthPort) : Stem (northPortSpell g) := by
  cases g <;> (dsimp only [northPortSpell, northBase]; try simp only [← String.append_assoc]) <;> gstem_tac

/-- Every TRAVEL guide port begins with a literal guide/edge head. -/
theorem trv_guidePort_stem (p : Parity) (next : TravelTrvR5Control.State)
    (g : GuidePort) : Stem (guidePortSpell p next g) := by
  cases g <;> (dsimp only [guidePortSpell]; try simp only [← String.append_assoc]) <;> gstem_tac

theorem trv_resetStartSpell_stem (p : Parity) (s : TravelTrvR5Control.State) :
    Stem (resetStartSpell p s) := by
  (dsimp only [resetStartSpell]; try simp only [← String.append_assoc]); gstem_tac

theorem trv_resetStart_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (resetStart p k) := by
  (dsimp only [resetStart]; try simp only [← String.append_assoc]); gstem_tac

/-- A keyed route label stems as soon as its `c43-r1-<family>` head separates. -/
theorem trv_routeLabel_stem (k : TravelTrvR5Key.Key) (family : String)
    (fields : List String) (h : Sep ("c43-r1-" ++ family)) :
    Stem (routeLabel k family fields) := by
  simp only [routeLabel, keyed, ← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem trv_tailEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Nat) :
    Stem (tailEdge p k i) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_tailFork_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (tailFork p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_lowerStart_stem (p : Parity) (k : TravelTrvR5Key.Key) (b : Bool) :
    Stem (lowerStart p k b) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_lowerEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (b : Bool) (i : Nat) :
    Stem (lowerEdge p k b i) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_westIn_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (westIn p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_westEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Nat) :
    Stem (westEdge p k i) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_westArrive_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (westArrive p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_upperStart_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (upperStart p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_headEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Nat) :
    Stem (headEdge p k i) := trv_routeLabel_stem _ _ _ (by decide)

/-- Every receiver launch (TRV, DELAY, TDM, TDN) is a north17 `lo` port. -/
theorem trv_nextLaunch_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (nextLaunch p k) := by
  cases k <;>
    (dsimp only [nextLaunch, trvLaunch, delayLaunch, tdmLaunch, tdnLaunch, northPortSpell, northBase, DelayStructuralNorthSpelling.spell, DelayStructuralNorthSpelling.portSpell, DelayStructuralNorthSpelling.northBase, TdmStructuralNorth.lo, TdmStructuralNorth.localLab, TdmStructuralNorth.baseLab, TdmStructuralNorth.rawLab, TdmStructuralCore.modeSpell]; try simp only [← String.append_assoc]) <;> gstem_tac

end TRV

/-! ## TRAVEL station tiles -/

section TRVStation

open TravelTrvR5Spelling TravelTrvR5Control TravelTrvR5Reader TravelTrvR5Store
  TravelTrvR5Return TravelTrvR5Guide TravelTrvR5Station

theorem trv_tile2_stem (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : Stem g₁) (h₂ : Stem g₂) : TileStem (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_readerTile_stem (p : Parity) (s : State) (b : Bool) (r : Role) :
    TileStem (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact trv_northPort_stem _

theorem trv_rawStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (rawStorePiece p s b) := by
  have hn := trv_northPort_stem
  unfold rawStorePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append (allStem_append
    (allStem_cons ?_ allStem_nil) ?_) (allStem_cons ?_ (allStem_cons ?_ allStem_nil)))
    (allStem_map _ _ ?_)) ?_
  · dsimp only [startTile]; split_ifs <;> exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
    · exact allStem_nil
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · intro i _; exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · simp only [oddTerminal]
      repeat (first | exact allStem_nil |
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ‹_› |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    · simp only [evenTerminal]
      repeat (first | exact allStem_nil |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)

theorem trv_changedStoreTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact ht e l h

theorem trv_nativeStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  dsimp only
  apply allStem_flatMap
  intro x hx
  obtain ⟨q, t⟩ := x
  have ht : TileStem t := trv_rawStorePiece_stem p s b _ hx
  dsimp only
  split_ifs
  · exact allStem_cons (trv_tile2_stem _ _ _ _ (trv_northPort_stem _) (trv_northPort_stem _))
      (allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil)
  · exact allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil

theorem trv_returnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact trv_northPort_stem _

theorem trv_changedReturnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact trv_returnTile_stem p s b i e l h

theorem trv_changedLoTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (cases h; exact trv_guidePort_stem _ _ _)
    | exact ht e l h

theorem trv_nativeReturnPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeReturnPiece p s b) := by
  have hn := trv_northPort_stem
  unfold nativeReturnPiece
  refine allStem_append ?_ ?_
  · unfold nativeReturnPath
    dsimp only
    apply allStem_flatMap
    intro i _
    split_ifs
    · exact allStem_cons (trv_changedReturnTile_stem p s b i)
        (allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil)
    · exact allStem_cons (trv_changedReturnTile_stem p s b i) allStem_nil
  · apply allStem_map
    intro x hx
    obtain ⟨q, t⟩ := x
    apply trv_changedLoTile_stem
    have hl : AllStem (if p = .odd then oddLoTail p s b else evenLoTail p s b) := by
      split_ifs
      · simp only [oddLoTail]
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
      · simp only [evenLoTail]
        repeat (first | exact allStem_nil |
          refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    exact hl _ hx

theorem trv_guideTile_stem (p : Parity) (next : State) (i : Fin 63) :
    TileStem (guideTile p next i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact trv_guidePort_stem _ _ _

theorem trv_forkTile_stem (p : Parity) (s : State) (b : Bool) :
    TileStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact trv_guidePort_stem _ _ _
  · exact trv_northPort_stem _
  · exact trv_resetStartSpell_stem _ _

/-- Every placed tile of a TRAVEL station has only stemmed labels. -/
theorem trv_stationPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (stationPiece p s b) := by
  unfold stationPiece nativeStationPiece
  refine allStem_append (allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_)
    (allStem_cons (trv_forkTile_stem p s b) allStem_nil)
  · unfold readerPiece
    exact allStem_map _ _ (fun r _ => trv_readerTile_stem p s b r)
  · exact trv_nativeStorePiece_stem p s b
  · exact trv_nativeReturnPiece_stem p s b
  · unfold guidePiece
    exact allStem_map _ _ (fun i _ => trv_guideTile_stem p _ i)

end TRVStation

/-! ## TRAVEL keyed return routes -/

section TRVRoute

open TravelTrvR5Spelling TravelTrvR5Route

theorem trv_serialTile_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    TileStem (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  cases finalPort with
  | none =>
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
  | some dg =>
    obtain ⟨d₀, g₀⟩ := dg
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hfin d₀ _ rfl)

theorem trv_serialPiece_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    AllStem (serialPiece xs producer incoming edge finalPort) := by
  unfold serialPiece
  exact allStem_map _ _ (fun i _ =>
    trv_serialTile_stem xs producer incoming edge finalPort i hin hedge hfin)

theorem trv_twoTile_stem (a b : String) (ha : Stem a) (hb : Stem b) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = xm then some b else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_westTile_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Fin 30) :
    TileStem (westTile p k i) := by
  unfold westTile
  apply trv_twoTile_stem
  · split
    · exact trv_westIn_stem _ _
    · exact trv_westEdge_stem _ _ _
  · split
    · exact trv_westEdge_stem _ _ _
    · exact trv_westArrive_stem _ _

theorem trv_threeTile_stem (a b c : String) (ha : Stem a) (hb : Stem b) (hc : Stem c) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = zm then some b
      else if e = zp then some c else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

/-- Every placed tile of a TRAVEL keyed return route has only stemmed labels. -/
theorem trv_routePiece_stem (p : Parity) (k : TravelTrvR5Key.Key) (n0 : Fin 5) :
    AllStem (routePiece p k n0) := by
  unfold routePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_
  · unfold tailPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_resetStart_stem p k)
      (trv_tailEdge_stem p k) (by intro d g h; cases h; exact trv_tailFork_stem p k)
  · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_tailFork_stem p k)
      (trv_lowerStart_stem p k true) (trv_upperStart_stem p k)) allStem_nil
  · apply allStem_flatMap
    intro j _
    unfold segmentPiece
    dsimp only
    refine allStem_append (allStem_append ?_ ?_) ?_
    · unfold lowerPiece
      exact trv_serialPiece_stem _ _ _ _ _ (trv_lowerStart_stem p k _)
        (trv_lowerEdge_stem p k _) (by intro d g h; cases h; exact trv_westIn_stem p k)
    · unfold westPiece
      exact allStem_map _ _ (fun i _ => trv_westTile_stem p k i)
    · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_westArrive_stem p k)
        (trv_lowerStart_stem p k false) (trv_upperStart_stem p k)) allStem_nil
  · unfold headPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_upperStart_stem p k)
      (trv_headEdge_stem p k) (by intro d g h; cases h; exact trv_nextLaunch_stem p k)

end TRVRoute

/-- **TRAVEL face labels are stemmed.**  Every face label generated by the
frame-zero TRAVEL family (stations and the eleven keyed return routes)
begins with a separating literal stem.  Proof: a station or route index
names a placed tile of `stationPiece` / `routePiece`, and every placed tile
of those lists has only stemmed labels (`trv_stationPiece_stem`,
`trv_routePiece_stem`). -/
theorem trv_stem :
    Tile.Section4.U4.TravelTrvR5Family.trvFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  have ht : Tile.Section4.U4.TravelTrvR5Family.trvFamily.gen i ∈
      Tile.Section4.U4.TravelTrvR5Family.trvFamily.stock := Family.mem_stock.mpr ⟨i, rfl⟩
  generalize Tile.Section4.U4.TravelTrvR5Family.trvFamily.gen i = t at ht h
  rcases (TravelTrvR5Family.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨p, u, b, q, hm⟩ := (TravelTrvR5Station.mem_stationFamily_stock_iff t).mp hs
    exact trv_stationPiece_stem p u b (q, t) hm e l h
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hr
    exact trv_routePiece_stem i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt) e l h

/-! ## DELAY labels -/

section DLY

open DelayStructuralCore

/-- Every DELAY label is spelled (after frame tagging) with a separating
literal head: north17 station ports, guide ports, reset starts, west-chain
and route ports, the unused excursion fallback, and the TRV gate base. -/
theorem delay_taggedSpell_stem (a : DelayStructuralCore.Label) :
    Stem (FamilyF0DelayTagged.taggedSpell a).1 := by
  cases a with
  | north μ port =>
    cases port <;>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell, DelayStructuralNorthSpelling.spell, DelayStructuralNorthSpelling.portSpell, DelayStructuralNorthSpelling.northBase]; try simp only [← String.append_assoc]) <;> gstem_tac
  | guide μ p next port =>
    cases port <;>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell, DelayStructuralNorthSpelling.guidePortSpell]; try simp only [← String.append_assoc]) <;> gstem_tac
  | excursion μ p k port =>
    (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell]; try simp only [])
    exact Stem.lit (by decide)
  | resetStart μ p token =>
    (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell, DelayStructuralNorthSpelling.resetStartSpell]; try simp only [← String.append_assoc])
    gstem_tac
  | west g =>
    obtain ⟨μ, p, k, port⟩ := g
    cases port <;>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell, DelayStructuralWestSpelling.spell, DelayStructuralWestSpelling.portSpell]; try simp only [← String.append_assoc]) <;> gstem_tac
  | route μ p k port =>
    cases port <;>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell, DelayStructuralSpelling.routeSpell, DelayStructuralSpelling.routePortSpell]; try simp only [← String.append_assoc]) <;> gstem_tac
  | gate μ p =>
    (dsimp only [FamilyF0DelayTagged.taggedSpell, FamilyF0DelayTagged.gateBase, DelayStructuralWestSpelling.paritySpell]; try simp only [← String.append_assoc])
    gstem_tac

end DLY

/-- **DELAY face labels are stemmed.**  Every face label of the native DELAY
family, spelled through the frame-tagged `taggedSpell`, begins with a
separating literal stem; in fact this holds for every DELAY label
constructor (`delay_taggedSpell_stem`). -/
theorem delay_stem :
    Tile.Section4.U4.DelayStructuralInventory.delayFamily.FaceLabelsIn
      (fun _ a => Stem (Tile.Section4.U4.FamilyF0DelayTagged.taggedSpell a).1) :=
  fun _ _ a _ => delay_taggedSpell_stem a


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
open Tile.Section4.U4
open Tile.Section4.U4.LiftLft1R5Control
open Tile.Section4.U4.LiftLft1R5Spelling
open Tile.Section4.U4.LiftLft1R5Reader
open Tile.Section4.U4.LiftLft1R5Store
open Tile.Section4.U4.LiftLft1R5Return
open Tile.Section4.U4.LiftLft1R5Guide
open Tile.Section4.U4.LiftLft1R5Station
open Tile.Section4.U4.LiftLft1R5Route
open Tile.Section4.U4.LiftLft1R5Shear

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

/-- **Copy spelling keeps the stem.** The two LFT1 renamings cannot touch a
good stem, and the mode suffix only appends. -/
theorem copySpell_stem (j : LiftCopyR5Family.Pass) (mu : LiftCopyR5Family.Mode)
    {ℓ : String} (h : LStem ℓ) : Stem (LiftCopyR5Family.copySpell j mu ℓ) := by
  obtain ⟨p, rest, ⟨hs, h1, h2⟩, rfl⟩ := h
  obtain ⟨t1, ht1⟩ := replace_keep p rest "LFT1.END.LFT1D"
    (LiftCopyR5Family.passName j) (by decide) h1
  obtain ⟨t2, ht2⟩ := replace_keep p t1 "LFT1D" (LiftCopyR5Family.passKey j) (by decide) h2
  refine ⟨p, t2 ++ "~" ++ LiftCopyR5Family.modeName mu, hs, ?_⟩
  simp only [LiftCopyR5Family.copySpell, LiftCopyR5Family.modeSpell,
    LiftCopyR5Family.copyBaseSpell, ht1, ht2, String.append_assoc]

/-! ## LIFT_1 source labels -/

theorem northPort_lstem (g : NorthPort) : LStem (northPortSpell g) := by
  cases g <;>
    (dsimp only [northPortSpell, northBase]; try simp only [← String.append_assoc]) <;>
    glstem_tac

theorem guidePort_lstem (p : Parity) (q : State) (g : GuidePort) :
    LStem (guidePortSpell p q g) := by
  cases g <;> (dsimp only [guidePortSpell]; try simp only []) <;> glstem_tac

theorem resetStartSpell_lstem (p : Parity) (q : State) :
    LStem (resetStartSpell p q) := by
  (dsimp only [resetStartSpell]; try simp only []); glstem_tac

theorem resetStart_lstem (p : Parity) (k : RouteKey) : LStem (resetStart p k) := by
  (dsimp only [resetStart]; try simp only []); glstem_tac

theorem tailEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (tailEdge p k i) := by
  simp only [tailEdge, routeLabel, keyed]; glstem_tac

theorem tailFork_lstem (p : Parity) (k : RouteKey) : LStem (tailFork p k) := by
  simp only [tailFork, routeLabel, keyed]; glstem_tac

theorem lowerStart_lstem (p : Parity) (k : RouteKey) (first : Bool) :
    LStem (lowerStart p k first) := by
  simp only [lowerStart, routeLabel, keyed]; glstem_tac

theorem lowerEdge_lstem (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) :
    LStem (lowerEdge p k first i) := by
  simp only [lowerEdge, routeLabel, keyed]; glstem_tac

theorem westIn_lstem (p : Parity) (k : RouteKey) : LStem (westIn p k) := by
  simp only [westIn, routeLabel, keyed]; glstem_tac

theorem westEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (westEdge p k i) := by
  simp only [westEdge, routeLabel, keyed]; glstem_tac

theorem westArrive_lstem (p : Parity) (k : RouteKey) : LStem (westArrive p k) := by
  simp only [westArrive, routeLabel, keyed]; glstem_tac

theorem upperStart_lstem (p : Parity) (k : RouteKey) : LStem (upperStart p k) := by
  simp only [upperStart, routeLabel, keyed]; glstem_tac

theorem headEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (headEdge p k i) := by
  simp only [headEdge, routeLabel, keyed]; glstem_tac

theorem route_nextLaunch_lstem (p : Parity) (k : RouteKey) :
    LStem (LiftLft1R5Route.nextLaunch p k) := by
  (dsimp only [LiftLft1R5Route.nextLaunch]; try simp only []); glstem_tac

theorem shearLabel_lstem (g : String) (k : Nat) : LStem (shearLabel g k) := by
  (dsimp only [shearLabel]; try simp only []); glstem_tac

/-! ## Face predicates on tiles and placed lists -/

/-- Every present face of `t` carries a label satisfying `P`. -/
def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

/-- Every placed tile of `xs` satisfies `TileIn P`. -/
def AllIn (P : String → Prop) (xs : List Move) : Prop := ∀ x ∈ xs, TileIn P x.2

section Generic
variable {P : String → Prop}

theorem allIn_nil : AllIn P [] := by simp [AllIn]

theorem allIn_cons {x : Move} {xs : List Move} :
    AllIn P (x :: xs) ↔ TileIn P x.2 ∧ AllIn P xs := by simp [AllIn]

theorem allIn_append {xs ys : List Move} :
    AllIn P (xs ++ ys) ↔ AllIn P xs ∧ AllIn P ys := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem allIn_map {α : Type} (f : α → Move) (xs : List α) :
    AllIn P (xs.map f) ↔ ∀ a ∈ xs, TileIn P (f a).2 := by simp [AllIn]

theorem allIn_flatMap {α : Type} (f : α → List Move) (xs : List α) :
    AllIn P (xs.flatMap f) ↔ ∀ a ∈ xs, AllIn P (f a) := by
  simp only [AllIn, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩, fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

theorem tileIn_none : TileIn P (fun _ => none) := by intro e l h; cases h

theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : P g₁) (h₂ : P g₂) : TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tileIn_setFace (t : PhysicalTile 3 String) (d : Direction 3) (g : Option String)
    (ht : TileIn P t) (hg : ∀ l, g = some l → P l) : TileIn P (setFace t d g) := by
  intro e l h
  simp only [setFace] at h
  split_ifs at h
  · exact hg l h
  · exact ht e l h

/-! ### The +7 shear -/

variable (hsh : ∀ g k, P (shearLabel g k))
include hsh

theorem tileIn_bridgeTile (g : String) (up : Bool) (k : Fin 7) :
    TileIn P (bridgeTile g up k) := by
  intro e l h
  simp only [bridgeTile] at h
  split_ifs at h <;> cases h <;> exact hsh _ _

theorem allIn_bridgeMoves (a b : Move) (g : String) (up : Bool) :
    AllIn P (bridgeMoves a b g up) := by
  simp only [bridgeMoves, allIn_map]
  intro k _
  exact tileIn_bridgeTile hsh g up k

theorem tileIn_beforeBridge (a : Move) (g : String) (up : Bool) (ha : TileIn P a.2) :
    TileIn P (beforeBridge a g up).2 :=
  tileIn_setFace _ _ _ ha (by rintro l ⟨⟩; exact hsh _ _)

theorem tileIn_afterBridge (b : Move) (g : String) (up : Bool) (hb : TileIn P b.2) :
    TileIn P (afterBridge b g up).2 :=
  tileIn_setFace _ _ _ (tileIn_setFace _ _ _ hb (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hsh _ _)

theorem allIn_shearGo (oldPrev shiftedPrev : Move) (xs : List Move)
    (hprev : TileIn P shiftedPrev.2) (hxs : AllIn P xs) :
    AllIn P (shearGo oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGo, AllIn] using hprev
  | cons cur rest ih =>
    rw [allIn_cons] at hxs
    have hnext : TileIn P (shifted cur).2 := hxs.1
    simp only [shearGo]
    split
    · rw [allIn_append, allIn_cons]
      exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
        ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
    · split
      · rw [allIn_append, allIn_cons]
        exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
          ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
      · rw [allIn_cons]
        exact ⟨hprev, ih _ _ hnext hxs.2⟩

/-- The source shear adds only its private bridge labels. -/
theorem allIn_shearMoves (xs : List Move) (hxs : AllIn P xs) :
    AllIn P (shearMoves xs) := by
  cases xs with
  | nil => exact allIn_nil
  | cons first rest =>
    rw [allIn_cons] at hxs
    exact allIn_shearGo hsh _ _ _ hxs.1 hxs.2

end Generic

/-! ## LIFT_1 stations -/

/-- Close a `TileIn LStem` goal for a two-face tile of north17 ports. -/
macro "gnorth2_tac" : tactic =>
  `(tactic| exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))

theorem tileIn_readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    TileIn LStem (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_lstem _

theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | gnorth2_tac
      | (intro i _; gnorth2_tac)

theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact ht e l h

theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn LStem t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; gnorth2_tac,
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_lstem _

theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact tileIn_returnTile p s b i e l h

theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_lstem _ _ _) | exact ht e l h

theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; gnorth2_tac, allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by gnorth2_tac)

theorem tileIn_guideTile (p : Parity) (q : State) (i : Fin 63) :
    TileIn LStem (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_lstem _ _ _

theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn LStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_lstem _ _ _
  · cases h; exact northPort_lstem _
  · cases h; exact resetStartSpell_lstem _ _

/-- Every face of a LIFT_1 source station carries a rename-stable stem. -/
theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (stationPiece p s b) := by
  simp only [stationPiece, nativeStationPiece, allIn_append, allIn_cons, allIn_nil,
    and_true]
  refine ⟨⟨⟨⟨allIn_readerPiece p s b, allIn_nativeStorePiece p s b⟩,
    allIn_nativeReturnPiece p s b⟩, ?_⟩, tileIn_forkTile p s b⟩
  simp only [guidePiece, allIn_map]
  intro i _
  exact tileIn_guideTile p _ i

/-! ## LIFT_1 keyed routes -/

/-- A serial route tile carries only its incoming label, an edge label, or
its final port label. -/
theorem tileIn_serialTile {P : String → Prop} (xs : List FanStructuralGuide.Pt) (producer : FanStructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    TileIn P (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hof
      split at h
      · cases h
        split at hof
        · cases hof; exact hedge _
        · exact hfinal _ _ hof
      · cases h
    · cases h

theorem allIn_serialPiece {P : String → Prop} (xs : List FanStructuralGuide.Pt) (producer : FanStructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    AllIn P (serialPiece xs producer incoming edge finalPort) := by
  simp only [serialPiece, allIn_map]
  intro i _
  exact tileIn_serialTile xs producer incoming edge finalPort i hin hedge hfinal

/-- Every face of a LIFT_1 keyed route of any length carries a rename-stable
stem. -/
theorem allIn_routePieceN (p : Parity) (k : RouteKey) (n : Nat) :
    AllIn LStem (routePieceN p k n) := by
  simp only [routePieceN, allIn_append, allIn_cons, allIn_nil, and_true, allIn_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply allIn_serialPiece
    · exact resetStart_lstem p k
    · exact tailEdge_lstem p k
    · intro d g hdg; cases hdg; exact tailFork_lstem p k
  · intro e l h
    simp only [tailForkTile] at h
    split_ifs at h <;> cases h
    · exact tailFork_lstem p k
    · exact lowerStart_lstem p k true
    · exact upperStart_lstem p k
  · intro i _
    simp only [segmentPiece, allIn_append, allIn_cons, allIn_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply allIn_serialPiece
      · exact lowerStart_lstem p k _
      · exact lowerEdge_lstem p k _
      · intro d g hdg; cases hdg; exact westIn_lstem p k
    · simp only [westPiece, allIn_map]
      intro w _ e l h
      have hin : LStem (if w.val = 0 then westIn p k else westEdge p k (w.val - 1)) := by
        split
        · exact westIn_lstem p k
        · exact westEdge_lstem p k _
      have hout : LStem (if _h : w.val + 1 < 30 then westEdge p k w.val
          else westArrive p k) := by
        split
        · exact westEdge_lstem p k _
        · exact westArrive_lstem p k
      unfold westTile at h
      dsimp only at h
      split at h
      · cases h; exact hin
      · split at h
        · cases h; exact hout
        · cases h
    · intro e l h
      simp only [middleForkTile] at h
      split_ifs at h <;> cases h
      · exact westArrive_lstem p k
      · exact lowerStart_lstem p k false
      · exact upperStart_lstem p k
  · apply allIn_serialPiece
    · exact upperStart_lstem p k
    · exact headEdge_lstem p k
    · intro d g hdg; cases hdg; exact route_nextLaunch_lstem p k

/-! ## LFT.2/3 copy passes -/

theorem tileIn_copyTile (j : LiftCopyR5Family.Pass) (mu : LiftCopyR5Family.Mode)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn Stem (LiftCopyR5Family.copyTile j mu t) := by
  intro e l h
  simp only [LiftCopyR5Family.copyTile, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact copySpell_stem j mu (ht e a ha)

theorem allIn_copyMap (j : LiftCopyR5Family.Pass) (mu : LiftCopyR5Family.Mode)
    (xs : List Move) (hxs : AllIn LStem xs) :
    AllIn Stem (xs.map fun (q, t) => (q, LiftCopyR5Family.copyTile j mu t)) := by
  rw [allIn_map]
  rintro ⟨q, t⟩ hmem
  exact tileIn_copyTile j mu t (hxs _ hmem)

theorem allIn_setLastLaunch {P : String → Prop} (xs : List Move) (launch : String)
    (hxs : AllIn P xs) (hl : P launch) :
    AllIn P (LiftCopyR5Family.setLastLaunch xs launch) := by
  induction xs with
  | nil => exact allIn_nil
  | cons a rest ih =>
    rw [allIn_cons] at hxs
    cases rest with
    | nil =>
      simp only [LiftCopyR5Family.setLastLaunch]
      exact allIn_cons.mpr ⟨tileIn_setFace _ _ _ hxs.1 (by rintro l ⟨⟩; exact hl), allIn_nil⟩
    | cons b tail =>
      simp only [LiftCopyR5Family.setLastLaunch]
      exact allIn_cons.mpr ⟨hxs.1, ih hxs.2⟩

theorem copy_nextLaunch_stem (p : Parity) (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) : Stem (LiftCopyR5Family.nextLaunch p j mu) := by
  unfold LiftCopyR5Family.nextLaunch
  split
  · (dsimp only [LiftCopyR5Family.modeSpell]; try simp only []); gstem_tac
  · (dsimp only [TravelTrvR5Route.trvLaunch, TravelTrvR5Spelling.northPortSpell, TravelTrvR5Spelling.northBase]; try simp only [← String.append_assoc])
    gstem_tac

theorem allIn_copyOrderedPass (p : Parity) (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) (bits : List Bool) :
    AllIn Stem (LiftCopyR5Family.orderedPass p j mu bits) := by
  simp only [LiftCopyR5Family.orderedPass, allIn_append, allIn_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, i⟩ _
    have hc : AllIn Stem (LiftCopyR5Family.copyStationPiece p j mu b) :=
      allIn_copyMap j mu _ (allIn_stationPiece p _ b)
    rw [allIn_map]
    rintro ⟨q, t⟩ hmem
    exact hc (q, t) hmem
  · exact allIn_setLastLaunch _ _ (allIn_copyMap j mu _ (allIn_routePieceN p .D _))
      (copy_nextLaunch_stem p j mu)

/-! ## The headline -/

/-- **LFT stems.** Every present face of every generator tile of the R5 LFT
String family — the sheared LIFT_1 stations and keyed routes, and the
sheared LFT.2/3 copy passes — carries a label that begins with a separating
literal stem.  LIFT_1 labels have rename-stable literal heads
(`c43-r1-north[`, `c43-r1-guide…`, `c43-r1-edge[`, `c43-r1-reset-…`,
`c43-r1-shear[`); the copy renaming keeps those heads (`replace_keep`), the
mode suffix only appends, the receiver launch is a north17 port, and the
shear adds only `c43-r1-shear[` bridge labels. -/
theorem lft_stem :
    Tile.Section4.U4.LiftCopyR5Family.lftFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) := by
  rintro ((⟨⟨p, s, b⟩, i⟩ | ⟨⟨p, k, n0⟩, i⟩) | ⟨⟨p, j, mu, n0, u, v⟩, i⟩) e l h
  · simp only [LiftCopyR5Family.lftFamily, lift1Family, Family.union, Sum.elim_inl,
      shearedStationFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_stationPiece p s b) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [LiftCopyR5Family.lftFamily, lift1Family, Family.union, Sum.elim_inl,
      Sum.elim_inr, shearedRouteFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_routePieceN p k _) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [LiftCopyR5Family.lftFamily, Family.union, Sum.elim_inr,
      LiftCopyR5Family.copyFamily] at h
    rw [List.getD_eq_getElem _ _ i.isLt] at h
    exact allIn_shearMoves (fun g k => (shearLabel_lstem g k).stem) _
      (allIn_copyOrderedPass p j mu _) _ (List.getElem_mem i.isLt) e l h


end FLCLft


/-! ### Component `TDM` (separating stems on every face) -/
/-!
# Separating stems on every face of the TDM component

Every nonblank face label of every physical tile of
`TdmStructuralPassFamily.componentFamily` (stations with their north17 and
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
open Tile.Section4.U4
open Tile.Section4.U4.TdmStructuralCore

namespace TdmHard

/-! ## Label constructors -/

theorem modeSpell_stem {a : String} (h : Stem a) (μ : Mode) : Stem (modeSpell μ a) :=
  h.append _

theorem baseLab_stem (μ : Mode) (family : String) (fields : List String) :
    Stem (TdmStructuralNorth.baseLab μ family fields) := by
  unfold TdmStructuralNorth.baseLab
  apply modeSpell_stem
  gstem_tac

theorem localLab_stem (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String) : Stem (TdmStructuralNorth.localLab j μ p family fields) :=
  baseLab_stem _ _ _

theorem transitionLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String) :
    Stem (TdmStructuralNorth.transitionLab j μ p b family fields) :=
  baseLab_stem _ _ _

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    Stem (TdmStructuralNorth.lo j μ p k) := localLab_stem _ _ _ _ _

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    Stem (TdmStructuralNorth.sa j μ p b) := localLab_stem _ _ _ _ _

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : Stem (TdmStructuralNorth.bridgeLab j μ p b n o) := by
  unfold TdmStructuralNorth.bridgeLab
  apply modeSpell_stem
  gstem_tac

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    Stem (guidePortSpell j p g) := by
  cases g <;> (dsimp only [guidePortSpell]; try simp only []) <;> gstem_tac

theorem shearSpelling_stem (c : String) (k : Nat) :
    Stem (FamilyF0TdmStructural.shearSpelling c k) := by
  unfold FamilyF0TdmStructural.shearSpelling
  gstem_tac

/-- A keyed route label `c43-r1-<family>[…]#TDMj~μ` has a separating stem as
soon as `c43-r1-<family>` does. -/
theorem routeLabel_stem (j : Pass) (μ : Mode) (family : String)
    (fields : List String) (hf : Sep ("c43-r1-" ++ family)) :
    Stem (TdmStructuralRouteFamily.routeLabel j μ family fields) := by
  unfold TdmStructuralRouteFamily.routeLabel TdmStructuralRouteFamily.keyed
  apply modeSpell_stem
  exact ((((Stem.lit hf).append _).append _).append _).append _ |>.append _

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (TdmStructuralRouteFamily.resetStart j μ p) := by
  unfold TdmStructuralRouteFamily.resetStart
  apply modeSpell_stem
  gstem_tac

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (TdmStructuralRouteFamily.nextLaunch j μ p) := by
  unfold TdmStructuralRouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · (dsimp only [DelayStructuralNorthSpelling.spell, DelayStructuralNorthSpelling.portSpell, DelayStructuralNorthSpelling.northBase]; try simp only [])
    gstem_tac

/-! ## Tiles whose every face carries a stem -/

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TileStem (TdmStructuralNorth.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [TdmStructuralNorth.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TileStem (TdmStructuralNorth.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [TdmStructuralNorth.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : Stem g) :
    TileStem (FamilyF0TdmStructural.withFace t f (some g)) := by
  intro e l h
  simp only [FamilyF0TdmStructural.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (FamilyF0TdmStructural.withFace t f none) := by
  intro e l h
  simp only [FamilyF0TdmStructural.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (FamilyF0TdmStructural.shearBridgeTile c k i o) := by
  intro e l h
  simp only [FamilyF0TdmStructural.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_stem _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, Stem (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

theorem serialTile_stem (xs : List TdmStructuralRouteFamily.Pt)
    (producer : TdmStructuralRouteFamily.Pt) (incoming : String) (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n)) (hg : Stem g) :
    TileStem (TdmStructuralRouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [TdmStructuralRouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

/-! ## Lists of placed tiles -/

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List TdmStructuralNorth.Move) : Prop := ∀ m ∈ L, TileStem m.2

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : TdmStructuralNorth.Move} {L : List TdmStructuralNorth.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List TdmStructuralNorth.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α) (f : α → TdmStructuralNorth.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α) (f : α → List TdmStructuralNorth.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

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

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.reader j μ p b) := by
  unfold TdmStructuralNorth.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> gmoves_tac

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.store j μ p b) := by
  unfold TdmStructuralNorth.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> gmoves_tac
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · gmoves_tac
    · dsimp only; gtile_tac
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> gmoves_tac

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.returning j μ p b) := by
  unfold TdmStructuralNorth.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold TdmStructuralNorth.returnTile
  dsimp only
  apply tile2_stem
  · glab_tac
  · split <;> glab_tac

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (TdmStructuralNorth.loTail j μ p) := by
  unfold TdmStructuralNorth.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> gmoves_tac

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.rawNative j μ p b) := by
  unfold TdmStructuralNorth.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (TdmStructuralNorth.patchLo3 j μ p q t) := by
  unfold TdmStructuralNorth.patchLo3
  gtile_tac

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.nativeStation j μ p b) := by
  unfold TdmStructuralNorth.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (TdmStructuralNorth.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (TdmStructuralNorth.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  have hb1 : TileStem (TdmStructuralNorth.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; gtile_tac))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralStationShear.outerBaseMoves j μ p b) := by
  unfold TdmStructuralStationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [TdmStructuralStationShear.outerBaseMove]
  gtile_tac

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralStationShear.shearedStationFamily.stock) : TileStem t := by
  rw [TdmStructuralStationShear.shearedStationFamily, Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hb
    change TileStem ((TdmStructuralStationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hb
    change TileStem (TdmStructuralStationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold TdmStructuralStationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

/-! ## Guide and fork -/

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (TdmStructuralPassFamily.Guide.relabel q)
    (TdmStructuralGuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  change TileStem (TdmStructuralForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold TdmStructuralForkFamily.forkTile
  apply tile3_stem
  · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
  · exact lo_stem _ _ _ _
  · unfold TdmStructuralForkFamily.resetStartForkSpelling
    apply modeSpell_stem
    gstem_tac

/-! ## Sheared keyed return route -/

/-- Discharge a keyed route label of a literal family. -/
macro "groute_lab" : tactic =>
  `(tactic| first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [TdmStructuralRouteFamily.tailEdge, TdmStructuralRouteFamily.tailFork,
        TdmStructuralRouteFamily.lowerStart, TdmStructuralRouteFamily.lowerEdge,
        TdmStructuralRouteFamily.westIn, TdmStructuralRouteFamily.westEdge,
        TdmStructuralRouteFamily.westArrive, TdmStructuralRouteFamily.upperStart,
        TdmStructuralRouteFamily.headEdge, TdmStructuralRouteFamily.routeLabel,
        TdmStructuralRouteFamily.keyed, String.reduceAppend]
       apply modeSpell_stem
       gstem_tac))

theorem role_stem (j : Pass) (μ : Mode) (p : Parity) (r : TdmStructuralRouteFamily.Role) :
    TileStem (TdmStructuralRouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; groute_lab | groute_lab
  | tailFork =>
      intro e l h
      simp only [TdmStructuralRouteFamily.roleTile,
        TdmStructuralRouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> groute_lab
  | lowerFirst i =>
      simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; groute_lab | groute_lab
  | lowerMiddle i =>
      simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; groute_lab | groute_lab
  | west i =>
      intro e l h
      simp only [TdmStructuralRouteFamily.roleTile,
        TdmStructuralRouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> groute_lab
  | middleFork =>
      intro e l h
      simp only [TdmStructuralRouteFamily.roleTile,
        TdmStructuralRouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> groute_lab
  | head i =>
      simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; groute_lab | groute_lab

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : TdmStructuralRouteFamily.Role) :
    TileStem (TdmStructuralRouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (TdmStructuralRouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (TdmStructuralRouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (TdmStructuralRouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [TdmStructuralRouteShear.baseTile,
    TdmStructuralRouteShear.clearAndSet, TdmStructuralRouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _
      | exact hLM _
      | exact hH _
      | exact hr _
      | exact shearSpelling_stem _ _
      | apply ite_stem
      | apply withFace_none_stem
      | apply withFace_some_stem)

theorem route_stem (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralRouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  change TileStem (TdmStructuralRouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2 i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [TdmStructuralRouteShear.shearedRoleTile]
      unfold TdmStructuralRouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

end TdmHard

open TdmHard in
/-- **TDM component stems.** Every nonblank face label of every generator of
the TDM component family (sheared stations and their bridges, guide, fork,
sheared keyed return route) begins with a separating literal stem.  Proof:
case on the four subfamilies of `component_stock` and on each tile
constructor; every label constructor begins with a `c43-r1-north[…`,
`c43-r1-guide-…`, `c43-r1-edge[…`, `c43-r1-shear[…` or `c43-r1-reset-…`
literal. -/
theorem tdm_stem :
    Tile.Section4.U4.TdmStructuralPassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  have hs : TdmStructuralPassFamily.componentFamily.gen i ∈
      TdmStructuralPassFamily.componentFamily.stock := Family.mem_stock.mpr ⟨i, rfl⟩
  rw [TdmStructuralPassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h


end FLCTdm


/-! ### Component `TDN` (separating stems on every face) -/
/-! # Separating stems for the R5 F0 TDN component

Every face label of every tile of the F0 TDN component
(`FamilyF0TdnStructural.componentFamily`: the sheared copy stations, the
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
open Tile.Section4.U4
open Tile.Section4.U4.TdnStructuralCore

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
    TS (TdmStructuralNorth.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [TdmStructuralNorth.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TS (TdmStructuralNorth.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [TdmStructuralNorth.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (FamilyF0TdmStructural.withFace t f v) := by
  intro e l h
  simp only [FamilyF0TdmStructural.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List TdmStructuralRouteFamily.Pt) (producer : TdmStructuralRouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    TS (TdmStructuralRouteFamily.serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [TdmStructuralRouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

/-! ## Label stems -/

theorem northBase_stem (raw : String) : Stem (northBase raw) := by
  unfold northBase; gstem_tac

theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : Stem (lo j p k) := by
  unfold TdnStructuralCore.lo; exact northBase_stem _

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
    Stem (TdnStructuralStation.baseLab family fields) := by
  unfold TdnStructuralStation.baseLab; exact northBase_stem _

theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String) :
    Stem (TdnStructuralStation.localLab j p family fields) := by
  unfold TdnStructuralStation.localLab; exact baseLab_stem _ _

theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String) :
    Stem (TdnStructuralStation.transitionLab j p b family fields) := by
  unfold TdnStructuralStation.transitionLab; exact baseLab_stem _ _

theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    Stem (TdnStructuralStation.sa j p b) := by
  unfold TdnStructuralStation.sa; exact localLab_stem _ _ _ _

theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    Stem (TdnStructuralStation.bridgeLab j p b n o) := by
  unfold TdnStructuralStation.bridgeLab; gstem_tac

/-- A keyed route label stems as soon as `c43-r1-` followed by its family
separates. -/
theorem routeLabel_stem (j : Pass) (family : String) (fields : List String)
    (h : Sep ("c43-r1-" ++ family)) :
    Stem (TdnStructuralRoute.routeLabel j family fields) := by
  unfold TdnStructuralRoute.routeLabel TdnStructuralRoute.keyed
  exact (((((Stem.lit h).append _).append _).append _).append _).append _

theorem tailEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (TdnStructuralRoute.tailEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

theorem tailFork_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.tailFork j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerStart_stem (j : Pass) (p : Parity) (f : Bool) :
    Stem (TdnStructuralRoute.lowerStart j p f) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerEdge_stem (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    Stem (TdnStructuralRoute.lowerEdge j p f i) :=
  routeLabel_stem _ _ _ (by decide)

theorem westIn_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.westIn j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem westEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (TdnStructuralRoute.westEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

theorem westArrive_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.westArrive j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem upperStart_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.upperStart j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem headEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (TdnStructuralRoute.headEdge j p i) :=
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

open TdnStructuralStation in
theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> gts_tac

open TdnStructuralStation in
theorem store_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> gts_tac
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> gts_tac
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    gts_tac
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> gts_tac
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> gts_tac

open TdnStructuralStation in
theorem returning_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · exact transitionLab_stem _ _ _ _ _
  · split
    · exact transitionLab_stem _ _ _ _ _
    · exact lo_stem _ _ _

open TdnStructuralStation in
theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> gts_tac
  · subst hm; (try dsimp only); gts_tac

open TdnStructuralStation in
theorem rawNative_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open TdnStructuralStation in
theorem patchLo3_TS (j : Pass) (p : Parity) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  gts_tac

open TdnStructuralStation in
theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; gts_tac

open TdnStructuralStation in
theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; gts_tac

open TdnStructuralStation in
theorem nativeStation_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; gts_tac)

open TdnStructuralStation in
theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool) (m : TdmStructuralNorth.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  gts_tac

theorem stationBase_TS (i : TdnStructuralStation.stationBaseFamily.Index) :
    TS (TdnStructuralStation.stationBaseFamily.gen i) := by
  change TS ((TdnStructuralStation.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := TdnStructuralStation.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold TdnStructuralStation.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS (i : TdnStructuralStation.stationBridgeFamily.Index) :
    TS (TdnStructuralStation.stationBridgeFamily.gen i) := by
  change TS (TdnStructuralStation.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold TdnStructuralStation.bridgeTile
  split <;> split <;> simp only [TdnStructuralStation.shearBridgeTile] <;> gts_tac

/-! ## Guide and fork -/

theorem guide_TS (i : TdnStructuralGuideFork.guideFamily.Index) :
    TS (TdnStructuralGuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (TdnStructuralGuideFork.guideRelabel q)
      (TdmStructuralGuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : TdmStructuralGuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> simp only [TdnStructuralGuideFork.guideRelabel] <;> gts_tac

theorem fork_TS (i : TdnStructuralGuideFork.forkFamily.Index) :
    TS (TdnStructuralGuideFork.forkFamily.gen i) := by
  change TS (TdnStructuralGuideFork.forkTile i.1 i.2)
  unfold TdnStructuralGuideFork.forkTile
  gts_tac

/-! ## Keyed return route -/

open TdnStructuralRoute in
theorem roleTile_TS (j : Pass) (p : Parity) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (resetStart_stem _ _) (tailEdge_stem _ _)
        (fun d g h => by cases h; exact tailFork_stem _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> gts_tac
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> gts_tac
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> gts_tac
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_stem _ _) (headEdge_stem _ _)
        (fun d g h => by cases h; exact nextLaunch_stem _ _)

open TdnStructuralRoute in
theorem routeBase_TS (j : Pass) (p : Parity) (r : Role) : TS (baseTile j p r) := by
  have hl : ∀ f i, TS (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TS j p (.lowerMiddle i)
    · exact roleTile_TS j p (.lowerFirst i)
  have hh : ∀ i, TS (headTile j p i) := fun i => roleTile_TS j p (.head i)
  cases r <;> simp only [baseTile, clearAndSet, shearLabel] <;>
    first
      | exact roleTile_TS j p _
      | (repeat (with_reducible first
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact shear_stem _ _
          | exact hl _ _
          | exact hh _))

open TdnStructuralRoute in
theorem route_TS (i : shearedRouteFamily.Index) : TS (shearedRouteFamily.gen i) := by
  change TS (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TS _ _ r
  | bridge c k =>
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [TdnStructuralStation.shearBridgeTile] <;> gts_tac

/-! ## Assembly -/

theorem stock_TS_of_gen {F : Family String} (h : ∀ i, TS (F.gen i)) :
    ∀ t ∈ F.stock, TS t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  exact h i

theorem component_stock_TS :
    ∀ t ∈ FamilyF0TdnStructural.componentFamily.stock, TS t := by
  intro t ht
  rw [FamilyF0TdnStructural.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [TdnStructuralStation.shearedStationFamily, Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TS_of_gen stationBase_TS t hb
    · exact stock_TS_of_gen stationBridge_TS t hb
  · exact stock_TS_of_gen guide_TS t hg
  · exact stock_TS_of_gen fork_TS t hf
  · exact stock_TS_of_gen route_TS t hr

end TdnStem

/-- **TDN stems.** Every face label of every tile of the R5 F0 TDN component
(stations with their bridges and outer shear, guide, fork, keyed return route)
begins with a separating literal stem.  Proof: each generator index produces a
stock tile, and every stock tile satisfies `TdnStem.TS` by the structural walk
above. -/
theorem tdn_stem :
    Tile.Section4.U4.FamilyF0TdnStructural.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  exact TdnStem.component_stock_TS _ (Family.gen_mem_stock _ i) e l h


end FLCTdn

/-! ## 1. `.f`: the five structural components and the TDN.12 runtime image -/

section F

open Tile.Section4.U4.FamilyF0TaggedCore

/-- Rendering a frame-tagged label only appends to its String part. -/
theorem render_stem {g : FGlue} (h : Stem g.1) : Stem (render g) := by
  unfold render
  split_ifs
  · exact h
  · exact (h.append _).append _

theorem stem_of_stock {F : Family String} (hF : F.FaceLabelsIn (fun _ ℓ => Stem ℓ))
    {t : PhysicalTile 3 String} (ht : t ∈ F.stock) {e : Direction 3} {l : String}
    (h : t e = some l) : Stem l := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  exact hF i e l h

/-- **`.f` is free of the gate label**, every frame. -/
theorem f_free (s frame j : Fin 4) : GateFree s frame (.f j) := by
  intro i e l hl
  apply Stem.ne _ s frame
  rcases R5LabelOwnershipR1F.installed_sound j i e l hl with ⟨g, hsrc, rfl⟩ | ⟨_, r, hr⟩
  · apply render_stem
    change Stem g.1
    rcases hsrc with ((((⟨k, x, hx, rfl⟩ | ⟨k, a, ha, rfl⟩) | ⟨k, x, hx, rfl⟩) |
        ⟨k, x, hx, rfl⟩) | ⟨k, x, hx, rfl⟩)
    · exact FLCTrv.trv_stem k _ x hx
    · exact FLCTrv.delay_stem k _ a ha
    · exact FLCLft.lft_stem k _ x hx
    · exact FLCTdm.tdm_stem k _ x hx
    · exact FLCTdn.tdn_stem k _ x hx
  · simp only [FamilyF0Structural.seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply,
      Tile.ATAM.rotateTile] at hr
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact render_stem (g := (a, j))
      (stem_of_stock FLCTdn.tdn_stem (FamilySeedTdn12Runtime.sourceTile_mem_component r) ha)

end F

#print axioms f_free

/-! ## 2. `.z10b`: one separating character

The `Head` machinery of `R5ForeignLabelCensusZ10B` with the gate target: a label has a
character, at some position `k < 23`, different from `c43-r1-ret[D,gate]#side`'s. -/

namespace FLCZ10B

open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.Round3

/-- The target head, spelled out. -/
abbrev gList : List Char :=
  ['c','4','3','-','r','1','-','r','e','t','[','D',',','g','a','t','e',']','#','s','i','d','e']

theorem gList_eq : G.toList = gList := by decide

/-- One separating character from the gate target. -/
def Head (ℓ : String) : Prop :=
  ∃ k, k < 23 ∧ ∃ c, ℓ.toList[k]? = some c ∧ some c ≠ gList[k]?

theorem Head.ne {ℓ : String} (h : Head ℓ) (s frame : Fin 4) :
    ℓ ≠ FrozenBgateSideFrames.inputLabel s frame := by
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

abbrev FaceHead (F : Family String) : Prop := F.FaceLabelsIn (fun _ ℓ => Head ℓ)

theorem faceHead_union {F G : Family String} (hF : FaceHead F) (hG : FaceHead G) :
    FaceHead (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceHead_of_stock {F : Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → Head l) :
    FaceHead F := by
  intro i e l hl
  exact h _ (Family.gen_mem_stock F i) e l hl

/-! ## Seed block: LEG support/controller roles, the gate predecessor, the
private DROP7 root -/

/-- Every LEG source port spells in `c43-word-`. -/
theorem leg_head (l : LegStructuralSource.Label) : Head (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> simp only [LegStructuralSource.spell] <;> ghead_tac

/-- The private root glue begins `DRP7_Q6SER_PRIVATE:`. -/
theorem root_head : Head Z10BStructuralSeed.privateRootGlue := by
  (dsimp only [Z10BStructuralSeed.privateRootGlue]; try simp only [])
  ghead_tac

/-- **Seed block.** Every face of the Z10B seed block has a separating head. -/
theorem seed_head : FaceHead Z10BStructuralSeed.family := by
  apply faceHead_of_stock
  intro τ ht e l hl
  have hleg (r : LegStructuralSource.Role) (h : LegStructuralSource.tile r e = some l) :
      Head l := by
    obtain ⟨m, rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg_head m
  rw [Z10BStructuralSeed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Z10BStructuralSeed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Z10BStructuralSeed.controllerFamily, Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Z10BStructuralSeed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.predecessorTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_head .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_head)

/-! ## DROP block: the old (B0) and private (Q6SER) DROP7 writers -/

section Drop

open Q6StructuralDropSource

/-- The DROP7 relabel: `c43-r1-DRP7:…` (separated at position 10) or
`DRP7:…` (separated at position 0). -/
theorem prefix_head (g : String) : Head (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ghead_tac
  · ghead_tac

theorem bridge_head (g : String) (k : Nat) : Head (bridgeLabel g k) := by
  simp only [bridgeLabel]
  ghead_tac

theorem oldLaunch_head : Head (DRPString.oldLaunch false) := by
  simp only [DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  ghead_tac

theorem portLabel_head : Head DRPString.portLabel := by
  simp only [DRPString.portLabel]
  ghead_tac

theorem private_prefix_head (g : String) : Head ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  ghead_tac

/-- **Old DROP7 writer.** Read off the source fibre lemma: a face label
without a separating head would avoid every writer spelling, so its fibre
would be empty. -/
theorem old_head : FaceHead Z10BStructuralDrop.oldFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.oldFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_head g))
    (fun g k hg => hn (hg ▸ bridge_head g k))
    (fun hg => hn (hg ▸ oldLaunch_head))] at hm
  exact Finset.notMem_empty _ hm

/-- **Private DROP7 writer**, by the same fibre argument. -/
theorem private_head : FaceHead Z10BStructuralDrop.privateFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.privateFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_head))
    (fun g hg => hn (hg ▸ private_prefix_head g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block.** -/
theorem drop_head : FaceHead Z10BStructuralDrop.family :=
  faceHead_union old_head private_head

end Drop

/-! ## Core: odd stations, working reset, return, seal, repaired PROBE -/

/-- Every Q6 station spelling has a separating head. -/
theorem q6_label_head (l : Q6StructuralReader.Label) :
    Head (Q6StructuralSpelling.labelSpell l) := by
  cases l with
  | north port =>
    cases port <;> (dsimp only [Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase]; try simp only []) <;> ghead_tac
  | downDown l =>
    (dsimp only [Q6StructuralSpelling.labelSpell]; try simp only [])
    ghead_tac
  | guide a b port =>
    cases port <;> (dsimp only [Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.guidePortSpell]; try simp only []) <;> ghead_tac
  | _ =>
    (dsimp only [Q6StructuralSpelling.labelSpell]; try simp only [])
    ghead_tac

/-- Every PROBE station spelling has a separating head. -/
theorem probe_label_head (l : Q6StructuralProbeReader.Label) :
    Head (Q6StructuralProbeReader.labelSpell l) := by
  cases l with
  | north port =>
    cases port <;> (dsimp only [Q6StructuralProbeReader.labelSpell, Q6StructuralProbeReader.northPortSpell, Q6StructuralProbeReader.northBase]; try simp only []) <;> ghead_tac
  | guide a b port =>
    cases port <;> (dsimp only [Q6StructuralProbeReader.labelSpell, Q6StructuralProbeReader.guidePortSpell]; try simp only []) <;> ghead_tac
  | _ =>
    (dsimp only [Q6StructuralProbeReader.labelSpell]; try simp only [])
    ghead_tac

theorem reset_namespace_head (l : String) :
    Head (Q6StructuralWorkingReset.namespaceReset l) := by
  (dsimp only [Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  ghead_tac

theorem reset_first_head (a : Q6StructuralStitch.ResetPhase) :
    Head (Q6StructuralWorkingReset.firstLabel a) := by
  cases a <;> (dsimp only [Q6StructuralWorkingReset.firstLabel, Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> ghead_tac

theorem reset_final_head (a : Q6StructuralStitch.ResetPhase) :
    Head (Q6StructuralWorkingReset.finalLabel a) := by
  cases a <;> (dsimp only [Q6StructuralWorkingReset.finalLabel, Q6StructuralWorkingReset.returnEntry, Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> ghead_tac

theorem reset_edge_head (a : Q6StructuralStitch.ResetPhase) (k : Nat) :
    Head (Q6StructuralWorkingReset.edge a k) := by
  (dsimp only [Q6StructuralWorkingReset.edge, Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  ghead_tac

/-- Every working-reset role face has a separating head. -/
theorem reset_role_head (r : Q6StructuralWorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Q6StructuralWorkingReset.faces r e = some l) : Head l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_final_head _
      | with_reducible exact reset_edge_head _ _
  | inr b =>
    cases b <;>
      simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_namespace_head _

theorem return_port_head (a : Q6StructuralReturn.Port) :
    Head (Q6StructuralReturn.spell a) := by
  cases a <;> (dsimp only [Q6StructuralReturn.spell, Q6StructuralReturn.lab]; try simp only []) <;> ghead_tac

theorem probe_reset_port_head (a : Q6StructuralProbeResetLN.Port) :
    Head (Q6StructuralProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_head (.north (.lo (!b) .head 3))
  | _ => (dsimp only [Q6StructuralProbeResetLN.spell]; try simp only []); ghead_tac

theorem seal_port_head (a : Q6StructuralSealLN.Port) :
    Head (Q6StructuralSealLN.spell a) := by
  cases a with
  | launch => exact probe_label_head (.north (.lo false .head 3))
  | _ => (dsimp only [Q6StructuralSealLN.spell, Q6StructuralSealLN.oddNamespace, Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.returnExit]; try simp only []); ghead_tac

/-- **Core.** Every face of each of the six core components has a separating
head; the PROBE repair only appends `#side0` on `yp`. -/
theorem core_head : FaceHead Z10BStructuralCore.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Q6StructuralOddFamily.stationTile i e).map
      Q6StructuralSpelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_head m
  · obtain ⟨r, hr⟩ := Q6StructuralWorkingReset.recipe.gen_surjective i
    change Q6StructuralWorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_head r e l h
  · obtain ⟨r, hr⟩ := Q6StructuralReturn.recipe.gen_surjective i
    change Q6StructuralReturn.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralReturn.typedFaces r e).map Q6StructuralReturn.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_head m
  · obtain ⟨r, hr⟩ := Q6StructuralSealLN.recipe.gen_surjective i
    change Q6StructuralSealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralSealLN.typedFaces r e).map Q6StructuralSealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_head m
  · change Z10BStructuralProbe.repair (Q6StructuralProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Q6StructuralProbeFamily.stringFamily.gen i) f = some m → Head m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_head a
    unfold Z10BStructuralProbe.repair at h
    split at h
    · simp only [Q6InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbase _ m hm).append _
      · exact hbase e l h
    · exact hbase e l h
  · change (Q6StructuralProbeResetLN.typedFaces i.val e).map
      Q6StructuralProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_head m

/-- **The complete Z10B source base.** -/
theorem base_head : FaceHead Z10BStructural.base :=
  faceHead_union seed_head (faceHead_union drop_head core_head)

end FLCZ10B

open FLCZ10B in
/-- **`.z10b` is free of the gate label**, every frame. -/
theorem z10b_free (s frame j : Fin 4) : GateFree s frame (.z10b j) := by
  intro i e l h
  obtain ⟨a, ha, rfl⟩ := R5LabelOwnershipR1Z10B.installed_sound j i e l h
  have hz : Head a := by
    rcases ha with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact seed_head k _ a hk
    · exact drop_head k _ a hk
    · exact core_head k _ a hk
  exact (hz.append (FrozenFrames.suffix j)).ne s frame

#print axioms z10b_free


/-! ## 3. `.seed`: `SEED:` bonds and the DRP/TDN launches -/

section Seed

open Tile.Section4.U4.FamilySeed

theorem bond_stem (k : Nat) (v : String) (h : bond k = some v) : Stem v := by
  simp only [bond, Option.some.injEq] at h
  subst h
  exact Stem.append (Stem.lit (by decide)) _

theorem launch_stem : Stem launch := by unfold launch; gstem_tac

theorem rawLaunch_stem (t : Fin 5) : Stem (rawLaunch t) := launch_stem.append _

theorem tdnLaunch_stem : Stem FamilySeedV7g.tdnLaunch := by
  unfold FamilySeedV7g.tdnLaunch; gstem_tac

theorem normalize_stem {x : String} (h : Stem x) : Stem (FamilySeed.normalize x) := by
  unfold FamilySeed.normalize
  split_ifs
  · exact launch_stem
  · exact launch_stem.append _
  · exact launch_stem.append _
  · exact launch_stem.append _
  · exact h

theorem tile_stem (f : Fin 6 → GluePort Label) (hf : ∀ k v, f k = some v → Stem v)
    (q : Direction 3) (v : String) (h : tile f q = some v) : Stem v := by
  unfold tile at h
  split_ifs at h <;> exact hf _ _ h

theorem lift_stem (t : PhysicalTile 3 Label) (ht : ∀ q v, t q = some v → Stem v)
    (q : Direction 3) (v : String)
    (h : Tile.ATAM.GlueLift.liftTile FamilySeed.normalize t q = some v) : Stem v := by
  rw [Tile.ATAM.GlueLift.liftTile_apply] at h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  exact normalize_stem (ht q w hw)

theorem seed_label_stem (e : Direction 3) (l : String) (h : R5LabelOwnershipR1Seed.allows e l) :
    Stem l := by
  have hr : ∀ (p : Fin 5) (m : Fin 16) (x : String), Stem x → ∀ q v,
      FamilySeedV7g.rootAtLaunch p m x q = some v → Stem v := by
    intro p m x hx
    refine tile_stem _ ?_
    intro k v hv
    split_ifs at hv <;> first
      | exact bond_stem _ _ hv
      | (cases hv; exact hx)
  rcases h with ⟨p, m, h⟩ | ⟨p, m, t, h⟩ | ⟨m, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
  · refine lift_stem _ (tile_stem _ ?_) e l h
    intro k v hv
    split_ifs at hv <;> first | exact bond_stem _ _ hv | cases hv
  · refine lift_stem _ (tile_stem _ ?_) e l h
    intro k v hv
    split_ifs at hv <;> first
      | exact bond_stem _ _ hv
      | (cases hv; exact rawLaunch_stem t)
  · refine lift_stem _ (tile_stem _ ?_) e l h
    intro k v hv
    split_ifs at hv <;> first | exact bond_stem _ _ hv | cases hv
  · unfold FamilySeedV7g.tdnRoot at h
    split_ifs at h
    · exact hr _ _ _ tdnLaunch_stem e l h
    · exact hr _ _ _ (tdnLaunch_stem.append _) e l h
  · unfold FamilySeedV7g.oddRoot at h
    split_ifs at h
    · exact hr _ _ _ (tdnLaunch_stem.append _) e l h
    · exact hr _ _ _ (tdnLaunch_stem.append _) e l h

/-- **`.seed` is free of the gate label.** -/
theorem seed_free (s frame : Fin 4) : GateFree s frame .seed := by
  intro i e l h
  exact (seed_label_stem e l (R5LabelOwnershipR1Seed.installed_sound i e l h)).ne s frame

end Seed

#print axioms seed_free

/-! ## 4. `.drp`: the DRP relabel `c43-r1- ↦ c43-r1-DRP:` and the DRP route spellings -/

section Drp

open Tile.Section4.U4.DRPString
open Tile.Section4.Round3.R5SeedRootedNative (Pre)

/-- Every face of `t` carries a stemmed label. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ d v, t d = some v → Stem v

/-- Every PROBE reader spelling is rooted at `c43-r1-`. -/
theorem probe_pre (g : Tile.Section4.Round3.Q6StructuralProbeReader.Label) :
    Pre "c43-r1-" (Tile.Section4.Round3.Q6StructuralProbeReader.labelSpell g) := by
  cases g with
  | north port =>
    cases port <;> (dsimp only [Tile.Section4.Round3.Q6StructuralProbeReader.labelSpell, Tile.Section4.Round3.Q6StructuralProbeReader.northPortSpell, Tile.Section4.Round3.Q6StructuralProbeReader.northBase]; try simp only []) <;> pre_tac
  | guide p s port =>
    cases port <;> (dsimp only [Tile.Section4.Round3.Q6StructuralProbeReader.labelSpell, Tile.Section4.Round3.Q6StructuralProbeReader.guidePortSpell]; try simp only []) <;> pre_tac
  | resetStart p key =>
    (dsimp only [Tile.Section4.Round3.Q6StructuralProbeReader.labelSpell]; try simp only []); pre_tac

/-- **The DRP relabel of a PROBE spelling begins `c43-r1-DRP:`.** -/
theorem nativeLabel_stem (g : Tile.Section4.Round3.Q6StructuralProbeReader.Label) :
    Stem (DRPSourceNative.nativeLabel g) := by
  obtain ⟨r, hr⟩ := probe_pre g
  unfold DRPSourceNative.nativeLabel
  rw [hr]
  obtain ⟨t1, h1⟩ := replace_keep "c43-r1-" r "PROBE6.BAD" "DRP.c" (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_hit "" t1 "c43-r1-" "c43-r1-DRP:" (by decide) (by decide)
  rw [show "c43-r1-" ++ t1 = "" ++ ("c43-r1-" ++ t1) by simp, h2, String.empty_append]
  exact Stem.append (Stem.lit (by decide)) _

theorem drp_stem (x : String) : Stem (drp x) := by
  unfold drp; exact Stem.append (Stem.lit (by decide)) _

theorem routeLabel_stem (x k : String) : Stem (routeLabel x k) := drp_stem _

theorem lift_native_TS (t : PhysicalTile 3 Tile.Section4.Round3.Q6StructuralProbeReader.Label) :
    TS (Tile.ATAM.GlueLift.liftTile DRPSourceNative.nativeLabel t) := by
  intro d v h
  rw [Tile.ATAM.GlueLift.liftTile_apply] at h
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact nativeLabel_stem g

theorem serialTile_TS (points : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalFace : Direction 3 × String) (i : Fin points.length)
    (hi : Stem incoming) (he : ∀ n, Stem (edge n)) (hf : Stem finalFace.2) :
    TS (serialTile points producer incoming edge finalFace i) := by
  intro d v h
  unfold serialTile at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h
  all_goals first | exact hi | exact he _ | exact hf | skip
  all_goals (split_ifs <;> first | exact hi | exact he _ | exact hf)

theorem serialTiles_TS (points : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalFace : Direction 3 × String)
    (hi : Stem incoming) (he : ∀ n, Stem (edge n)) (hf : Stem finalFace.2) :
    ∀ t ∈ serialTiles points producer incoming edge finalFace, TS t := by
  intro t ht
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
  exact serialTile_TS points producer incoming edge finalFace i hi he hf

theorem launch_stem' (p cont : Bool) : Stem (if cont then contLaunch p else oldLaunch p) := by
  split_ifs
  · unfold contLaunch; exact drp_stem _
  · unfold oldLaunch; split_ifs <;> gstem_tac

theorem headTile_TS (p : Bool) (key launch : String) (hl : Stem launch) :
    TS (headTile p key launch) := by
  intro d v h
  unfold headTile at h
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact routeLabel_stem _ _
  · exact hl

theorem routeTiles_TS (p cont : Bool) (n : Fin 5) : ∀ t ∈ routeTiles p cont n, TS t := by
  intro t ht
  unfold routeTiles at ht
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap] at ht
  rcases ht with ((ht | rfl) | ⟨j, -, ht⟩) | ht
  · exact serialTiles_TS _ _ _ _ _ (drp_stem _) (fun _ => routeLabel_stem _ _)
      (routeLabel_stem _ _) t ht
  · intro d v h
    unfold tailFork at h
    split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      exact routeLabel_stem _ _
  · rcases ht with (ht | ht) | rfl
    · exact serialTiles_TS _ _ _ _ _ (routeLabel_stem _ _) (fun _ => routeLabel_stem _ _)
        (routeLabel_stem _ _) t ht
    · exact serialTiles_TS _ _ _ _ _ (routeLabel_stem _ _) (fun _ => routeLabel_stem _ _)
        (routeLabel_stem _ _) t ht
    · intro d v h
      unfold middleFork at h
      split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
        exact routeLabel_stem _ _
  · exact serialTiles_TS _ _ _ _ _ (routeLabel_stem _ _) (fun _ => routeLabel_stem _ _)
      (launch_stem' p cont) t ht

theorem stationTiles_TS (p b : Bool) : ∀ t ∈ stationTiles p b, TS t := by
  intro t ht
  unfold stationTiles at ht
  simp only [List.mem_append, List.mem_singleton, List.mem_map] at ht
  rcases ht with (ht | ⟨x, -, rfl⟩) | rfl
  · unfold DRPSourceNative.nativeTiles DRPSourceNative.nativePiece at ht
    simp only [List.mem_map] at ht
    obtain ⟨y, ⟨z, -, rfl⟩, rfl⟩ := ht
    exact lift_native_TS _
  · exact lift_native_TS _
  · intro d v h
    unfold stationFork at h
    split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      exact drp_stem _

theorem rawGen_TS (i : SourceRole) : TS (rawGen i) := by
  rcases i with (⟨sp, i⟩ | ⟨rp, i⟩) | ⟨p, cont⟩
  · exact stationTiles_TS _ _ _ (List.getElem_mem _)
  · exact routeTiles_TS _ _ _ _ (List.dropLast_subset _ (List.getElem_mem _))
  · exact headTile_TS _ _ _ (launch_stem' p cont)

/-- **`.drp` is free of the gate label**, every frame. -/
theorem drp_free (s frame j : Fin 4) : GateFree s frame (.drp j) := by
  intro i e l h
  obtain ⟨x, hx, rfl⟩ := R5LabelOwnershipR1DRP.installed_sound j i e l h
  have hs : Stem x := by
    rcases hx with ⟨r, -, hr⟩ | hr
    · exact rawGen_TS r _ _ hr
    · exact headTile_TS false _ _ (by unfold portLabel; gstem_tac) _ _ hr
  exact (hs.append _).ne s frame

end Drp

#print axioms drp_free

/-! ## 5. `.cbp`: the side rename on the four SELECT codebooks (one fact per codebook) -/

section CBP

open Tile.Section4.U4.FamilySelectSpelling
open Tile.Section4.Round3.R5SeedRootedNative (CBPNative cbpLft CBPCodebookNamespaced
  cbp_native_class Pre)

/-- Codebook `FamilySelectSpelling.evenTemplates`: every class template is `c43-r1-BF0:`-rooted. -/
def CbpEvenTemplates : Prop :=
  ∀ (i : Nat) (t : Nat × Bool × String), evenTemplates[i]? = some t → Pre "c43-r1-BF0:" t.2.2
/-- Codebook `FamilySelectSpelling.oddTemplates`. -/
def CbpOddTemplates : Prop :=
  ∀ (i : Nat) (t : Nat × Bool × String), oddTemplates[i]? = some t → Pre "c43-r1-BF0:" t.2.2
/-- Codebook `FamilySelectSpelling.evenPrivate`: every route-private entry is CBP-native. -/
def CbpEvenPrivate : Prop := ∀ (i : Nat) (x : String), evenPrivate[i]? = some x → CBPNative x
/-- Codebook `FamilySelectSpelling.oddPrivate`. -/
def CbpOddPrivate : Prop := ∀ (i : Nat) (x : String), oddPrivate[i]? = some x → CBPNative x

theorem cbpCodebook_of (h1 : CbpEvenTemplates) (h2 : CbpOddTemplates) (h3 : CbpEvenPrivate)
    (h4 : CbpOddPrivate) : CBPCodebookNamespaced := by
  refine ⟨fun odd i t ht => ?_, fun odd i x hx => ?_⟩
  · cases odd
    · exact h1 i t (by simpa using ht)
    · exact h2 i t (by simpa using ht)
  · cases odd
    · exact h3 i x (by simpa using hx)
    · exact h4 i x (by simpa using hx)

theorem lit_two_replace (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "") (hp2 : p2 ≠ "")
    (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : Sep L) :
    Stem ((L.replace p1 r1).replace p2 r2) := by
  rw [show L = L ++ "" from String.append_empty.symm]
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, t2, hL, rfl⟩

theorem cbp_sideSpell_stem (d : Fin 4) (x : String) (hx : CBPNative x) :
    Stem (sideSpell d x) := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString d.val ++ t1) =
        "c43-r1-B" ++ ("F" ++ toString d.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-B" ("F" ++ toString d.val ++ t1) "FUP0"
      ("FUP" ++ toString d.val) (by decide) (by decide)
    rw [h2]
    exact ⟨_, _, by decide, rfl⟩
  · obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString d.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString d.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString d.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩
  all_goals
    exact lit_two_replace _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

theorem cbp_invalid_stem (d : Fin 4) (n : Nat) :
    Stem (sideSpell d ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

theorem cbp_spell_stem (hcb : CBPCodebookNamespaced) (d : Fin 4)
    (l : Bool × Tile.Section4.Round3.PassDriverSelect.Label) : Stem (spell d l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact cbp_invalid_stem d l.2.1
  | some x => exact cbp_sideSpell_stem d x (cbp_native_class hcb l.1 l.2 x h)

theorem cbp_route_stem (d : Fin 4) (parity : Bool)
    (key : FamilySelectKeyedRouteStructural.Key)
    (p : FamilySelectKeyedRouteStructural.Port) :
    Stem (FamilySelectKeyedRouteStructural.spell d parity key p) := by
  cases p
  case launch =>
    simp only [FamilySelectKeyedRouteStructural.spell,
      FamilySelectKeyedRouteStructural.launchSpell]
    cases key <;> simp only [str_toString, ← String.append_assoc] <;> gstem_tac
  all_goals
    simp only [FamilySelectKeyedRouteStructural.spell, str_toString]
    gstem_tac

/-- **`.cbp` is free of the gate label**, given the four codebook facts. -/
theorem cbp_free (h1 : CbpEvenTemplates) (h2 : CbpOddTemplates) (h3 : CbpEvenPrivate)
    (h4 : CbpOddPrivate) (s frame side : Fin 4) : GateFree s frame (.cbp side) := by
  have hcb := cbpCodebook_of h1 h2 h3 h4
  intro i e l h
  obtain ⟨x, hx, hl⟩ := R5LabelOwnershipCBP.installed_sound side i e l h
  subst hl
  unfold FrozenFrames.label
  apply Stem.ne _ s frame
  apply Stem.append
  rcases hx with ⟨_, g, _, rfl⟩ | ⟨parity, key, p, _, rfl⟩
  · exact cbp_spell_stem hcb side g
  · exact cbp_route_stem side parity key p

end CBP

/-! ## 6. `.q6e`: one fact on the Q6E codebook -/

section Q6E

/-- Codebook `Q6EvenLabelData.labelAt`: every entry has a gate-separated stem or is the lookup
default `""`. -/
def Q6ECodebookGate : Prop :=
  ∀ k : Nat, Stem (Q6EvenLabelData.labelAt k) ∨ Q6EvenLabelData.labelAt k = ""

/-- The literal stems of the structural Q6E source separate from the target. -/
theorem q6eStems_sep : ∀ p ∈ Q6ESourceLabels.stemsC, Sep (String.ofList p) := by decide

set_option linter.unusedVariables false in
/-- **`.q6e` is free of the target label**, every frame: every face label of the structural
`R5Q6Lo3Q6EStructural.sourceFamily j` begins with a stem of `Q6ESourceLabels.stemsC`.  The
codebook argument `hcb` of the former literal family is no longer read. -/
theorem q6e_free (hcb : Q6ECodebookGate) (s frame j : Fin 4) : GateFree s frame (.q6e j) := by
  intro i e l h
  change (R5Q6Lo3Q6EStructural.sourceFamily j).gen i e = some l at h
  obtain ⟨p, hp, rest, rfl⟩ := Q6ESourceLabels.family_stem j i e l h
  exact ((Stem.lit (q6eStems_sep p hp)).append rest).ne s frame

end Q6E

#print axioms cbp_free
#print axioms q6e_free

/-! ## 7. The RET families: direction-aware, from one fact per generated RET table

The RET stock spells exactly the gate namespace: DSTOP (a `realD` row) carries
`c43-r1-ret[D,gate]#side<s>@F<frame>` on its producing face (`RET-BGATE-SEAM.md`: each tagged
gate label has one producer, `RET_DSTOP`).  So the direction-blind `GateFree` is **false** for
the RET family of the owner's side and frame (this was `R5GateFibre.GateFreeRest.ret/retSide`);
the fibre only needs the gate's *input* face `rotD frame s yp`, which is `GateFreeAt`. -/

section Ret

open Tile.Section4.U4.ReturnStructural
open Tile.Section4.Round3.R5RetNativeJ (rotD)
open Tile.Section4.Round3.R5CdCoherence (GateFibre)
open Tile.Section4.Round3.QT (rhoPow)
open Tile.Section4.Round3.PassDriverReturnGenerated (Label)

abbrev ypC : Direction 3 := Tile.Section4.U4.CDprimeStructural.yp

/-- A family carries the target label on no face that is the gate's input face. -/
def GateFreeAt (s frame : Fin 4) (f : Fam) : Prop :=
  (r5Inventory.family f).FaceLabelsIn
    (fun e l => e = rotD frame s ypC → l ≠ FrozenBgateSideFrames.inputLabel s frame)

theorem GateFree.at {s frame : Fin 4} {f : Fam} (h : GateFree s frame f) : GateFreeAt s frame f :=
  fun i e l hl _ => h i e l hl

/-- Table `ReturnRoleData.labelName`: every RET source label begins with a gate-separated stem
(they are `c43-r1-RET:…` or the PRB literal). -/
def RetLabelsSep : Prop := ∀ k : Label, Stem (ReturnRoleData.labelName k)

/-- Table `ReturnRoleData.labelName`: no stripped label contains `#`. -/
def RetStrippedNoHash : Prop := ∀ k : Label, '#' ∉ (stripDriver (sourceName k)).toList

/-- Table `ReturnRoleData.labelName`: the side rename rewrites exactly the trailing `#side0`. -/
def RetSideRename : Prop :=
  ∀ (k : Label) (s : Fin 4), s ≠ 0 →
    ReturnSideStructural.sideLabel s (repairName k) =
      stripDriver (sourceName k) ++ ("#side" ++ toString s.val)

/-- Table `ReturnRoleData.labelName`: one index strips to the gate stem. -/
def RetGateIndex (kG : Label) : Prop :=
  ∀ k : Label, stripDriver (sourceName k) = "c43-r1-ret[D,gate]" → k = kG

/-- Table `PassDriverReturnGenerated.tileRows`: no RET row carries the gate label on `+y`. -/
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
    (h : toString s'.val ++ FrozenFrames.suffix j = toString s.val ++ FrozenFrames.suffix frame) :
    s' = s ∧ j = frame := by
  revert h
  fin_cases s' <;> fin_cases j <;> fin_cases s <;> fin_cases frame <;> decide

/-- **Parsing a tagged RET label against the target.** -/
theorem tag_parse (x : String) (hx : '#' ∉ x.toList) (s' j s frame : Fin 4)
    (h : x ++ ("#side" ++ toString s'.val) ++ FrozenFrames.suffix j =
      FrozenBgateSideFrames.inputLabel s frame) :
    x = "c43-r1-ret[D,gate]" ∧ s' = s ∧ j = frame := by
  rw [inputLabel_eq] at h
  have hG : G = "c43-r1-ret[D,gate]" ++ "#side" := by decide
  rw [hG] at h
  have hl := congrArg String.toList h
  have hh : ("#side" : String).toList = '#' :: ("side" : String).toList := by decide
  simp only [String.toList_append, List.append_assoc, hh, List.cons_append] at hl
  obtain ⟨e1, e2⟩ := split_hash hx (by decide) hl
  refine ⟨String.toList_injective e1, ?_⟩
  have e3 := List.append_cancel_left e2
  exact tag_digit s' j s frame (String.toList_injective (by simpa [String.toList_append] using e3))

theorem repairName_split (k : Label) :
    repairName k = stripDriver (sourceName k) ++ ("#side" ++ toString (0 : Fin 4).val) := by
  show stripDriver (sourceName k) ++ "#side0" = _
  congr 1

theorem perm_symm_rot (j : Fin 4) (x : Direction 3) :
    (Tile.Section4.U4.FrameAction.dirPerm (rhoPow j.val)).symm
      ((rhoPow j.val).rotateDirection x) = x := by
  change (rhoPow j.val).inverse.rotateDirection _ = _
  rw [QuarterTurn.rotateDirection_inverse]

/-- A repaired RET tile, as installed (side image `s'`, frame `j`): its label on the gate's
input face is never the target. -/
theorem repair_face_ne (hnh : RetStrippedNoHash) (hside : RetSideRename) {kG : Label}
    (hidx : RetGateIndex kG) (hrow : RetRowsNoGateInput kG) (s frame s' j : Fin 4)
    {i : Fin 305} {t0 : PhysicalTile 3 Label} (hi : sourceTile? i = some t0)
    (l : String)
    (h : Tile.Section4.U4.FrozenFrames.tile j
      (if s' = 0 then GlueLift.liftTile repairName t0
        else ReturnSideStructural.sideTile s' (GlueLift.liftTile repairName t0))
      (rotD frame s ypC) = some l) :
    l ≠ FrozenBgateSideFrames.inputLabel s frame := by
  intro hl
  subst hl
  rw [Tile.Section4.U4.FrozenFrames.tile_apply] at h
  obtain ⟨w, hw, hwl⟩ := Option.map_eq_some_iff.mp h
  by_cases hs0 : s' = 0
  · rw [if_pos hs0, GlueLift.liftTile_apply] at hw
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hw
    rw [Tile.Section4.U4.FrozenFrames.label, repairName_split] at hwl
    obtain ⟨hx, h1, h2⟩ := tag_parse _ (hnh k) 0 j s frame (by rw [← hwl])
    subst h1 h2
    have hkG := hidx k hx
    subst hkG
    have hd : (Tile.Section4.U4.FrameAction.dirPerm (rhoPow j.val)).symm (rotD j 0 ypC) = ypC := by
      unfold rotD
      rw [show ((0 : Fin 4).val) = 0 from rfl,
        Tile.Section4.Round3.R5RetNativeJ.rotateDirection_rhoPow_zero, perm_symm_rot]
    rw [hd] at hk
    exact hrow i t0 hi hk
  · rw [if_neg hs0] at hw
    change (GlueLift.liftTile repairName t0
      ((Tile.Section4.U4.FrameAction.dirPerm (QT.rhoPow s'.val)).symm _)).map
        (ReturnSideStructural.sideLabel s') = some w at hw
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hw
    rw [GlueLift.liftTile_apply] at hy
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hy
    rw [Tile.Section4.U4.FrozenFrames.label, hside k s' hs0] at hwl
    obtain ⟨hx, h1, h2⟩ := tag_parse _ (hnh k) s' j s frame (by rw [← hwl])
    subst h1 h2
    have hkG := hidx k hx
    subst hkG
    have hd : (Tile.Section4.U4.FrameAction.dirPerm (rhoPow s'.val)).symm
        ((Tile.Section4.U4.FrameAction.dirPerm (rhoPow j.val)).symm (rotD j s' ypC)) = ypC := by
      unfold rotD
      rw [perm_symm_rot, perm_symm_rot]
    rw [hd] at hk
    exact hrow i t0 hi hk

theorem repair_stock_cases (u : PhysicalTile 3 String) (hu : u ∈ repair194.stock) :
    ∃ i t0, sourceTile? i = some t0 ∧ u = GlueLift.liftTile repairName t0 := by
  have hl : ∀ L : List (Fin 305),
      u ∈ (Family.ofList (L.filterMap repairTile?)).stock →
        ∃ i t0, sourceTile? i = some t0 ∧ u = GlueLift.liftTile repairName t0 := by
    intro L hL
    rw [Family.stock_ofList, List.mem_toFinset, List.mem_filterMap] at hL
    obtain ⟨i, -, hi⟩ := hL
    change (sourceTile? i).map (GlueLift.liftTile repairName) = some u at hi
    obtain ⟨t0, ht0, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact ⟨i, t0, ht0, rfl⟩
  rcases (repair_mem_iff u).mp hu with ⟨hw, -⟩ | hc | hd
  · exact hl _ hw
  · exact hl _ hc
  · exact hl _ hd

/-- **`.ret j` never carries the target on the gate's input face.** -/
theorem ret_freeAt (hsep : RetLabelsSep) (hnh : RetStrippedNoHash) (hside : RetSideRename)
    {kG : Label} (hidx : RetGateIndex kG) (hrow : RetRowsNoGateInput kG) (s frame j : Fin 4) :
    GateFreeAt s frame (.ret j) := by
  intro i e l h he
  subst he
  have hm : (r5Inventory.family (.ret j)).gen i ∈ (ReturnSideStructural.retFamily j).stock :=
    Family.gen_mem_stock _ i
  rw [ReturnSideStructural.retFamily, Tile.Section4.U4.FrozenFrames.stock_family] at hm
  obtain ⟨u, hu, hut⟩ := Finset.mem_image.mp hm
  rw [← hut] at h
  rcases (base_mem_iff u).mp hu with hn | ⟨hw, hw'⟩ | hc | hd
  · rw [native_string_stock] at hn
    obtain ⟨t0, -, rfl⟩ := Finset.mem_image.mp hn
    rw [Tile.Section4.U4.FrozenFrames.tile_apply] at h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [GlueLift.liftTile_apply] at hw
    obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp hw
    exact ((hsep k).append _).ne s frame
  all_goals
    obtain ⟨i0, t0, hi0, rfl⟩ := repair_stock_cases u (by
      rw [repair_mem_iff]
      first
        | exact Or.inl ⟨hw, by assumption⟩
        | exact Or.inr (Or.inl hc)
        | exact Or.inr (Or.inr hd))
    exact repair_face_ne hnh hside hidx hrow s frame 0 j hi0 l (by rw [if_pos rfl]; exact h)

/-- **`.retSide s3 j` never carries the target on the gate's input face.** -/
theorem retSide_freeAt (hnh : RetStrippedNoHash) (hside : RetSideRename)
    {kG : Label} (hidx : RetGateIndex kG) (hrow : RetRowsNoGateInput kG) (s frame : Fin 4)
    (s3 : Fin 3) (j : Fin 4) : GateFreeAt s frame (.retSide s3 j) := by
  intro i e l h he
  subst he
  have hm : (r5Inventory.family (.retSide s3 j)).gen i ∈
      (ReturnSideStructural.sideFamily (ReturnSideStructural.sideOfId s3) j).stock :=
    Family.gen_mem_stock _ i
  obtain ⟨u, hu, hut⟩ := (ReturnSideStructural.sideFamily_mem_iff _ j _).mp hm
  rw [← hut] at h
  obtain ⟨i0, t0, hi0, rfl⟩ := repair_stock_cases u hu
  have hne : ReturnSideStructural.sideOfId s3 ≠ 0 := by
    intro h0
    have := congrArg Fin.val h0
    simp [ReturnSideStructural.sideOfId] at this
  exact repair_face_ne hnh hside hidx hrow s frame _ j hi0 l (by rw [if_neg hne]; exact h)

end Ret

#print axioms ret_freeAt
#print axioms retSide_freeAt

/-! ## 8. Pinning `a.f`: the installed CBP renderer -/

section Pin


variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Section4.Round3.R5Witness.R5CodeData Tile.Section4.U4.R5Platform.platform
    Tile.Section4.U4.R5Platform.tileIndex code hcode)

/-- The gate's BF index is the CBP source index of the side. -/
theorem bfIndex_sideIdx (d : Fin 4) :
    FrozenBgateFrames.bfIndex d = (MacroSeedR5Lane.sideIdx d).val := by
  fin_cases d <;> rfl

/-- The CBP frame of the source index of side `d` is `d`. -/
theorem cbpFrame_sideIdx (d : Fin 4) :
    CBPElbow.cbpFrameIndex (MacroSeedR5Lane.sideIdx d) = d := by
  fin_cases d <;> rfl

/-- Under the rotation tie the gate's total frame is the SELECT side. -/
theorem totalFrame_tie (s frame d : Fin 4) (h : (frame.val + s.val) % 4 = d.val) :
    FrozenBgateSideFrames.totalFrame s frame = d := by
  apply Fin.ext
  simp only [FrozenBgateSideFrames.totalFrame]
  omega

end Pin

/-! ## 9. Assembly: `GateFibre` from one fact per generated table -/

section Assembly

open Tile.Section4.Round3.PassDriverReturnGenerated (Label)
open Tile.Section4.Round3.R5CdCoherence (GateFibre)

/-- **The generated-table facts `GateFibre` needs**, one field per generated table:
the RET label table `ReturnRoleData.labelName` (four facts), the RET row table
`PassDriverReturnGenerated.tileRows` (one), the four SELECT codebooks
`FamilySelectSpelling.{even,odd}{Templates,Private}`, the Q6E codebook `Q6EvenLabelData.labelAt`. -/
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


end Tile.Section4.Round3.R5GateFibre2
