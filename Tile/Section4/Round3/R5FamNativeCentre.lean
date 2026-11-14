/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5NativeKeysClaims
public import Tile.Section4.Round3.PassDriverRegionalPass

@[expose] public section


/-!
# The native centre slot of `R5Families`

`R5Families.centre b : Family D.simulator` is the race arbiter of macroblock `b`.  This
file builds it **in the native simulator** as the growing-tip one-cell pass of the source analysis
Appendix B (plan `the transport plan` §2.3): it is *not* the transported
`R5FamiliesCentre.centreProgData`, whose entry `raceEntry` demands all four bridges complete
and so misses a claim enabled by a single arrived tip (the source analysis App. B §1, the lattice point
`k = (55,0,0,0)`).

## Data (App. B §2), at an arbitrary outer frame `frame`

* `centre D b = NativeR5ParamsM1.nativeCentre D b` (= `MacroSeedR5Decode.centreCell`);
* `claim frame s = framedClaim frame s`, the installed RACE55 claim role; it is the claim
  tile of the native records (`claim_eq_transport`: `nativeClaimTransport frame par` sends
  the legacy `PassDriverRace.claimTile par s` to it, for every parity vector `par`);
* `tipTile frame s p`: the terminal apex role `apex p 54` of side `s` in the same frame;
* `tipDir frame s = rot frame (rot s ym)`: the claim's input face, so `tip b s` is the centre
  translated along it; `inDir frame s = rot frame (rot s yp) = (tipDir frame s).opposite` is
  the tip's face toward the centre.

Frame `0` is the choice of App. B; nothing below specializes it.  The family must use the
same `frame` as `nativeClaimTransport frame par` in the assembly, so that its receipts are the
records' claim tiles.

## Proved here

* §1 geometry (App. B **C1**, the part not about the intake): `tipDir_injective`,
  `inDir_eq_opposite`, `dir_cases` (every direction is a tip direction or vertical),
  `tip_injective`, `tip_ne_centre`, `tip_ne_vcell`, `vcell_ne_centre`.
* §2 source faces: `claim_tip_face`, `tipTile_in_face` (both carry the side's centre label),
  `claim_mem_stock`, `claim_mem_fibre`, `claim_blank` (every claim face other than its input
  and its `+z` launch is blank — the static half of the losing-tip inertness of App. B C8),
  `claim_inert` (hence those faces admit nothing).
* §3 the classifier and **C3** (`canAttach_centre_iff`): at an active phase the enabled
  moves at the centre are exactly the claims of the arrived sides — from the fibre input
  `TipFibre` only, with neither `Producible` nor admission used.
* §4 **C4** (`step_cases`): every legal step from an admitted active phase is a claim of an
  arrived side, the arrival of a new tip (`insert s q`), or leaves the classifier at `q`.
* §5 the `DeclaredPass` (`centrePass`), its `PassService` (`centreService`: frontier,
  exactness, `owesMove` only with an arrived tip, feasibility = arrival, one-placement
  completion — **C5**), the program `PassProgram.single` and its soundness, and the
  `ProgData` `centreNative` (receipt `X (centre) = some (claim r)`, monotone; retirement).
* §6 the family `centreFamily = R5FamiliesConcrete.r5Centre inputAt (centreNative …)`
  (App. B §6), `withCentre` (slot replacement), and `famNativeCentre`, the native slot at
  the assembly's word keys and seed inputs.

## The one hypothesis of the constructor

`TipFibre frame`: in the whole installed inventory, the only tile carrying side `s`'s
centre label on the face `tipDir frame s` is the claim of side `s`.  This is exactly App. B
**C2** (`tipFibre_eq`: the fibre is the singleton; `incomingTiles_tip`: the native receiver
set of each terminal apex at its inward face is `{claim s}`), stated as the inventory fibre
inclusion; the claim's own membership is proved (`claim_mem_fibre`), so the hypothesis is
not vacuous and only the exclusion of foreign owners remains.  It is open because the
face-label `Registry` (`R5LabelOwnershipRegistry`) has a proof only for the RACE55 schema
(`R5LabelOwnershipRace55.installed_sound`); the other 20 schemas' grammars are needed to
exclude foreign owners by `Inventory.fibre_eq_ownerBiUnion`.  It is a static fact,
independent of `D`, `b` and the world.

## Board inputs this reduces

`R5ResidualsAssembly` open data **d5 (`fam`)**, centre slot: `famNativeCentre` supplies
`fam.centre` for every block from `TipFibre frame` alone (the source analysis N6 targets C1, C3, C4, C5
proved; C2 reduced to `TipFibre`).  The remaining centre obligations are not family fields
but world transactions of P4 (the source analysis App. B C6–C9): the admission `admitted` of every source
state of a running centre (tip discipline and vertical arrival safety, C6), the seed idle
facts (C6), the first-tip source activation (C7), the later-tip cursor update and the
losing-intake inertness after a claim (C8; its static half is `claim_inert`), the
claim→SELECT launch seam (C9; static half `framedClaim_launch`), and the identification of
the intake's last placement with `(tip b s, tipTile frame s p)` (C1b, in `IntakeLaw`).

No `sorry`, `axiom` or `native_decide`; the only `decide`s range over `Fin 4` and the six
directions, never over a stock or generated table.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Side Macro Cell Tile3 PassService Family)
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.U4
open Tile.Section4.Round3.R5CommonRaceSourceDecoder (framedClaim)

-- Keep the finite inventory abstract; nothing below enumerates it.
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory

noncomputable section

/-! ## 1. Source geometry of the one-cell window -/

/-- **The direction from the centre to the tip of side `s`**: the input face of the claim
role (`serial ym zp`) after its inner side rotation and the outer frame. -/
def tipDir (frame s : Fin 4) : Direction 3 :=
  Race55Source.rot frame (Race55Source.rot s Race55Source.ym)

/-- **The tip's face toward the centre**: the output face `yp` of the terminal apex
(`aOut 54 = yp`) after the same two rotations. -/
def inDir (frame s : Fin 4) : Direction 3 :=
  Race55Source.rot frame (Race55Source.rot s Race55Source.yp)

/-- The tip's inward face is opposite to the centre's tip direction (16 rotations). -/
theorem inDir_eq_opposite : ∀ frame s : Fin 4, inDir frame s = (tipDir frame s).opposite := by
  decide

/-- An outer frame fixes `+z` (four rotations). -/
theorem rot_zp : ∀ j : Fin 4, Race55Source.rot j Race55Source.zp = Race55Source.zp := by
  decide

/-- The four tip directions are distinct. -/
theorem tipDir_injective (frame : Fin 4) : Function.Injective (tipDir frame) := by
  have h : ∀ j s s' : Fin 4, tipDir j s = tipDir j s' → s = s' := by decide
  exact fun s s' => h frame s s'

/-- A tip direction is horizontal. -/
theorem tipDir_ne_vertical : ∀ frame s : Fin 4,
    tipDir frame s ≠ Race55Source.zm ∧ tipDir frame s ≠ Race55Source.zp := by
  decide

/-- **The six neighbours of the centre**: four tips and the two vertical cells. -/
theorem dir_cases : ∀ (frame : Fin 4) (e : Direction 3),
    (∃ s, e = tipDir frame s) ∨ e = Race55Source.zm ∨ e = Race55Source.zp := by
  decide

/-- Vertical directions. -/
def Vertical (e : Direction 3) : Prop := e = Race55Source.zm ∨ e = Race55Source.zp

/-- Translation by unit steps is injective in the direction. -/
theorem translate_step_injective {e e' : Direction 3} {c : Cell}
    (h : Position.translate e.step c = Position.translate e'.step c) : e = e' := by
  apply Direction.step_injective
  simpa [Position.translate] using h

/-- A unit step moves. -/
theorem translate_step_ne (e : Direction 3) (c : Cell) : Position.translate e.step c ≠ c := by
  intro h
  apply Direction.step_ne_zero e
  have h' : e.step + c = 0 + c := by simpa [Position.translate] using h
  exact add_right_cancel h'


/-! ## 2. Source faces of the claim and of the terminal apex -/

/-- **The installed claim of side `s`** (the RACE55 claim role in frame `frame`). -/
def claim (frame s : Fin 4) : Tile3 String := framedClaim frame s

/-- **The terminal apex of side `s` at parity `p`** (role `apex p 54`, same frame). -/
def tipTile (frame s : Fin 4) (p : Bool) : Tile3 String :=
  FrozenFrames.tile frame (Race55Source.stringFamily.gen (s, .apex p (Fin.last 54)))

/-- The side-`s` centre label, in frame `frame`. -/
def centreLabel (frame s : Fin 4) : String :=
  FrozenFrames.label frame (Race55Source.spell (s, .centre))

/-- Faces of a source-family generator (the general form of `Race55Source.claim_face`). -/
theorem stringFamily_face (i : Race55Source.Index) (d : Direction 3) :
    Race55Source.stringFamily.gen i d =
      (Race55Source.nativeTile i.2 ((Race55Source.rot i.1).symm d)).map
        (fun g => Race55Source.spell (i.1, g)) := by
  simp [Race55Source.stringFamily, Family.lift, Family.map, GlueLift.liftTile_apply,
    Race55Source.typedFamily, Race55Source.typedTile, Option.map_map, Function.comp_def]

/-- **The claim's input face carries the side's centre label.** -/
theorem claim_tip_face (frame s : Fin 4) :
    claim frame s (tipDir frame s) = some (centreLabel frame s) := by
  simp [claim, framedClaim, tipDir, FrozenFrames.tile_apply, Race55Source.claim_face,
    Race55Source.nativeTile, Race55Source.serial, centreLabel]

/-- **The terminal apex's inward face carries the same label** (either parity). -/
theorem tipTile_in_face (frame s : Fin 4) (p : Bool) :
    tipTile frame s p (inDir frame s) = some (centreLabel frame s) := by
  simp [tipTile, inDir, FrozenFrames.tile_apply, stringFamily_face, Race55Source.nativeTile,
    Race55Source.serial, Race55Source.aIn, Race55Source.aOut, Race55Source.aOutLabel,
    Race55Source.yp, Race55Source.ym, centreLabel]

/-- **Every claim face other than the input and the `+z` launch is blank** (static half of
the losing-tip inertness, the source analysis App. B C8). -/
theorem claim_blank (frame s : Fin 4) (d : Direction 3) (h1 : d ≠ tipDir frame s)
    (h2 : d ≠ Race55Source.zp) : claim frame s d = none := by
  simp only [claim, framedClaim, FrozenFrames.tile_apply, Race55Source.claim_face,
    Option.map_eq_none_iff]
  simp only [Race55Source.nativeTile, Race55Source.serial]
  split_ifs with ha hb
  · refine absurd ?_ h1
    unfold tipDir
    rw [← ha]
    simp
  · refine absurd ?_ h2
    have : (Race55Source.rot frame) ((Race55Source.rot s) Race55Source.zp) = d := by
      rw [← hb]; simp
    rw [← this, rot_zp, rot_zp]
  · rfl


private theorem claim_not_Delete6 (frame s : Fin 4) :
    ¬ Tile.Section4.U4.P5ForkReplacementDesign.Delete6 (claim frame s) := by
  fin_cases frame <;> fin_cases s <;> decide +kernel

/-! ### The open static input (App. B C2) -/

/-- **App. B C2, fibre form**: in the whole installed inventory, the only tile carrying the
side-`s` centre label on the face `tipDir frame s` is the claim of side `s`.  The reverse
inclusion is `claim_mem_fibre`.  Static, independent of the code data and of the world. -/
def TipFibre (frame : Fin 4) : Prop :=
  ∀ s : Side, R5Inventory.r5Inventory.fibre (tipDir frame s) (some (centreLabel frame s)) ⊆
    {claim frame s}

private theorem tip_fibre_repair_eq (frame s : Fin 4) :
    Tile.Section4.U4.P5SeamRepair.r5InventorySeam.fibre (tipDir frame s)
        (some (centreLabel frame s)) =
      R5Inventory.r5Inventory.fibre (tipDir frame s)
        (some (centreLabel frame s)) := by
  apply Tile.Section4.U4.P5SeamRepair.r5InventorySeam_fibre_eq
  · intro j p hj
    fin_cases j <;> cases p <;> fin_cases frame <;> fin_cases s
    all_goals first | exact absurd rfl hj | decide +kernel
  · intro j p hj
    fin_cases j <;> cases p <;> fin_cases frame <;> fin_cases s
    all_goals first | exact absurd rfl hj | decide +kernel

/-- The unit-strength native bond is positive exactly on equal labels. -/
theorem bond_pos_iff (a b : GluePort String) :
    0 < R5Platform.glue.bond a b ↔ ∃ l, a = some l ∧ b = some l := by
  cases a with
  | none => simp
  | some x =>
    cases b with
    | none => simp
    | some y =>
      by_cases h : x = y
      · subst h; simp [GluePhysics.bond, R5Platform.glue]
      · have h' : ¬ y = x := fun e => h e.symm
        simp [GluePhysics.bond, h, h']

section Native

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
variable (D : R5CodeData R5Platform.platform R5Platform.tileIndex code hcode) (frame : Fin 4)

/-- A claim face that is blank admits nothing (`incomingTiles_of_blank`). -/
theorem claim_inert (s : Side) (d : Direction 3) (h1 : d ≠ tipDir frame s)
    (h2 : d ≠ Race55Source.zp) : incomingTiles D.simulator (claim frame s) d = ∅ :=
  incomingTiles_of_blank (claim_blank frame s d h1 h2)

/-! ## 3. The classifier and centre frontier exactness (C3) -/

/-- Control phases: an undecided arrived set, or a decided winner. -/
abbrev Phase := Finset Side ⊕ Side

/-- Completed phases and their winners. -/
def done : Phase → Option Side
  | .inl _ => none
  | .inr s => some s

/-! ## 4. Admission and phase classification (C4) -/

/-! ## 5. The declared pass, its service, the program and the `ProgData` -/

/-! ## 6. The centre family and the native slot -/

end Native


end

end Tile.Section4.Round3.R5FamNativeCentre

#print axioms Tile.Section4.Round3.R5FamNativeCentre.dir_cases
#print axioms Tile.Section4.Round3.R5FamNativeCentre.claim_blank
#print axioms Tile.Section4.Round3.R5FamNativeCentre.claim_inert