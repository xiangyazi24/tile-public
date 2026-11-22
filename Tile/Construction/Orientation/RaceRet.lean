/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.Cone
import Tile.Construction.Return.RetContactRun

/-!
# Orientation cone, RACE55 serial roles and the repaired RET rows

A block of the cone `Src` of `Tile.Construction.Orientation.Cone` (field `orientation`): the RACE55
serial roles (bridge apex, claim, RET_START, AIN0; the fork is outside the cone) and the RET /
RET_SIDE rows with an input assignment (`Tile.Construction.Return.RetContact.predOf`), at every
outer frame `j` and side `s`.

A source carries the U* membership of its tile (`hmem`): every child named by a family law is a
U* tile by the hypothesis of the law, so the closure needs no separate forward membership lemma.

`Case s` is the `ConeLaw` clause of one source, with one child outside the block: the side gate
`Tile.Construction.Frames.FrozenBgateSides.key s j` on
`Tile.Construction.Frames.FrozenBgateSides.inputDir s j` (the RET_SIDE `286` output, a BGATE_SIDE
source).  `race_case` translates the six RACE55 serial laws (`Tile.Construction.Race.Contact`),
`ret_case` the RET law (`Tile.Construction.Return.RetContact.ret_contact` with the one checker run
`Tile.Construction.Return.RetContactRun.retCheck_true`).  The AIN0 child is RET row `150`, whose
assigned input is `xp`.

`hin`, `hinOK`: every input face is nonblank and is not a seed port face.  RACE55 serial inputs
are never `zp`.  For RET rows, the assigned input face is nonblank by the propagation that assigns
it (`Tile.Construction.Return.RetContact.predOf_face`), and every stripped RET label has byte `7`
present and not `n` by the label grammar (`byte7_stripped`); a port label has byte `7` = `n`
(`Tile.Construction.Seed.RootedNative.port_char`), and neither the side tag nor the frame suffix
changes byte `7`.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.RaceRet

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Race.Race55Source (Role nativeTile aIn sIn)
open Tile.Construction.Return.Generated (inventoryTileAt)
open Tile.Construction.Return.RetNativeJ (rotD fN)
open Tile.Construction.Race.Labels (raceTile theta)
open Tile.Construction.Return.RetContact (predOf predOf_lt)
open Tile.Construction.Return.RetLabels (stripped tag)
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

/-! ## 1. The input checker for RET rows -/

/-- Byte `7` of a label name is present and is not `n`. -/
def byte7OK (x : String) : Bool :=
  match x.toList[7]? with
  | some c => c != 'n'
  | none => false

/-- A label in the RET namespace `c43-r1-ret[` has byte `7` = `r`. -/
theorem byte7_retNs {x : String} (h : Tile.Construction.Return.RetLabels.RetNs x) : byte7OK x =
    true := by
  obtain ⟨t, ht⟩ := h
  have hl : ("c43-r1-ret[" : String).toList = ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 't',
      '['] := by
    decide +kernel
  unfold byte7OK
  rw [← ht, hl]
  rfl

/-- **Every stripped RET label passes `byte7OK`**: the RET namespace by the label grammar
(`Tile.Construction.Return.RetLabels.stripped_ret`), and three closed checks for the PRB climb
(`0`), the centre (`1`) and the seed link (`289`). -/
theorem byte7_stripped (c : Tile.Construction.Return.Generated.Label) : byte7OK (stripped c) =
    true := by
  by_cases h0 : c.val = 0
  · have hc : c = (⟨0, by decide⟩ : Tile.Construction.Return.Generated.Label) := Fin.ext h0
    rw [hc]
    decide +kernel
  by_cases h1 : c.val = 1
  · have hc : c = (⟨1, by decide⟩ : Tile.Construction.Return.Generated.Label) := Fin.ext h1
    rw [hc]
    decide +kernel
  by_cases h289 : c.val = 289
  · have hc : c = (⟨289, by decide⟩ : Tile.Construction.Return.Generated.Label) := Fin.ext h289
    rw [hc]
    decide +kernel
  exact byte7_retNs (Tile.Construction.Return.RetLabels.stripped_ret c h0 h1 h289)

theorem in_row {i : ℕ} {p : Direction 3} (hp : predOf i = some p) :
    ∃ c, inventoryTileAt i p = some c ∧ byte7OK (stripped c) = true := by
  have hi := Tile.Construction.Return.RetContact.predOf_face hp
  cases hc : inventoryTileAt i p with
  | none => rw [hc] at hi; cases hi
  | some c => exact ⟨c, rfl, byte7_stripped c⟩

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory
attribute [local irreducible] Tile.Construction.Return.RetContact.retCheck

/-- A label with an admissible byte `7` keeps it under a suffix and a frame. -/
theorem not_port_of_byte7 (j : Fin 4) (a t : String) (ha : byte7OK a = true) :
    ¬ Tile.Construction.Seed.RootedNative.portP (Tile.Construction.Frames.Frozen.label j
        (a ++ t)) := by
  rintro ⟨k, hk⟩
  have h := Tile.Construction.Seed.RootedNative.port_char k
  rw [← hk] at h
  have h7 := Tile.Construction.Seed.RootedNative.char7_of_label j _ h
  unfold byte7OK at ha
  cases hx : a.toList[7]? with
  | none => rw [hx] at ha; cases ha
  | some c =>
    rw [hx] at ha
    have hlt : 7 < a.toList.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hx
      cases hx
    rw [String.toList_append, List.getElem?_append_left hlt, hx] at h7
    cases h7
    exact absurd ha (by decide)

/-! ## 2. The sources -/

/-- A RACE55 serial role (not the fork). -/
def Serial (r : Role) : Prop := ∀ p, r ≠ .fork p

/-- The input face of a RACE55 serial role, before the frame. -/
def din : Role → Direction 3
  | .fork _ => Tile.Construction.Race.Race55Source.zm
  | .apex _ k => aIn k
  | .claim => Tile.Construction.Race.Race55Source.ym
  | .start k => sIn k
  | .ain0 => Tile.Construction.Race.Race55Source.xp

/-- The block sources. -/
inductive Src where
  | race (j s : Fin 4) (r : Role) (hr : Serial r) (hmem : raceTile j s r ∈ starInventory.stock)
  | ret (j s : Fin 4) (i : ℕ) (p : Direction 3) (hp : predOf i = some p)
      (hmem : fN j s (inventoryTileAt i) ∈ starInventory.stock)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .race j s r _ _ => raceTile j s r
  | .ret j s i _ _ _ => fN j s (inventoryTileAt i)

/-- The designated input face of a source. -/
def input : Src → Direction 3
  | .race j s r _ _ => theta j s (din r)
  | .ret j s _ p _ _ => rotD j s p

theorem tileRaw_race (j s : Fin 4) (r : Role) (hr : Serial r)
    (hmem : raceTile j s r ∈ starInventory.stock) : tileRaw (.race j s r hr hmem) =
        raceTile j s r :=
  rfl

theorem tileRaw_ret (j s : Fin 4) (i : ℕ) (p : Direction 3) (hp : predOf i = some p)
    (hmem : fN j s (inventoryTileAt i) ∈ starInventory.stock) :
    tileRaw (.ret j s i p hp hmem) = fN j s (inventoryTileAt i) := rfl

theorem input_race (j s : Fin 4) (r : Role) (hr : Serial r)
    (hmem : raceTile j s r ∈ starInventory.stock) :
    input (.race j s r hr hmem) = theta j s (din r) := rfl

theorem input_ret (j s : Fin 4) (i : ℕ) (p : Direction 3) (hp : predOf i = some p)
    (hmem : fN j s (inventoryTileAt i) ∈ starInventory.stock) :
    input (.ret j s i p hp hmem) = rotD j s p := rfl

/-! ## 3. Inputs: nonblank, never a port face -/

/-- The input port of a serial role. -/
theorem din_port (r : Role) (hr : Serial r) : ∃ b, nativeTile r (din r) = some b := by
  cases r with
  | fork p => exact absurd rfl (hr p)
  | apex p k => exact ⟨_, (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mpr
      (.apexIn p k)⟩
  | claim => exact ⟨_, (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mpr .claimIn⟩
  | start k => exact ⟨_, (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mpr
      (.startIn k)⟩
  | ain0 => exact ⟨_, (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mpr .ainIn⟩

theorem din_ne_zp (r : Role) (hr : Serial r) : din r ≠ Tile.Construction.Race.Race55Source.zp := by
  cases r with
  | fork p => exact absurd rfl (hr p)
  | apex p k =>
    simp only [din, aIn]
    split_ifs <;> decide
  | claim => decide
  | start k =>
    simp only [din, sIn]
    split_ifs <;> decide
  | ain0 => decide

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .race j s r hr _ => by
      rw [tileRaw_race, input_race, Tile.Construction.Race.Labels.raceTile_theta]
      obtain ⟨b, hb⟩ := din_port r hr
      rw [hb]; rfl
  | .ret j s i p hp _ => by
      rw [tileRaw_ret, input_ret, Tile.Construction.Return.RetNativeJ.fN_face]
      obtain ⟨c, hc, -⟩ := in_row hp
      rw [hc]; rfl

theorem hinOK : ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s)
  | .race j s r hr _ => by
      rintro ⟨hz, -⟩
      rw [input_race] at hz
      have hz' : theta j s (din r) = theta j s Tile.Construction.Race.Race55Source.zp := by
        rw [hz, Tile.Construction.Race.Labels.theta_zp]; rfl
      exact din_ne_zp r hr (Tile.Construction.Race.Labels.theta_injective j s hz')
  | .ret j s i p hp _ => by
      rintro ⟨hz, l, hl, hport⟩
      rw [← hz, tileRaw_ret, input_ret, Tile.Construction.Return.RetNativeJ.fN_face] at hl
      obtain ⟨c, hc, h7⟩ := in_row hp
      rw [hc, Option.map_some, Tile.Construction.Return.RetLabels.sideName_repairName] at hl
      cases hl
      exact not_port_of_byte7 j _ _ h7 hport

/-! ## 4. Every source tile is a nonblank U* tile -/

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .race _ _ _ _ hmem => hmem
  | .ret _ _ _ _ _ hmem => hmem

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨star_mem s, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of a source. -/
def tile (s : Src) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
    ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## 5. The cone cases -/

/-- The child outside the block: the side gate of side `s`, outer frame `j`, on its input. -/
def GateChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ j s : Fin 4, u = Tile.Construction.Frames.FrozenBgateSides.key s j ∧ e.opposite =
      Tile.Construction.Frames.FrozenBgateSides.inputDir s j

/-- The `ConeLaw` clause of one source, with the side-gate child. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨ GateChild u e

theorem serial_apex (p : Bool) (k : Fin 55) : Serial (.apex p k) := fun _ h => by cases h
theorem serial_claim : Serial .claim := fun _ h => by cases h
theorem serial_start (k : Fin 92) : Serial (.start k) := fun _ h => by cases h
theorem serial_ain0 : Serial .ain0 := fun _ h => by cases h

/-- A RACE55 serial child. -/
theorem race_child {u : PhysicalTile 3 String} {e : Direction 3} (j s : Fin 4) (r : Role)
    (hr : Serial r) (hu : u ∈ starInventory.stock) (hx : u = raceTile j s r)
    (hd : e.opposite = theta j s (din r)) :
    ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
  subst hx
  exact ⟨.race j s r hr hu, rfl, hd⟩

/-- A RET child. -/
theorem ret_child {u : PhysicalTile 3 String} {e : Direction 3} (j s : Fin 4) (k : ℕ)
    (q : Direction 3) (hq : predOf k = some q) (hu : u ∈ starInventory.stock)
    (hx : u = fN j s (inventoryTileAt k)) (hd : e.opposite = rotD j s q) :
    ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
  subst hx
  exact ⟨.ret j s k q hq hu, rfl, hd⟩

/-- The assigned input of RET row `150` (AIN1) is `xp`. -/
theorem predOf_150 : predOf 150 = some Tile.Construction.Return.Generated.xp := by
  have hk : 150 < 305 := by omega
  have h150 : Tile.Construction.Return.RetContact.predList.getD 150 6 = 1 := by
    rw [Tile.Construction.Return.RetContact.predList_getD_of_lt 150 hk]
    exact Tile.Construction.Return.RetContact.propagate_preserves 150 1
      (by omega) 400 Tile.Construction.Return.RetContact.start (by rfl)
  change Tile.Construction.Return.RetContact.dirOf
      (Tile.Construction.Return.RetContact.predList.getD 150 6) =
    some Tile.Construction.Return.Generated.xp
  rw [h150]
  rfl

set_option linter.constructorNameAsVariable false in
/-- RACE55 serial roles: each successor is a RACE55 serial source on its input; AIN0's
successor is RET row `150` on `θ(xp)`. -/
theorem race_case_inner (j s : Fin 4) (r : Role) (hr : Serial r)
    (hmem : raceTile j s r ∈ starInventory.stock) (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.race j s r hr hmem)) u e) :
    e = input (.race j s r hr hmem) ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
  rw [tileRaw_race] at hpos
  rw [input_race]
  cases r with
  | fork p => exact absurd rfl (hr p)
  | apex p k =>
    obtain ⟨k, hk⟩ := k
    by_cases hk1 : k + 1 < 55
    · rcases Tile.Construction.Race.Contact.apex_positive_contact j s p k hk1 u e hu hpos with
        ⟨h, -⟩ | ⟨hx, hd⟩
      · exact Or.inl h
      · exact Or.inr (race_child j s _ (serial_apex p _) hu hx hd)
    · have h54 : k = 54 := by omega
      subst h54
      rcases Tile.Construction.Race.Contact.apex54_positive_contact j s p u e hu hpos with
        ⟨h, -⟩ | ⟨hx, hd⟩
      · exact Or.inl h
      · exact Or.inr (race_child j s _ serial_claim hu hx hd)
  | claim =>
    rcases Tile.Construction.Race.Contact.claim_positive_contact j s u e hu hpos with
        ⟨h, -⟩ | ⟨hx, hd⟩
    · exact Or.inl h
    · exact Or.inr (race_child j s _ (serial_start _) hu hx hd)
  | start k =>
    obtain ⟨k, hk⟩ := k
    by_cases hk1 : k < 91
    · rcases Tile.Construction.Race.Contact.start_positive_contact j s k hk1 u e hu hpos with
        ⟨h, -⟩ | ⟨hx, hd⟩
      · exact Or.inl h
      · exact Or.inr (race_child j s _ (serial_start _) hu hx hd)
    · have h91 : k = 91 := by omega
      subst h91
      rcases Tile.Construction.Race.Contact.start91_positive_contact j s u e hu hpos with
        ⟨h, -⟩ | ⟨hx, hd⟩
      · exact Or.inl h
      · exact Or.inr (race_child j s _ serial_ain0 hu hx hd)
  | ain0 =>
    rcases Tile.Construction.Race.Contact.ain0_positive_contact j s u e hu hpos with
        ⟨h, -⟩ | ⟨hx, hd⟩
    · exact Or.inl h
    · refine Or.inr (ret_child j s 150 _ predOf_150 hu hx ?_)
      rw [hd, Tile.Construction.Race.RetFibre.rotD_eq_theta]
      rfl

/-- RET rows: the successors are assigned RET rows, RACE55 AIN0 and the side gate. -/
theorem ret_case (j s : Fin 4) (i : ℕ) (p : Direction 3) (hp : predOf i = some p)
    (hmem : fN j s (inventoryTileAt i) ∈ starInventory.stock) : Case (.ret j s i p hp hmem) := by
  intro u e hu hpos
  rw [tileRaw_ret] at hpos
  rw [input_ret]
  rcases Tile.Construction.Return.RetContact.ret_contact
      Tile.Construction.Return.RetContactRun.retCheck_true i p hp j s u e hu hpos with
    ⟨h, -⟩ | ⟨k, q, hq, hx, hd⟩ | ⟨hx, hd⟩ | ⟨hx, hd⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (ret_child j s k q hq hu hx hd))
  · exact Or.inr (Or.inl (race_child j s _ serial_ain0 hu hx hd))
  · exact Or.inr (Or.inr ⟨j, s, hx, hd⟩)

end Tile.Construction.Orientation.RaceRet

#print axioms Tile.Construction.Orientation.RaceRet.in_row
#print axioms Tile.Construction.Orientation.RaceRet.hin
#print axioms Tile.Construction.Orientation.RaceRet.hinOK
#print axioms Tile.Construction.Orientation.RaceRet.tile_mem
#print axioms Tile.Construction.Orientation.RaceRet.race_case_inner
#print axioms Tile.Construction.Orientation.RaceRet.ret_case

-- Omit this namespace only from Lean 4.33's optional theorem-suggestion index;
-- its exporter exceeds the default recursion depth. All proof terms remain checked.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "RaceRet"
