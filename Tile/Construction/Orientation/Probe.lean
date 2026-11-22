/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.Cone
import Tile.Construction.Probe.Contact

/-!
# Orientation cone, PROBE block: the source roles and their cone cases

The PROBE block of the cone `Src` of `Tile.Construction.Orientation.Cone` (field `orientation`):
every typed PROBE station role (`Tile.Construction.Probe.StationFaces.TS`, both parities, all
countdown states, both read bits) and every retained non-guard PROBE reset role, in every installed
lane frame `j`.  Each role is given its certificate tile (`tile`: the installed tile `stile j a` /
`rtile j r`, a nonblank U* tile) and its designated input (`input`: `turn j (inF a)` / `turn j (rIn
r)`).

`Case s` is the `ConeLaw` clause of one source (the same shape as
`Tile.Construction.Orientation.OddCore.Case`).

* `reset_case`: every reset source satisfies `Case` (children: stations and resets of this block);
* `station_case`: every station source satisfies `Case`, or the contact is across the final
  fork's terminal reset port (`Tile.Construction.Probe.Contact.TerminalPort`, the RACE55 handoff
  whose receiver is the RACE apex head, outside this block);
* `seal_case`: every positive contact of a framed retained odd seal role
  (`Tile.Construction.Prefix.SealReceivers.frameRole`, a source of
  `Tile.Construction.Orientation.OddCore`) is on its input, with the CHAIN role named by its output
  wire (`Tile.Construction.Prefix.SealReceivers.ChainChild`), or with a station source of this block
  whose input is the opposite face.
* `hin`: every input face is nonblank.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.Probe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn)
open Tile.Construction.Prefix.ProbeReader (Label labelSpell)
open Tile.Construction.Probe.StationFaces (TS inF)
open Tile.Construction.Probe.ResetFaces (rIn)
open Tile.Construction.Probe.Receivers (stile rtile)
open Tile.Construction.Probe.Contact (StationChild ResetChild TerminalPort)
open Tile.Construction.Prefix.ProbeResetLN (Role)
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The PROBE sources: installed station roles and retained non-guard reset roles. -/
inductive Src where
  | station (j : Fin 4) (a : PhysicalTile 3 Label) (ha : a ∈ TS)
  | reset (j : Fin 4) (r : Role) (hk : Tile.Construction.FrameZero.Probe.keepReset r = true)
      (hg : r ≠ .guard)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .station j a _ => stile j a
  | .reset j r _ _ => rtile j r

/-- The designated input face of a source. -/
noncomputable def input : Src → Direction 3
  | .station j a _ => turn j (inF a)
  | .reset j r _ _ => turn j (rIn r)

theorem tileRaw_station (j : Fin 4) (a : PhysicalTile 3 Label) (ha : a ∈ TS) :
    tileRaw (.station j a ha) = stile j a := rfl

theorem tileRaw_reset (j : Fin 4) (r : Role) (hk : Tile.Construction.FrameZero.Probe.keepReset r =
    true)
    (hg : r ≠ .guard) : tileRaw (.reset j r hk hg) = rtile j r := rfl

theorem input_station (j : Fin 4) (a : PhysicalTile 3 Label) (ha : a ∈ TS) :
    input (.station j a ha) = turn j (inF a) := rfl

theorem input_reset (j : Fin 4) (r : Role) (hk : Tile.Construction.FrameZero.Probe.keepReset r =
    true)
    (hg : r ≠ .guard) : input (.reset j r hk hg) = turn j (rIn r) := rfl

/-! ## Inputs are nonblank -/

/-- A decoded input label is never the terminal reset port. -/
theorem nonterm_of_decoded {f : Direction 3} {l : Label} {x : PhysicalTile 3 Label}
    (hd : Tile.Construction.Probe.TailRouteProbeDecoder.D f l = some x) :
    Tile.Construction.Probe.StationChain.NonTerm l := by
  intro q h
  subst h
  exact Tile.Construction.Probe.StationFaces.rs_not_decoded (l := .resetStart q .terminalKey)
      trivial hd

theorem input_label : ∀ s : Src, ∃ L, tileRaw s (input s) = some L
  | .station j a ha => by
      obtain ⟨l, hl, hd⟩ := Tile.Construction.Probe.StationFaces.in_face ha
      exact ⟨_, Tile.Construction.Probe.Receivers.stile_face j a _ l hl (nonterm_of_decoded hd)⟩
  | .reset j r _ hg => by
      obtain ⟨g, hg'⟩ := Tile.Construction.Probe.ResetFaces.in_face r hg
      exact ⟨_, Tile.Construction.Probe.Receivers.rtile_face j r _ g hg'⟩

theorem hin (s : Src) : (tileRaw s (input s)).isSome = true := by
  obtain ⟨L, hL⟩ := input_label s
  rw [hL]; rfl

/-! ## Every source tile is a nonblank U* tile -/

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .station j _ ha => Tile.Construction.Probe.Receivers.stile_mem_star j ha
  | .reset j _ hk _ => Tile.Construction.Probe.Receivers.rtile_mem_star j hk

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨L, hL⟩ := input_label s
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨star_mem s, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hL⟩

/-- The certificate tile of a source. -/
noncomputable def tile (s : Src) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
    ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## The cone cases -/

/-- The `ConeLaw` clause of one source. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

theorem station_child {j : Fin 4} {u : PhysicalTile 3 String} {d : Direction 3}
    (h : StationChild j u d) : ∃ s' : Src, tileRaw s' = u ∧ d = input s' := by
  obtain ⟨a, ha, rfl, hd⟩ := h
  exact ⟨.station j a ha, rfl, hd.symm⟩

theorem reset_child {j : Fin 4} {u : PhysicalTile 3 String} {d : Direction 3}
    (h : ResetChild j u d) : ∃ s' : Src, tileRaw s' = u ∧ d = input s' := by
  obtain ⟨r, hk, hg, rfl, hd⟩ := h
  exact ⟨.reset j r hk hg, rfl, hd.symm⟩

/-- **Reset sources**: the cone clause, children in this block. -/
theorem reset_case (j : Fin 4) (r : Role) (hk : Tile.Construction.FrameZero.Probe.keepReset r =
    true)
    (hg : r ≠ .guard) : Case (.reset j r hk hg) := by
  intro u e hu hpos
  rcases Tile.Construction.Probe.Contact.reset_contact j r hk u e hu hpos with h | h | h
  · exact Or.inl h
  · exact Or.inr (station_child h)
  · exact Or.inr (reset_child h)

/-- **Station sources**: the cone clause, or the contact is across the terminal reset port of
the final decision fork (the RACE55 handoff). -/
theorem station_case (j : Fin 4) (a : PhysicalTile 3 Label) (ha : a ∈ TS)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.station j a ha)) u e) :
    (e = input (.station j a ha) ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      TerminalPort j a e := by
  rcases Tile.Construction.Probe.Contact.station_contact j ha u e hu hpos with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (station_child h))
  · exact Or.inl (Or.inr (reset_child h))
  · exact Or.inr h

/-- **The odd seal**: the third branch of the seal law lands in this block. -/
theorem seal_case (turn' : Fin 4) (r : Tile.Construction.Prefix.SealLN.Role)
    (u : PhysicalTile 3 String)
    (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Prefix.SealReceivers.frameRole turn' r) u e) :
    e = Tile.Construction.Family.OwnedFrame.turnJ turn'
        (Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInF r) ∨
      Tile.Construction.Prefix.SealReceivers.ChainChild turn' u e.opposite ∨
      ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
  rcases Tile.Construction.Probe.Contact.seal_positive_contact turn' r u e hu hpos with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (station_child h))

end Tile.Construction.Orientation.Probe

#print axioms Tile.Construction.Orientation.Probe.hin
#print axioms Tile.Construction.Orientation.Probe.tile_mem
#print axioms Tile.Construction.Orientation.Probe.reset_case
#print axioms Tile.Construction.Orientation.Probe.station_case
#print axioms Tile.Construction.Orientation.Probe.seal_case
