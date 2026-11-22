/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.PrefixeTypedOff
public import Tile.Construction.Prefix.Lo3PrefixEven

@[expose] public section


/-!
# The non-station components of typed Q6E spell no label under a fine odd head

Besides the even station, the typed Q6E source `Tile.Construction.Prefix.Lo3PrefixEven.sourceBase`
has three components, each with its own typed generator:

* the retained even seal (`sealFamily`, spelled by `sealSpell`: the private namespace
  `c43-r1-Q6SEAL-even[`, the even reset entry, the direct even return, and one PROBE launch);
* the PROBE stations with the side-zero terminal fork
  (`Tile.Construction.FrameZero.Probe.stationFamily`:
  `Tile.Construction.Prefix.ProbeReader.labelSpell`, possibly followed by `#side0`);
* the PROBE reset roles (`Tile.Construction.FrameZero.Probe.resetFamily`:
  `Tile.Construction.Prefix.ProbeResetLN.spell`).

PROBE labels carry both parities, so parity does not separate them from the odd Q6SER heads;
the state-name root does: every PROBE state name begins with `P` (`PROBE6.`), every fine odd
head spells `Q6SER.` at that place (`probe_name_stem`, `probe_label_off`).

Structural: one case per constructor of the three label grammars.  No stock is inspected.
No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.PrefixeTypedOff
open Tile.Construction.Passes.Lift.SpellChars (nameChars sourceName_eq)
open Tile.Construction.Prefix.ProbeState
open Tile.Construction.Prefix.ProbeReader

/-! ## 1. PROBE labels -/

theorem nameChars_cons (s : State) : ∃ r : List Char, nameChars s = 'P' :: r := by
  cases s <;> exact ⟨_, rfl⟩

theorem ofList_P (r : List Char) : String.ofList ('P' :: r) = "P" ++ String.ofList r := by
  have h1 : ("P" : String) = String.ofList ['P'] := by kernel_rfl
  rewrite [h1, ← String.ofList_append]
  rfl

/-- **Every PROBE state name begins with `P`.** -/
theorem probe_name_stem (s : State) : ∃ r : String, sourceName s = "P" ++ r := by
  obtain ⟨r, hr⟩ := nameChars_cons s
  exact ⟨String.ofList r, by rw [sourceName_eq, hr, ofList_P]⟩

/-- Unfold the PROBE spelling, substitute the state-name root, fold the literal stem, peel. -/
macro "probe_tac" hr:ident : tactic =>
  `(tactic| (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
      paritySpell, guidePortSpell, resetKeySpell]
             try simp only [$hr:ident, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
               String.reduceAppend]
             off_tac))

/-- The same for a spelling without a state name. -/
macro "probe_tac0" : tactic =>
  `(tactic| (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
      paritySpell, guidePortSpell, resetKeySpell]
             try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
               String.reduceAppend]
             off_tac))

/-- **Every typed PROBE label is spelled outside the fine odd Q6SER namespace**, at both
parities. -/
theorem probe_label_off (l : Label) : Off (labelSpell l) := by
  cases l with
  | north g =>
    cases g with
    | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
      obtain ⟨r, hr⟩ := probe_name_stem s
      cases p <;> probe_tac hr
    | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
      | returnPath tr e | bridge tr e o =>
      obtain ⟨p, c, rb, wb, n⟩ := tr
      obtain ⟨r, hr⟩ := probe_name_stem c
      cases p <;> probe_tac hr
  | guide p s port =>
    obtain ⟨r, hr⟩ := probe_name_stem s
    cases p <;> cases port <;> probe_tac hr
  | resetStart p key =>
    cases key with
    | continueKey => cases p <;> probe_tac0
    | terminalKey => cases p <;> probe_tac0
    | dormant s =>
      obtain ⟨r, hr⟩ := probe_name_stem s
      cases p <;> probe_tac hr

/-! ## 2. The PROBE stations with the side-zero fork repair -/

/-- A face of a repaired tile is a face of the tile, or its `yp` face tagged `#side0`. -/
theorem repair_face (t : PhysicalTile 3 String) (d : Direction 3) (ℓ : String)
    (h : Tile.Construction.FrameZero.Probe.repair t d = some ℓ) :
    t d = some ℓ ∨ ∃ ℓ0, t Tile.Checker.TreeStock.yp = some ℓ0 ∧ ℓ = ℓ0 ++ "#side0" := by
  unfold Tile.Construction.FrameZero.Probe.repair at h
  split_ifs at h
  · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
    split_ifs at h
    · obtain ⟨ℓ0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨ℓ0, h0, rfl⟩
    · exact Or.inl h
  · exact Or.inl h

/-- **The repaired PROBE station stock is outside the fine odd namespace.** -/
theorem station_off (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : Off ℓ := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (physicalSpell (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i)) d = some ℓ at h
  generalize Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i = a at h
  rcases repair_face _ _ _ h with h' | ⟨ℓ0, h', rfl⟩
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact probe_label_off l
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact (probe_label_off l).append _

/-! ## 3. The PROBE reset roles -/

/-- Unfold a reset spelling, evaluate the parity, fold and peel. -/
macro "reset_tac" : tactic =>
  `(tactic| (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
      Tile.Construction.Prefix.ProbeResetLN.phaseStem,
      paritySpell]
             try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
               String.reduceAppend]
             off_tac))

/-- **Every PROBE reset port is spelled outside the fine odd namespace.** -/
theorem reset_port_off (p : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Off (Tile.Construction.Prefix.ProbeResetLN.spell p) := by
  cases p with
  | edge p ph i => cases p <;> cases ph <;> reset_tac
  | continueIn p => cases p <;> reset_tac
  | terminalIn p => cases p <;> reset_tac
  | tailFork p => cases p <;> reset_tac
  | lower p first => cases p <;> cases first <;> reset_tac
  | westIn p => cases p <;> reset_tac
  | arrive p => cases p <;> reset_tac
  | upper p => cases p <;> reset_tac
  | launch p => exact probe_label_off (.north (.lo (!p) .head 3))
  | r2 =>
    show Off "c43-r1-r2-port[]"
    off_lit

/-- **The retained PROBE reset stock is outside the fine odd namespace.** -/
theorem reset_off (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : Off ℓ := by
  obtain ⟨r, -, rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp ht
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r d).map
      Tile.Construction.Prefix.ProbeResetLN.spell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact reset_port_off p

/-! ## 4. The retained even seal -/

/-- **Every even seal port is spelled outside the fine odd namespace.** -/
theorem seal_port_off (p : Tile.Construction.Prefix.SealLN.Port) :
    Off (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) := by
  cases p with
  | edge ph i =>
    show Off ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++ toString i ++ "]]")
    off_tac
  | forkIn =>
    show Off "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[fork-in]]"
    off_lit
  | continuePort =>
    show Off "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[continue]]"
    off_lit
  | stopPort =>
    show Off "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[stop]]"
    off_lit
  | originalReset =>
    show Off "c43-r1-reset-start[e,Q6SER-complete]"
    off_lit
  | directReturn =>
    show Off "c43-r1-Q6SER-direct-return-even[to-q0]"
    off_lit
  | launch => exact probe_label_off (.north (.lo true .head 3))

/-- **The retained even seal stock is outside the fine odd namespace.** -/
theorem seal_off (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock) (d : Direction 3)
        (ℓ : String)
    (h : t d = some ℓ) : Off ℓ := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r d).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact seal_port_off p

end Tile.Construction.Prefix.PrefixeTypedProbe

#print axioms Tile.Construction.Prefix.PrefixeTypedProbe.probe_label_off
#print axioms Tile.Construction.Prefix.PrefixeTypedProbe.station_off
#print axioms Tile.Construction.Prefix.PrefixeTypedProbe.reset_off
#print axioms Tile.Construction.Prefix.PrefixeTypedProbe.seal_off
