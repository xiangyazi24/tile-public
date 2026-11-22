/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.Lo3PrefixEven

@[expose] public section


/-!
# Every-face exclusion of the even HEAD LN0 query from the extra Q6E sources

Source pin: `8378e6d1f28c0c328a8b194865de5360be54059c`.

The queried spelling is constructed from the semantic Q6SER reader grammar.
The seal component is the retained source seal, the station component includes
its actual side-zero terminal-fork repair, and the reset component includes only
its actual retained source roles. No numeric Q6EvenString object is used.

The namespace proof observes fixed literal characters. In the only overlapping
north-LN syntax, parity distinguishes odd labels and the first character of the
semantic state name distinguishes even PROBE6 from Q6SER. The same observations
survive an arbitrary appended suffix, so they also cover the side-zero repair
without deciding which source roles satisfy its terminal-fork predicate.

It introduces
no decision-tactic proof, axiom, admitted goal, stock scan, or catalogue scan.
Its only stock eliminator is the existing generic `Family.mem_stock` theorem,
whose source proof is `simp [stock]`. It does not reuse the odd-only
`Tile.Construction.Prefix.ProbeLN.probe_label_ne_ln` or its private computational literal
proofs. Imported source definitions retain their original proof dependencies:
for example `Tile.Construction.Prefix.ProbeState.emptyStart` contains a checked decision
proof, and the source path constructors contain checked index-bound proofs.
Importing those modules is not a claim that their complete dependency graph is
free of computation. Neither station paths nor the retained seal/reset paths
are unfolded here; only their physical spelling maps are exposed.
-/

set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadExtras

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling

/-- The source-primary even HEAD first-reader wire. -/
def q : String := labelSpell (.north (.ln false .head 0))

/-- For an odd PROBE LN label, the parity character already separates the query.
For an even one, constructor elimination exposes the fixed `P` in PROBE6;
no legal-prefix values or finite state catalogue are enumerated. -/
private theorem probe_ln_append_ne_q (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (i : Fin 2) (tail : String) :
    Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.ln p s i)) ++ tail ≠ q := by
  cases p with
  | false =>
      cases s <;> intro he
      all_goals
        have hc := congrArg (fun a : String => a.toList[34]?) he
        dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.northPortSpell,
          Tile.Construction.Prefix.ProbeReader.northBase,
          Tile.Construction.Prefix.ProbeReader.stateSpell,
          Tile.Construction.Prefix.ProbeReader.paritySpell,
          Tile.Construction.Prefix.ProbeState.sourceName,
          labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
          Tile.Construction.Prefix.State.sourceName] at hc
        simpa [String.toList_append] using hc
  | true =>
      intro he
      have hc := congrArg (fun a : String => a.toList[29]?) he
      dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase,
        Tile.Construction.Prefix.ProbeReader.stateSpell,
        Tile.Construction.Prefix.ProbeReader.paritySpell,
        labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
        Tile.Construction.Prefix.State.sourceName] at hc
      simpa [String.toList_append] using hc

/-- Every PROBE north constructor has a source-prefix witness separating it
from the query, even after an arbitrary suffix has been appended. -/
private theorem probe_north_append_ne_q (n : Tile.Construction.Prefix.ProbeReader.NorthPort)
    (tail : String) :
    Tile.Construction.Prefix.ProbeReader.labelSpell (.north n) ++ tail ≠ q := by
  cases n with
  | ln p s i => exact probe_ln_append_ne_q p s i tail
  | lo p s level =>
      intro he
      have hc := congrArg (fun a : String => a.toList[27]?) he
      dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc
  | bridge tr number outgoing =>
      intro he
      have hc := congrArg (fun a : String => a.toList[22]?) he
      dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc
  | _ =>
      intro he
      have hc := congrArg (fun a : String => a.toList[26]?) he
      dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- The appended form is needed for the actual side-zero repair. -/
theorem probe_label_append_ne_q (l : Tile.Construction.Prefix.ProbeReader.Label)
    (tail : String) : Tile.Construction.Prefix.ProbeReader.labelSpell l ++ tail ≠ q := by
  cases l with
  | north n => exact probe_north_append_ne_q n tail
  | guide p s port =>
      cases port <;> intro he
      all_goals
        have hc := congrArg (fun a : String => a.toList[7]?) he
        dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.guidePortSpell,
          labelSpell, northPortSpell, northBase] at hc
        simpa [String.toList_append] using hc
  | resetStart p key =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- Every unrepaired semantic PROBE label excludes even HEAD LN0. -/
theorem probe_label_ne_q (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Tile.Construction.Prefix.ProbeReader.labelSpell l ≠ q := by
  simpa using probe_label_append_ne_q l ""

private theorem probe_physical_no_q
    (a : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeReader.physicalSpell a e ≠ some q := by
  intro hf
  change (a e).map Tile.Construction.Prefix.ProbeReader.labelSpell = some q at hf
  obtain ⟨l, _, hl⟩ := Option.map_eq_some_iff.mp hf
  exact probe_label_ne_q l hl

private theorem probe_physical_append_no_q
    (a : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label)
    (e : Direction 3) (tail : String) :
    (Tile.Construction.Prefix.ProbeReader.physicalSpell a e).map (· ++ tail) ≠ some q := by
  intro hf
  obtain ⟨s, hs, hq⟩ := Option.map_eq_some_iff.mp hf
  change (a e).map Tile.Construction.Prefix.ProbeReader.labelSpell = some s at hs
  obtain ⟨l, _, hl⟩ := Option.map_eq_some_iff.mp hs
  exact probe_label_append_ne_q l tail
    ((congrArg (fun text : String => text ++ tail) hl).trans hq)

/-- The actual repair keeps the original labels or appends the side-zero suffix;
its Boolean role selector need not be evaluated. -/
private theorem probe_repair_no_q
    (a : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label) (e : Direction 3) :
    Tile.Construction.FrameZero.Probe.repair (Tile.Construction.Prefix.ProbeReader.physicalSpell a)
        e ≠
      some q := by
  intro hf
  unfold Tile.Construction.FrameZero.Probe.repair at hf
  split_ifs at hf
  · unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork at hf
    split_ifs at hf
    · exact probe_physical_append_no_q a yp "#side0" hf
    · exact probe_physical_no_q a e hf
  · exact probe_physical_no_q a e hf

/-- All faces of the actual repaired PROBE station source exclude the query. -/
theorem probe_station_no_q (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) (e : Direction 3) :
    t e ≠ some q := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (Tile.Construction.Prefix.ProbeReader.physicalSpell
      (Tile.Construction.Prefix.ProbeFamily.stationTile i)) e ≠ some q
  exact probe_repair_no_q (Tile.Construction.Prefix.ProbeFamily.stationTile i) e

/-- Every source seal port is private seal/reset syntax or a PROBE launch. -/
theorem seal_spell_ne_q (p : Tile.Construction.Prefix.SealLN.Port) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p ≠ q := by
  cases p with
  | launch => exact probe_label_ne_q (.north (.lo true .head 3))
  | _ =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell,
        Tile.Construction.Prefix.Stitch.resetEntry, Tile.Construction.Prefix.Stitch.returnExit,
        q, labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- All faces of the retained actual Q6E source seal exclude the query. -/
theorem seal_no_q (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock) (e : Direction 3) :
    t e ≠ some q := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  intro hf
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r e).map
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell = some q at hf
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hf
  exact seal_spell_ne_q p hp

/-- Reset grammar exclusion is independent of the retained-role selector. -/
theorem reset_spell_ne_q (p : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Tile.Construction.Prefix.ProbeResetLN.spell p ≠ q := by
  cases p with
  | launch parity => exact probe_label_ne_q (.north (.lo (!parity) .head 3))
  | _ =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
        q, labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- All faces of the actual retained PROBE reset source exclude the query. -/
theorem probe_reset_no_q (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) (e : Direction 3) :
    t e ≠ some q := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  intro hf
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r.1 e).map
    Tile.Construction.Prefix.ProbeResetLN.spell = some q at hf
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hf
  exact reset_spell_ne_q p hp

end Tile.Construction.Head.EvenHeadExtras
