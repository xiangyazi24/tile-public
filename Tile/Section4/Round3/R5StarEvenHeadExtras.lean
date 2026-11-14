/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5Q6Lo3Q6EStructural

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
`Q6StructuralProbeLN.probe_label_ne_ln` or its private computational literal
proofs. Imported source definitions retain their original proof dependencies:
for example `Q6StructuralProbeState.emptyStart` contains a checked decision
proof, and the source path constructors contain checked index-bound proofs.
Importing those modules is not a claim that their complete dependency graph is
free of computation. Neither station paths nor the retained seal/reset paths
are unfolded here; only their physical spelling maps are exposed.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarEvenHeadExtras

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralReader Q6StructuralSpelling

/-- The source-primary even HEAD first-reader wire. -/
def q : String := labelSpell (.north (.ln false .head 0))

/-- For an odd PROBE LN label, the parity character already separates the query.
For an even one, constructor elimination exposes the fixed `P` in PROBE6;
no legal-prefix values or finite state catalogue are enumerated. -/
private theorem probe_ln_append_ne_q (p : Bool)
    (s : Q6StructuralProbeState.State) (i : Fin 2) (tail : String) :
    Q6StructuralProbeReader.labelSpell (.north (.ln p s i)) ++ tail ≠ q := by
  cases p with
  | false =>
      cases s <;> intro he
      all_goals
        have hc := congrArg (fun a : String => a.toList[34]?) he
        dsimp only [q, Q6StructuralProbeReader.labelSpell,
          Q6StructuralProbeReader.northPortSpell,
          Q6StructuralProbeReader.northBase,
          Q6StructuralProbeReader.stateSpell,
          Q6StructuralProbeReader.paritySpell,
          Q6StructuralProbeState.sourceName,
          labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
          Q6StructuralState.sourceName] at hc
        simpa [String.toList_append] using hc
  | true =>
      intro he
      have hc := congrArg (fun a : String => a.toList[29]?) he
      dsimp only [q, Q6StructuralProbeReader.labelSpell,
        Q6StructuralProbeReader.northPortSpell,
        Q6StructuralProbeReader.northBase,
        Q6StructuralProbeReader.stateSpell,
        Q6StructuralProbeReader.paritySpell,
        labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
        Q6StructuralState.sourceName] at hc
      simpa [String.toList_append] using hc

/-- Every PROBE north constructor has a source-prefix witness separating it
from the query, even after an arbitrary suffix has been appended. -/
private theorem probe_north_append_ne_q (n : Q6StructuralProbeReader.NorthPort)
    (tail : String) :
    Q6StructuralProbeReader.labelSpell (.north n) ++ tail ≠ q := by
  cases n with
  | ln p s i => exact probe_ln_append_ne_q p s i tail
  | lo p s level =>
      intro he
      have hc := congrArg (fun a : String => a.toList[27]?) he
      dsimp only [q, Q6StructuralProbeReader.labelSpell,
        Q6StructuralProbeReader.northPortSpell,
        Q6StructuralProbeReader.northBase,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc
  | bridge tr number outgoing =>
      intro he
      have hc := congrArg (fun a : String => a.toList[22]?) he
      dsimp only [q, Q6StructuralProbeReader.labelSpell,
        Q6StructuralProbeReader.northPortSpell,
        Q6StructuralProbeReader.northBase,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc
  | _ =>
      intro he
      have hc := congrArg (fun a : String => a.toList[26]?) he
      dsimp only [q, Q6StructuralProbeReader.labelSpell,
        Q6StructuralProbeReader.northPortSpell,
        Q6StructuralProbeReader.northBase,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- The appended form is needed for the actual side-zero repair. -/
theorem probe_label_append_ne_q (l : Q6StructuralProbeReader.Label)
    (tail : String) : Q6StructuralProbeReader.labelSpell l ++ tail ≠ q := by
  cases l with
  | north n => exact probe_north_append_ne_q n tail
  | guide p s port =>
      cases port <;> intro he
      all_goals
        have hc := congrArg (fun a : String => a.toList[7]?) he
        dsimp only [q, Q6StructuralProbeReader.labelSpell,
          Q6StructuralProbeReader.guidePortSpell,
          labelSpell, northPortSpell, northBase] at hc
        simpa [String.toList_append] using hc
  | resetStart p key =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [q, Q6StructuralProbeReader.labelSpell,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- Every unrepaired semantic PROBE label excludes even HEAD LN0. -/
theorem probe_label_ne_q (l : Q6StructuralProbeReader.Label) :
    Q6StructuralProbeReader.labelSpell l ≠ q := by
  simpa using probe_label_append_ne_q l ""

private theorem probe_physical_no_q
    (a : PhysicalTile 3 Q6StructuralProbeReader.Label) (e : Direction 3) :
    Q6StructuralProbeReader.physicalSpell a e ≠ some q := by
  intro hf
  change (a e).map Q6StructuralProbeReader.labelSpell = some q at hf
  obtain ⟨l, _, hl⟩ := Option.map_eq_some_iff.mp hf
  exact probe_label_ne_q l hl

private theorem probe_physical_append_no_q
    (a : PhysicalTile 3 Q6StructuralProbeReader.Label)
    (e : Direction 3) (tail : String) :
    (Q6StructuralProbeReader.physicalSpell a e).map (· ++ tail) ≠ some q := by
  intro hf
  obtain ⟨s, hs, hq⟩ := Option.map_eq_some_iff.mp hf
  change (a e).map Q6StructuralProbeReader.labelSpell = some s at hs
  obtain ⟨l, _, hl⟩ := Option.map_eq_some_iff.mp hs
  exact probe_label_append_ne_q l tail
    ((congrArg (fun text : String => text ++ tail) hl).trans hq)

/-- The actual repair keeps the original labels or appends the side-zero suffix;
its Boolean role selector need not be evaluated. -/
private theorem probe_repair_no_q
    (a : PhysicalTile 3 Q6StructuralProbeReader.Label) (e : Direction 3) :
    Z10BStructuralProbe.repair (Q6StructuralProbeReader.physicalSpell a) e ≠
      some q := by
  intro hf
  unfold Z10BStructuralProbe.repair at hf
  split_ifs at hf
  · unfold Q6InventoryRepair.sideZeroFork at hf
    split_ifs at hf
    · exact probe_physical_append_no_q a yp "#side0" hf
    · exact probe_physical_no_q a e hf
  · exact probe_physical_no_q a e hf

/-- All faces of the actual repaired PROBE station source exclude the query. -/
theorem probe_station_no_q (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralProbe.stationFamily.stock) (e : Direction 3) :
    t e ≠ some q := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  change Z10BStructuralProbe.repair
    (Q6StructuralProbeReader.physicalSpell
      (Q6StructuralProbeFamily.stationTile i)) e ≠ some q
  exact probe_repair_no_q (Q6StructuralProbeFamily.stationTile i) e

/-- Every source seal port is private seal/reset syntax or a PROBE launch. -/
theorem seal_spell_ne_q (p : Q6StructuralSealLN.Port) :
    R5Q6Lo3Q6EStructural.sealSpell p ≠ q := by
  cases p with
  | launch => exact probe_label_ne_q (.north (.lo true .head 3))
  | _ =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [R5Q6Lo3Q6EStructural.sealSpell,
        Q6StructuralStitch.resetEntry, Q6StructuralStitch.returnExit,
        q, labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- All faces of the retained actual Q6E source seal exclude the query. -/
theorem seal_no_q (t : PhysicalTile 3 String)
    (ht : t ∈ R5Q6Lo3Q6EStructural.sealFamily.stock) (e : Direction 3) :
    t e ≠ some q := by
  obtain ⟨r, rfl⟩ := Family.mem_stock.mp ht
  intro hf
  change (R5Q6Lo3Q6EStructural.sealTypedFaces r e).map
    R5Q6Lo3Q6EStructural.sealSpell = some q at hf
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hf
  exact seal_spell_ne_q p hp

/-- Reset grammar exclusion is independent of the retained-role selector. -/
theorem reset_spell_ne_q (p : Q6StructuralProbeResetLN.Port) :
    Q6StructuralProbeResetLN.spell p ≠ q := by
  cases p with
  | launch parity => exact probe_label_ne_q (.north (.lo (!parity) .head 3))
  | _ =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [Q6StructuralProbeResetLN.spell,
        q, labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- All faces of the actual retained PROBE reset source exclude the query. -/
theorem probe_reset_no_q (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralProbe.resetFamily.stock) (e : Direction 3) :
    t e ≠ some q := by
  obtain ⟨r, rfl⟩ := Family.mem_stock.mp ht
  intro hf
  change (Q6StructuralProbeResetLN.typedFaces r.1 e).map
    Q6StructuralProbeResetLN.spell = some q at hf
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hf
  exact reset_spell_ne_q p hp

end Tile.Section4.Round3.R5StarEvenHeadExtras
