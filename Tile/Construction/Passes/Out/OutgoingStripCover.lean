/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Out.OutgoingStationChain
import Tile.Construction.Passes.Out.OutgoingParentCover

/-!
# The ordinary outgoing strip cover, from same-pass writers

For an actual outgoing stage entry whose raw parent is an ordinary completed handoff gate, every
strip need other than the parent is covered by `Recipe.outgoing` as soon as some actual
registration, not later than the gate, of the gate's own run context and frame sits at the need's
site.

* `strip_cases`: the literal classification of a strip need (read / exit per column, cap, stop,
  parent);
* `ordinary_cover`: the recipe from such a writer, with the gate as auxiliary;
* `StripWriters`: the per-gate geometric obligation (every non-parent need of the handoff target's
  strip has a same-context same-frame actual earlier writer);
* `ordinary_entry_cover`: an actual entry with an ordinary parent whose gate satisfies
  `StripWriters` has every strip need covered (the parent need by
  `Tile.Construction.Passes.Out.OutgoingParentCover.outgoing_parent_branch`).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingStripCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The literal shape of a strip need. -/
theorem strip_cases (word : WordVersion) (frame : NativeFrame) {need : Need}
    (member : need ∈ strip word frame) :
    (∃ column : Fin word.bits.length,
      need = ⟨.read column.val (word.bits.get column),
        frame.place (Position.translate (columnOrigin word.bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard (word.bits.get column)))⟩ ∨
      need = ⟨.exit column.val (decide (column.val+1 = word.bits.length)),
        frame.place (Position.translate (columnOrigin word.bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
              (column.val+1 = word.bits.length))))⟩) ∨
    need = ⟨.cap, frame.place (Position.translate
      (columnOrigin word.bits.length (word.bits.length-1)) (pos 31 1 1))⟩ ∨
    need = ⟨.stop, frame.place (pos (-1) 8 4)⟩ ∨
    need = ⟨.parent, frame.place (pos (-1) 1 0)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    exact Or.inl ⟨column, atColumn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Ordinary recipe.** An actual earlier registration of the gate's run context and frame at
the need's site, with the actual completed gate as auxiliary. -/
theorem ordinary_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (gate : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing gate)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame))
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c) (writer : Occurrence)
    (hw : (prevOf T c hc a ha).source = .outgoing writer)
    (sameContext : writer.source.context = gate.source.context)
        (sameFrame : writer.frame = gate.frame)
    (need : Need) (site : writer.position = need.position) :
    Nonempty (SourceCover (prevOf T c hc) (.outgoing context frame) need) := by
  refine ⟨{
    recipe := .outgoing context frame need gate writer target last sameContext sameFrame site
    writer := ?_
    auxiliary := ?_ }⟩
  · intro source equal
    have same : (AuthSource.outgoing writer : AuthSource code hcode hseed) = source :=
      Option.some.inj equal
    exact ⟨a, ha, hw.trans same⟩
  · intro source member
    simp only [Recipe.auxiliary, List.mem_singleton] at member
    subst source
    exact ⟨p, hp, registered⟩

/-- The per-gate geometric obligation, stated on the tower below `N`. -/
def StripWriters {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N) (gate : Occurrence)
    (context : RunContext) (frame : NativeFrame) : Prop :=
  ∀ need ∈ strip context.word frame, need.kind ≠ .parent →
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (writer : Occurrence),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing writer ∧
      writer.source.context = gate.source.context ∧ writer.frame = gate.frame ∧
      writer.position = need.position

/-- **Ordinary entry cover.** -/
theorem ordinary_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Occurrence) (hreg : reg.source = .outgoing after) (entry : IsEntry reg.source)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (gate : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing gate)
    (target : gate.source.handoff gate.frame = some (.outgoing after.source.context after.frame))
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (writers : StripWriters T p (hc ▸ hp) gate after.source.context after.frame)
    (i : Fin (needs hcode hseed (.outgoing after.source.context after.frame)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.outgoing after.source.context after.frame)
      ((needs hcode hseed (.outgoing after.source.context after.frame)).get i)) := by
  by_cases parent : ((needs hcode hseed (.outgoing after.source.context after.frame)).get i).kind =
      .parent
  · exact Tile.Construction.Passes.Out.OutgoingParentCover.outgoing_parent_branch (prevOf T c hc)
      reg hedge after hreg
      entry i parent
  · have member : (needs hcode hseed (.outgoing after.source.context after.frame)).get i ∈
        strip after.source.context.word after.frame := by
      have h := List.get_mem (needs hcode hseed (.outgoing after.source.context after.frame)) i
      simpa only [needs] using h
    obtain ⟨a, ha, writer, hw, sameContext, sameFrame, site⟩ := writers _ member parent
    exact ordinary_cover T c hc p hp gate registered _ _ target last a (lt_of_le_of_lt ha hp) writer
      hw sameContext sameFrame _ site

#print axioms strip_cases
#print axioms ordinary_cover
#print axioms ordinary_entry_cover

end Tile.Construction.Passes.Out.OutgoingStripCover
