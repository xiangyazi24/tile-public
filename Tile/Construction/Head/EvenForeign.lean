/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.Heads
import Tile.Construction.Family.ProbeTailOwnForeign
import Tile.Construction.Family.OwnedSpecial
import Tile.Construction.Passes.Delay.DepositCatalogForeign

/-!
# Source-family exclusions for the even ordinary HEAD output

The seventeen ordinary foreign constructors use their existing source stem
grammars; only a mismatching character of each literal stem is inspected.
Q6D is excluded at the actual opposite face using its two-source cover and
frame injectivity. F, Q6E and Z10B remain separate source obligations.
-/
set_option autoImplicit false

namespace Tile.Construction.Head.EvenForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads
open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFrame
open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB
open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

def headLabel : String := outputLabel false

/-- A fixed character witness separates two finite namespace prefixes.
The arbitrary appended tails never enter the comparison. -/
private theorem mismatch_separates {p : String} {n : Nat} {c d : Char}
    (hp : p.toList[n]? = some c) (hh : headLabel.toList[n]? = some d)
    (hne : c ≠ d) : Sep p [headLabel] := by
  intro h hm
  have heq : h = headLabel := List.mem_singleton.mp hm
  subst h
  constructor
  · rintro ⟨tail, ht⟩
    have hc := Tile.Construction.Passes.Delay.DepositCatalogForeign.entry_append p.toList tail n c
        hp
    have hc' : headLabel.toList[n]? = some c := by simpa only [ht] using hc
    exact hne (Option.some.inj (hc'.symm.trans hh))
  · rintro ⟨tail, ht⟩
    have hd := Tile.Construction.Passes.Delay.DepositCatalogForeign.entry_append headLabel.toList
        tail n d hh
    have hd' : p.toList[n]? = some d := by simpa only [ht] using hd
    exact hne (Option.some.inj (hp.symm.trans hd'))

/-- Normalize the target once, before inspecting any source literal. -/
private theorem headLabel_literal :
    headLabel = "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]" := rfl

private theorem head_char0 : headLabel.toList[0]? = some 'c' := by
  rw [headLabel_literal] <;> rfl

private theorem head_char4 : headLabel.toList[4]? = some 'r' := by
  rw [headLabel_literal] <;> rfl

private theorem head_char7 : headLabel.toList[7]? = some 'n' := by
  rw [headLabel_literal] <;> rfl

private theorem head_char27 : headLabel.toList[27]? = some 'n' := by
  rw [headLabel_literal] <;> rfl

/-- Keep the target character explicit. Source-character inequality, rather
than a metavariable character produced by `rfl`, drives literal separation. -/
private theorem literal_mismatch {p : String} (n : Nat) (d : Char)
    (hh : headLabel.toList[n]? = some d)
    (hp : p.toList[n]? ≠ none) (hne : p.toList[n]? ≠ some d) :
    Sep p [headLabel] := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hp
  apply mismatch_separates hc hh
  intro he
  exact hne (hc.trans (congrArg some he))

/- Each alternative must close every generated goal. Equal characters or a
short source prefix fail locally and backtrack to the next position. Only
fixed namespace literals (including the named DRP LO head) are normalized. -/
macro "head_stem_sep" : tactic =>
  `(tactic| first
    | (apply literal_mismatch 0 'c' head_char0 <;>
        (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
    | (apply literal_mismatch 4 'r' head_char4 <;>
        (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
    | (apply literal_mismatch 7 'n' head_char7 <;>
        (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
    | (apply literal_mismatch 27 'n' head_char27 <;>
        (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done)))

theorem gate_sep : ∀ p ∈ gateStems, Sep p [headLabel] := by
  intro p hp
  simp only [gateStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> head_stem_sep

theorem gateSide_sep : ∀ p ∈ gateSideStems, Sep p [headLabel] := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · head_stem_sep
  · exact gate_sep p hp

theorem cbp_sep : ∀ p ∈ cbpStems, Sep p [headLabel] := by
  intro p hp
  simp only [cbpStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> head_stem_sep

theorem cdprime_sep : ∀ p ∈ cdprimeStems, Sep p [headLabel] := by
  intro p hp
  have heq : p = "c43-r1-RET:" := List.mem_singleton.mp hp
  subst p
  head_stem_sep

theorem fan_sep : ∀ p ∈ fanStems, Sep p [headLabel] := by
  intro p hp
  simp only [fanStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> head_stem_sep

theorem fup_sep : ∀ p ∈ fupStems, Sep p [headLabel] := by
  intro p hp
  have heq : p = "c43-r1-F" := List.mem_singleton.mp hp
  subst p
  head_stem_sep

theorem leg_sep : ∀ p ∈ legStems, Sep p [headLabel] := by
  intro p hp
  have heq : p = "c43-word-" := List.mem_singleton.mp hp
  subst p
  head_stem_sep

theorem originGate_sep : ∀ p ∈ originGateStems, Sep p [headLabel] := by
  intro p hp
  simp only [originGateStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> head_stem_sep

theorem originTag_sep : ∀ p ∈ originTagStems, Sep p [headLabel] := by
  intro p hp
  have heq : p = "WRITER_ORIGIN_E:" := List.mem_singleton.mp hp
  subst p
  head_stem_sep

theorem originSeal_sep : ∀ p ∈ originSealStems, Sep p [headLabel] := by
  intro p hp
  simp only [originSealStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> head_stem_sep

theorem stitch_sep : ∀ p ∈ stitchStems, Sep p [headLabel] := by
  intro p hp
  simp only [stitchStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> head_stem_sep

theorem stripped_sep : ∀ p ∈ strippedStems, Sep p [headLabel] := by
  intro p hp
  simp only [strippedStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> head_stem_sep

theorem ret_sep : ∀ p ∈ retStems, Sep p [headLabel] := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · head_stem_sep
  · rcases List.mem_cons.mp hp with rfl | hp
    · head_stem_sep
    · exact stripped_sep p hp

theorem seed_sep : ∀ p ∈ seedStems, Sep p [headLabel] := by
  intro p hp
  simp only [seedStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> head_stem_sep

theorem race_sep : ∀ p ∈ race55Stems, Sep p [headLabel] := by
  intro p hp
  simp only [race55Stems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    head_stem_sep

theorem drp_sep : ∀ p ∈ Tile.Construction.Family.ProbeTailOwnForeign.drpStems,
    Sep p [headLabel] := by
  intro p hp
  simp only [Tile.Construction.Family.ProbeTailOwnForeign.drpStems, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with rfl | rfl <;> head_stem_sep

theorem seam_sep : ∀ p ∈ seamStems, Sep p [headLabel] := by
  intro p hp
  simp only [seamStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> head_stem_sep

def ForeignFamily : Tile.Construction.Labels.Inventory.Fam → Prop
  | .f _ | .q6d _ | .q6e _ | .z10b _ => False
  | _ => True

/-- The semantic-constructor census retains arbitrary frame and side fields.
This is a proved exclusion for seventeen source families, not a stock table. -/
theorem foreign_free (f : Tile.Construction.Labels.Inventory.Fam) (hf : ForeignFamily f) :
    Free (HeadIn [headLabel]) (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        f) := by
  cases f with
  | bgate j => exact free_installed_of_grammar (bgate_grammar j) gate_sep seam_sep
  | bgateSide s j =>
    exact free_installed_of_grammar (bgateSide_grammar s j) gateSide_sep seam_sep
  | cbp s => exact free_installed_of_grammar (cbp_grammar s) cbp_sep seam_sep
  | cdprime j => exact free_installed_of_grammar (cdprime_grammar j) cdprime_sep seam_sep
  | drp j =>
    exact free_installed_of_grammar (Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar j)
        drp_sep seam_sep
  | f j => exact False.elim hf
  | fan s => exact free_installed_of_grammar (fan_grammar s) fan_sep seam_sep
  | fup s => exact free_installed_of_grammar (fup_grammar s) fup_sep seam_sep
  | leg j => exact free_installed_of_grammar (leg_grammar j) leg_sep seam_sep
  | originGate j =>
    exact free_installed_of_grammar (originGate_grammar j) originGate_sep seam_sep
  | originProbeRace j =>
    exact free_installed_of_grammar (originProbeRace_grammar j) originTag_sep seam_sep
  | originRetCd j =>
    exact free_installed_of_grammar (originRetCd_grammar j) originTag_sep seam_sep
  | originSeal j =>
    exact free_installed_of_grammar (originSeal_grammar j) originSeal_sep seam_sep
  | q6d j => exact False.elim hf
  | q6eStitch j =>
    exact free_installed_of_grammar (q6eStitch_grammar j) stitch_sep seam_sep
  | q6e j => exact False.elim hf
  | race55 j => exact free_installed_of_grammar (race55_grammar j) race_sep seam_sep
  | ret j => exact free_installed_of_grammar (ret_grammar j) ret_sep seam_sep
  | retSide s j =>
    exact free_installed_of_grammar (retSide_grammar s j) stripped_sep seam_sep
  | seed => exact free_installed_of_grammar seed_grammar seed_sep seam_sep
  | z10b j => exact False.elim hf

theorem head_in (turn : Fin 4) :
    HeadIn [headLabel] (Tile.Construction.Frames.Frozen.label turn headLabel) := by
  have h : HeadIn [headLabel] headLabel :=
    ⟨headLabel, List.mem_singleton_self _, ⟨[], List.append_nil _⟩⟩
  exact h.append _

theorem foreign_no_receiver (f : Tile.Construction.Labels.Inventory.Fam) (hf : ForeignFamily f)
    (turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family f).stock)
        (e : Direction 3) :
    tile e ≠ some (Tile.Construction.Frames.Frozen.label turn headLabel) := by
  intro he
  exact foreign_free f hf tile ht e _ he (head_in turn)

/-- The existing seam repair adds only its reset-start namespace. This
helper transports a closed actual old-family exclusion without evaluating
its stock or assuming the repair is pointwise the identity. -/
theorem installed_no_receiver (f : Tile.Construction.Labels.Inventory.Fam) (turn : Fin 4)
    (hold : ∀ (tile : PhysicalTile 3 String),
      tile ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).stock → ∀ e,
        tile e ≠ some (Tile.Construction.Frames.Frozen.label turn headLabel))
    (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family f).stock)
        (e : Direction 3) :
    tile e ≠ some (Tile.Construction.Frames.Frozen.label turn headLabel) := by
  have hfree : Free (fun l => l = Tile.Construction.Frames.Frozen.label turn headLabel)
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family f) := by
    apply free_installed_of_old
    · intro old hstock face label hface heq
      subst label
      exact hold old hstock face hface
    · intro frame parity _ heq
      have hn := not_headIn_of_stemIn seam_sep (seam_grammar (frame + 2) parity)
      rw [heq] at hn
      exact hn (head_in turn)
  intro hface
  exact hfree tile ht e _ hface rfl

/-- Q6D's even landing is an emitter on xp, not a second LN receiver.
The opposite-face test and suffix injectivity also exclude cross-frame keys. -/
theorem q6d_no_receiver (turn frame : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        (.q6d frame)).stock) :
    tile (output turn).opposite ≠ some (Tile.Construction.Frames.Frozen.label turn headLabel) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨parity, hp⟩ := seam_generator_coverage frame i
  rw [hp]
  intro hface
  have hn : ordinaryHead parity frame (output turn).opposite ≠ none := by
    rw [hface]
    exact Option.some_ne_none _
  rcases support parity frame (output turn).opposite hn with hi | ho
  · have hrot : (output turn).opposite = turnJ turn xm :=
      (turnJ_opp turn xp).symm
    have hb : turnJ turn xm = turnJ turn zm :=
      hrot.symm.trans (hi.trans (rotation_zm turn).symm)
    have bad : (xm : Direction 3) = zm := (turnJ turn).injective hb
    cases bad
  · rw [ho, output_face] at hface
    have hl := Option.some.inj hface
    cases parity with
    | false =>
      have he : frame = turn := Tile.Construction.Family.OwnedSpecial.frame_eq_of_same hl
      subst frame
      have hb : turnJ turn xm = turnJ turn xp := (turnJ_opp turn xp).trans ho
      have bad : (xm : Direction 3) = xp := (turnJ turn).injective hb
      cases bad
    | true =>
      have hc := congrArg (fun s : String => s.toList[29]?) hl
      have hodd : (Tile.Construction.Frames.Frozen.label frame (outputLabel true)).toList[29]? =
          some 'o' :=
        Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append (outputLabel true)
            (Tile.Construction.Frames.Frozen.suffix frame)
          29 'o' (by rfl)
      have heven : (Tile.Construction.Frames.Frozen.label turn headLabel).toList[29]? = some 'e' :=
        Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append headLabel
            (Tile.Construction.Frames.Frozen.suffix turn)
          29 'e' (by rfl)
      rw [hodd, heven] at hc
      have hn := congrArg Char.toNat (Option.some.inj hc)
      cases hn

end Tile.Construction.Head.EvenForeign
