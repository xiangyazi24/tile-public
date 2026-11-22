/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Probe.TailOwnPlatform
import Tile.Construction.Family.OwnedFamTail
import Tile.Construction.Labels.LabelOwnershipR1DRP
import Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement
import Tile.Construction.Seed.ClosureZLabels

/-!
# The seventeen catalogue families that never present a P5 label (P5T, step 5, part (ii))

Every catalogue family other than the four owners (`Tile.Construction.Probe.TailOwnPlatform.Owner`:
Z10B, structural Q6E, RACE55, F) is free of the P5 class `HP5`
(`Tile.Construction.FrameZero.ProbeTailOwnClass`): its v7g generator has a literal stem grammar
(`Tile.Construction.Family.OwnedFamGroupA/B/Ret/Cbp`, and here `drp`, `q6d`) whose stems are
prefix-incomparable with every head of `HP5` (`Sep`, decided on short literals), and none of these
families contains an old terminal fork, so the seam repair does not add a tile
(`Tile.Construction.Family.OwnedFamNoFork.free_installed_noFork`).

* `drp_grammar`, `q6d_grammar`: the two stem grammars not in the G2 family modules (DRP: the
  namespace `c43-r1-DRP:` and the Q6SER launch literal; Q6D: the four Q6SER `ln`/`lo` keys);
* `foreign_absent`: **every non-owner family is absent from every class label**, the input
  `hfree` of `Tile.Construction.Probe.TailOwnPlatform.platform_fibre`.

The F family (`.f j`) is not treated here: its labels are separated from the class only by the
base spelling of its five components (the source analysis), not by the odd-parity stems of
`Tile.Construction.Family.OwnedFamF`.
No stock is enumerated.  No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnForeign

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamGroupA
open Tile.Construction.Family.OwnedFamGroupB
open Tile.Construction.Family.OwnedFamRet
open Tile.Construction.Family.OwnedFamCbp
open Tile.Construction.Family.OwnedFamNoFork
open Tile.Construction.Family.OwnedFamTail (sep_mono)
open Tile.Construction.FrameZero.ProbeTailOwnClass (HP5 HProbe HReset P5Cls)
open Tile.Construction.Probe.TailOwnPlatform (Absent Owner)

/-! ## 1. The string layer of `Tile.Construction.Family.ProbeTailOwnStrings` is that of
`Tile.Construction.Family.OwnedCore` -/

theorem headIn_eq : Tile.Construction.Family.ProbeTailOwnStrings.HeadIn = HeadIn := rfl

/-- Absence of an installed family from every class label, from its freeness. -/
theorem absent_of_free {k : Inv.Fam} (hF : Free (HeadIn HP5) (InstInv.family k)) {m : String}
    (hm : P5Cls m) : Absent k m :=
  fun x hx d hd => hF x hx d m hd hm

/-! ### The heads of `HP5` from their typed roles

`HProbe` lists, for each parity (odd `o` first, then even `e`), the north17 base heads of the
fourteen port words, the bridge head, the three guide heads and the three reset-start keys, all
running to the state-name root `PROBE6.` (`Tile.Construction.FrameZero.ProbeTailOwnClass`).
`hp5ProbeRule` spells the same list from these roles; `hprobe_rule` identifies the two by unfolding
both spellings (no evaluation of the literal list). The separation checks below are stated on the
rule (`hp5Rule`). -/

/-- The port words of the north17 base heads. -/
inductive HP5Port where
  | lo | ln | bi | cp | branch | q | d | sa | store | np | evenJog | evenDrop | oddRepair | ret

/-- The spelled port word. -/
def HP5Port.portWord : HP5Port → String
  | .lo => "lo"
  | .ln => "ln"
  | .bi => "bi"
  | .cp => "cp"
  | .branch => "branch"
  | .q => "q"
  | .d => "d"
  | .sa => "sa"
  | .store => "store"
  | .np => "np"
  | .evenJog => "even-jog"
  | .evenDrop => "even-drop"
  | .oddRepair => "odd-repair"
  | .ret => "return"

/-- The roles of the PROBE heads of one parity. -/
inductive HP5ProbeRole where
  | north (w : HP5Port)
  | bridge
  | guideIn
  | guideEdge
  | guideFork
  | resetContinue
  | resetTerminal
  | resetDormant

/-- The parity letter of a PROBE head: `o` for odd, `e` for even. -/
def hp5ParityLetter : Bool → String
  | true => "o"
  | false => "e"

/-- The head of a PROBE role at a parity. -/
def hp5ProbeSpell (p : Bool) : HP5ProbeRole → String
  | .north w => "c43-r1-north[north17[base," ++ w.portWord ++ "[" ++ hp5ParityLetter p ++ "," ++
      hp5ParityLetter p ++ ":kPROBE6."
  | .bridge => "c43-r1-north[north17[bridge," ++ hp5ParityLetter p ++ "," ++ hp5ParityLetter p ++
      ":kPROBE6."
  | .guideIn => "c43-r1-guide-in[" ++ hp5ParityLetter p ++ ",PROBE6."
  | .guideEdge => "c43-r1-edge[guide," ++ hp5ParityLetter p ++ ",PROBE6."
  | .guideFork => "c43-r1-guide-fork[" ++ hp5ParityLetter p ++ ",PROBE6."
  | .resetContinue => "c43-r1-reset-start[" ++ hp5ParityLetter p ++ ",continue]"
  | .resetTerminal => "c43-r1-reset-start[" ++ hp5ParityLetter p ++ ",terminal]"
  | .resetDormant => "c43-r1-reset-start[" ++ hp5ParityLetter p ++ ",dormant-PROBE6."

/-- The PROBE roles of one parity, in the order of `HProbe`. -/
def hp5ProbeRoles : List HP5ProbeRole :=
  [.north .lo, .north .ln, .north .bi, .north .cp, .north .branch, .north .q, .north .d,
   .north .sa, .north .store, .north .np, .north .evenJog, .north .evenDrop, .north .oddRepair,
   .north .ret, .bridge, .guideIn, .guideEdge, .guideFork, .resetContinue, .resetTerminal,
   .resetDormant]

/-- The PROBE heads spelled from their roles, odd parity first. -/
def hp5ProbeRule : List String :=
  hp5ProbeRoles.map (hp5ProbeSpell true) ++ hp5ProbeRoles.map (hp5ProbeSpell false)

/-- The class heads spelled from their roles, followed by the reset heads. -/
def hp5Rule : List String := hp5ProbeRule ++ HReset

/-- **The PROBE head list is its role spelling.** Both sides are unfolded to string literals. -/
theorem hprobe_rule : HProbe = hp5ProbeRule := by
  unfold Tile.Construction.FrameZero.ProbeTailOwnClass.HProbe hp5ProbeRule hp5ProbeRoles
  dsimp only [List.map, hp5ProbeSpell, HP5Port.portWord, hp5ParityLetter]
  simp only [List.cons_append, List.nil_append, String.reduceAppend]

theorem hp5_rule : HP5 = hp5Rule := by
  simp only [Tile.Construction.FrameZero.ProbeTailOwnClass.HP5, hp5Rule, hprobe_rule]

/-- Separation from the role spelling is separation from `HP5`. -/
theorem sep_of_rule {P : List String} (h : ∀ p ∈ P, Sep p hp5Rule) : ∀ p ∈ P, Sep p HP5 := by
  rw [hp5_rule]
  exact h

theorem forkHeads_sub : ∀ x ∈ forkHeads, x ∈ HP5 := by
  have h : ∀ x ∈ forkHeads, x ∈ hp5Rule := by decide
  rwa [hp5_rule]

/-- A stem list separated from `HP5` is separated from the fork guide heads. -/
theorem fork_of {P : List String} (h : ∀ p ∈ P, Sep p HP5) : ∀ p ∈ P, Sep p forkHeads :=
  fun p hp => sep_mono (h p hp) forkHeads_sub

/-- Absence from the class of a fork-free family with a stem grammar separated from `HP5`. -/
theorem absent_of_grammar {P : List String} {k : Inv.Fam} (hG : StemGrammar P (Inv.family k))
    (hsep : ∀ p ∈ P, Sep p HP5) {m : String} (hm : P5Cls m) : Absent k m :=
  absent_of_free (free_installed_noFork hG hsep (fork_of hsep)) hm

/-! ## 2. Separation of the fifteen G2 stem lists from `HP5` -/

theorem gateSide_sep : ∀ p ∈ gateSideStems, Sep p HP5 := by exact sep_of_rule (by decide)
theorem gate_sep : ∀ p ∈ gateStems, Sep p HP5 :=
  fun p hp => gateSide_sep p (List.Mem.tail _ hp)
theorem cbp_sep : ∀ p ∈ cbpStems, Sep p HP5 := by exact sep_of_rule (by decide)
theorem cdprime_sep : ∀ p ∈ cdprimeStems, Sep p HP5 := by exact sep_of_rule (by decide)
theorem fan_sep : ∀ p ∈ fanStems, Sep p HP5 := by exact sep_of_rule (by decide)
theorem fup_sep : ∀ p ∈ fupStems, Sep p HP5 := by exact sep_of_rule (by decide)
theorem leg_sep : ∀ p ∈ legStems, Sep p HP5 := by exact sep_of_rule (by decide)
theorem originGate_sep : ∀ p ∈ originGateStems, Sep p HP5 := by exact sep_of_rule (by decide)
theorem originTag_sep : ∀ p ∈ originTagStems, Sep p HP5 := by exact sep_of_rule (by decide)
theorem originSeal_sep : ∀ p ∈ originSealStems, Sep p HP5 := by exact sep_of_rule (by decide)
theorem stitch_sep : ∀ p ∈ stitchStems, Sep p HP5 := by exact sep_of_rule (by decide)
theorem ret_sep : ∀ p ∈ retStems, Sep p HP5 := by exact sep_of_rule (by decide)
theorem stripped_sep : ∀ p ∈ strippedStems, Sep p HP5 :=
  fun p hp => ret_sep p (stripped_sub p hp)
theorem seed_sep : ∀ p ∈ seedStems, Sep p HP5 := by exact sep_of_rule (by decide)

/-! ## 3. DRP: the namespace `c43-r1-DRP:` and the Q6SER launch literal -/

/-- The Q6SER odd launch head (`Tile.Construction.Labels.DRPString.portLabel` begins with it). -/
def loQ6 : String := "c43-r1-north[north17[base,lo[o,o:kQ6SER."

def drpStems : List String := ["c43-r1-DRP:", loQ6]

theorem drp_sep : ∀ p ∈ drpStems, Sep p HP5 := by exact sep_of_rule (by decide)

theorem portLabel_split : Tile.Construction.Labels.DRPString.portLabel = loQ6 ++ "HEAD,3]]]" := rfl

theorem drp_grammar (j : Fin 4) : StemGrammar drpStems (Inv.family (.drp j)) := by
  apply stemGrammar_of_gen
  intro i e l hl
  obtain ⟨s, hs, rfl⟩ := Tile.Construction.Labels.LabelOwnershipR1DRP.installed_sound j i e l hl
  have hdrp : ∀ s' : String, Tile.Construction.Seed.RootedNative.drpLabel s' →
      StemIn drpStems (Tile.Construction.Frames.Frozen.label j s') := by
    rintro s' ⟨out, rfl⟩
    exact stemIn_head (out ++ Tile.Construction.Frames.Frozen.suffix j) (String.append_assoc ..)
  rcases hs with ⟨r, hk, hr⟩ | hr
  · exact hdrp s (Tile.Construction.Seed.ClosureZLabels.raw_allDrp r hk _ s hr)
  · rcases Tile.Construction.Seed.ClosureZLabels.repaired_face _ s hr with h | rfl
    · exact hdrp s h
    · refine stemIn_tail (stemIn_head ("HEAD,3]]]" ++ Tile.Construction.Frames.Frozen.suffix j) ?_)
      rw [Tile.Construction.Frames.Frozen.label, portLabel_split]
      exact String.append_assoc ..

/-! ## 4. Q6D: the four Q6SER `ln`/`lo` keys -/

def q6dStems : List String :=
  ["c43-r1-north[north17[base,ln[o,o:kQ6SER.", "c43-r1-north[north17[base,ln[e,e:kQ6SER.",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.", "c43-r1-north[north17[base,lo[e,e:kQ6SER."]

theorem q6d_sep : ∀ p ∈ q6dStems, Sep p HP5 := by exact sep_of_rule (by decide)

theorem ln_odd_split :
    Tile.Construction.Prefix.Spelling.labelSpell (.north (.ln true .head 0)) =
      "c43-r1-north[north17[base,ln[o,o:kQ6SER." ++ "HEAD,0]]]" := rfl
theorem ln_even_split :
    Tile.Construction.Prefix.Spelling.labelSpell (.north (.ln false .head 0)) =
      "c43-r1-north[north17[base,ln[e,e:kQ6SER." ++ "HEAD,0]]]" := rfl
theorem lo_odd_split :
    Tile.Construction.Prefix.Spelling.labelSpell (.north (.lo true .head 3)) =
      "c43-r1-north[north17[base,lo[o,o:kQ6SER." ++ "HEAD,3]]]" := rfl
theorem lo_even_split :
    Tile.Construction.Prefix.Spelling.labelSpell (.north (.lo false .head 3)) =
      "c43-r1-north[north17[base,lo[e,e:kQ6SER." ++ "HEAD,3]]]" := rfl

theorem q6d_grammar (j : Fin 4) : StemGrammar q6dStems (Inv.family (.q6d j)) := by
  apply stemGrammar_of_gen
  intro i e l hl
  obtain ⟨s, ⟨p, hp⟩, rfl⟩ :=
      Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound j i e l hl
  rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · cases p
    · refine stemIn_tail (stemIn_head ("HEAD,0]]]" ++ Tile.Construction.Frames.Frozen.suffix j) ?_)
      rw [Tile.Construction.Frames.Frozen.label, ln_even_split]
      exact String.append_assoc ..
    · refine stemIn_head ("HEAD,0]]]" ++ Tile.Construction.Frames.Frozen.suffix j) ?_
      rw [Tile.Construction.Frames.Frozen.label, ln_odd_split]
      exact String.append_assoc ..
  · cases p
    · refine stemIn_tail (stemIn_tail (stemIn_tail
        (stemIn_head ("HEAD,3]]]" ++ Tile.Construction.Frames.Frozen.suffix j) ?_)))
      rw [Tile.Construction.Frames.Frozen.label, lo_even_split]
      exact String.append_assoc ..
    · refine stemIn_tail (stemIn_tail (stemIn_head ("HEAD,3]]]" ++
        Tile.Construction.Frames.Frozen.suffix j) ?_))
      rw [Tile.Construction.Frames.Frozen.label, lo_odd_split]
      exact String.append_assoc ..

/-! ## 5. Every non-owner family is absent from every class label -/

/-- **The seventeen non-owner families present no P5 class label** (the input `hfree` of
`Tile.Construction.Probe.TailOwnPlatform.platform_fibre`). -/
theorem foreign_absent (k : Inv.Fam) (hk : ¬ Owner k) (m : String) (hm : P5Cls m) :
    Absent k m := by
  cases k with
  | bgate j => exact absent_of_grammar (bgate_grammar j) gate_sep hm
  | bgateSide s j => exact absent_of_grammar (bgateSide_grammar s j) gateSide_sep hm
  | cbp s => exact absent_of_grammar (cbp_grammar s) cbp_sep hm
  | cdprime j => exact absent_of_grammar (cdprime_grammar j) cdprime_sep hm
  | drp j => exact absent_of_grammar (drp_grammar j) drp_sep hm
  | f j => exact absurd trivial hk
  | fan s => exact absent_of_grammar (fan_grammar s) fan_sep hm
  | fup s => exact absent_of_grammar (fup_grammar s) fup_sep hm
  | leg j => exact absent_of_grammar (leg_grammar j) leg_sep hm
  | originGate j => exact absent_of_grammar (originGate_grammar j) originGate_sep hm
  | originProbeRace j => exact absent_of_grammar (originProbeRace_grammar j) originTag_sep hm
  | originRetCd j => exact absent_of_grammar (originRetCd_grammar j) originTag_sep hm
  | originSeal j => exact absent_of_grammar (originSeal_grammar j) originSeal_sep hm
  | q6d j => exact absent_of_grammar (q6d_grammar j) q6d_sep hm
  | q6eStitch j => exact absent_of_grammar (q6eStitch_grammar j) stitch_sep hm
  | q6e j => exact absurd trivial hk
  | race55 j => exact absurd trivial hk
  | ret j => exact absent_of_grammar (ret_grammar j) ret_sep hm
  | retSide s j => exact absent_of_grammar (retSide_grammar s j) stripped_sep hm
  | seed => exact absent_of_grammar seed_grammar seed_sep hm
  | z10b j => exact absurd trivial hk

end Tile.Construction.Family.ProbeTailOwnForeign

#print axioms Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar
#print axioms Tile.Construction.Family.ProbeTailOwnForeign.q6d_grammar
#print axioms Tile.Construction.Family.ProbeTailOwnForeign.foreign_absent
