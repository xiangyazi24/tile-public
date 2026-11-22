/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.PrefixeTypedProbe
public import Tile.Construction.Passes.Lift.SpellChars
public import Tile.Construction.FrameZero.ProbeTailOwnFibre
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


/-!
# The exposed P5 label class (P5T, step 5, part (i))

Every label a structural PROBE station or reset tile carries is spelled by the typed grammars
`Tile.Construction.Prefix.ProbeReader.labelSpell` (station, both parities, possibly `#side0`-tagged
on the repaired terminal fork) and `Tile.Construction.Prefix.ProbeResetLN.spell` (reset ports).
`HP5` is the literal head list of that class: the fine PROBE heads `HProbe` (one per constructor and
parity, running to the state-name root `PROBE6.`) and the reset heads `HReset`.

* `probe_headIn`, `reset_port_headIn`: every typed label is under a head of `HP5`
  (structural: one case per constructor; every PROBE state name begins with `PROBE6.`);
* `station_headIn`, `reset_headIn`: hence every face label of the repaired station family and of
  the retained reset family is in the class, and so is its frame image (`HeadIn.append`);
* `seam_headIn`, `sideZero_headIn`: the seam label and the side-zero reset-terminal tag are in
  the class (`c43-r1-reset-start[<p>,terminal]` is a PROBE head);
* `station_shaped`, `reset_shaped`: the class labels of the two PROBE families are closed or
  side-zero tagged (`Tile.Construction.Prefix.EvenSourceLabels`), the shape the fibre reduction
  `Tile.Construction.FrameZero.ProbeTailOwnFibre.recv_frame` needs.

The class is by typed construction; no stock is enumerated.  No `sorry`, `axiom` or
`native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.ProbeTailOwnStrings
open Tile.Construction.FrameZero.ProbeTailOwnFibre (sideZeroLabel)
open Tile.Construction.Prefix.ProbeState
open Tile.Construction.Prefix.ProbeReader

/-! ## 1. The head lists -/

/-- The fine heads of the PROBE labels (`Tile.Construction.Prefix.ProbeReader.labelSpell`), both
parities: role, parity, the state-name root `PROBE6.`; the reset keys `continue`, `terminal`,
`dormant-PROBE6.` (the same list as `OwnedFamTailSepA.HProbe`, restated: that module
sits on the installed catalogue). -/
def HProbe : List String :=
  [ "c43-r1-north[north17[base,lo[o,o:kPROBE6.",
    "c43-r1-north[north17[base,ln[o,o:kPROBE6.",
    "c43-r1-north[north17[base,bi[o,o:kPROBE6.",
    "c43-r1-north[north17[base,cp[o,o:kPROBE6.",
    "c43-r1-north[north17[base,branch[o,o:kPROBE6.",
    "c43-r1-north[north17[base,q[o,o:kPROBE6.",
    "c43-r1-north[north17[base,d[o,o:kPROBE6.",
    "c43-r1-north[north17[base,sa[o,o:kPROBE6.",
    "c43-r1-north[north17[base,store[o,o:kPROBE6.",
    "c43-r1-north[north17[base,np[o,o:kPROBE6.",
    "c43-r1-north[north17[base,even-jog[o,o:kPROBE6.",
    "c43-r1-north[north17[base,even-drop[o,o:kPROBE6.",
    "c43-r1-north[north17[base,odd-repair[o,o:kPROBE6.",
    "c43-r1-north[north17[base,return[o,o:kPROBE6.",
    "c43-r1-north[north17[bridge,o,o:kPROBE6.",
    "c43-r1-guide-in[o,PROBE6.",
    "c43-r1-edge[guide,o,PROBE6.",
    "c43-r1-guide-fork[o,PROBE6.",
    "c43-r1-reset-start[o,continue]",
    "c43-r1-reset-start[o,terminal]",
    "c43-r1-reset-start[o,dormant-PROBE6.",
    "c43-r1-north[north17[base,lo[e,e:kPROBE6.",
    "c43-r1-north[north17[base,ln[e,e:kPROBE6.",
    "c43-r1-north[north17[base,bi[e,e:kPROBE6.",
    "c43-r1-north[north17[base,cp[e,e:kPROBE6.",
    "c43-r1-north[north17[base,branch[e,e:kPROBE6.",
    "c43-r1-north[north17[base,q[e,e:kPROBE6.",
    "c43-r1-north[north17[base,d[e,e:kPROBE6.",
    "c43-r1-north[north17[base,sa[e,e:kPROBE6.",
    "c43-r1-north[north17[base,store[e,e:kPROBE6.",
    "c43-r1-north[north17[base,np[e,e:kPROBE6.",
    "c43-r1-north[north17[base,even-jog[e,e:kPROBE6.",
    "c43-r1-north[north17[base,even-drop[e,e:kPROBE6.",
    "c43-r1-north[north17[base,odd-repair[e,e:kPROBE6.",
    "c43-r1-north[north17[base,return[e,e:kPROBE6.",
    "c43-r1-north[north17[bridge,e,e:kPROBE6.",
    "c43-r1-guide-in[e,PROBE6.",
    "c43-r1-edge[guide,e,PROBE6.",
    "c43-r1-guide-fork[e,PROBE6.",
    "c43-r1-reset-start[e,continue]",
    "c43-r1-reset-start[e,terminal]",
    "c43-r1-reset-start[e,dormant-PROBE6." ]

/-- The heads of the PROBE reset ports other than the PROBE labels
(`Tile.Construction.Prefix.ProbeResetLN`): the serial edges of the five phases and the bridge, the
fork and column ports, the R2 port. -/
def HReset : List String :=
  [ "c43-r1-edge[tail,",
    "c43-r1-edge[lower,",
    "c43-r1-edge[west,",
    "c43-r1-edge[head,",
    "c43-r1-edge[bridge,",
    "c43-r1-reset-tail-fork[",
    "c43-r1-reset-lower[",
    "c43-r1-reset-west-in[",
    "c43-r1-reset-arrive[",
    "c43-r1-reset-upper[",
    "c43-r1-r2-port[]" ]

/-- **The exposed P5 label class**: the labels under a PROBE head or a reset head. -/
def HP5 : List String := HProbe ++ HReset

/-- The class predicate, closed under appending (frame suffixes, side tags). -/
abbrev P5Cls (ℓ : String) : Prop := HeadIn HP5 ℓ

theorem p5Cls_append (a b : String) (h : P5Cls a) : P5Cls (a ++ b) := h.append b

theorem hprobe_sub : ∀ h ∈ HProbe, h ∈ HP5 := fun _ hp => List.mem_append_left _ hp

/-! ## 2. Every typed PROBE label is in the class -/

/-- The character list of every PROBE state name begins with `PROBE6.`
(`Tile.Construction.Passes.Lift.SpellChars.nameChars`). -/
theorem nameChars_stem (s : State) :
    ∃ r : List Char, Tile.Construction.Passes.Lift.SpellChars.nameChars s = "PROBE6.".toList ++
        r := by
  cases s <;> exact ⟨_, rfl⟩

/-- **Every PROBE state name begins with `PROBE6.`.** -/
theorem sourceName_stem (s : State) : ∃ r, sourceName s = "PROBE6." ++ r := by
  obtain ⟨r, hr⟩ := nameChars_stem s
  refine ⟨String.ofList r, ?_⟩
  rw [Tile.Construction.Passes.Lift.SpellChars.sourceName_eq, hr, String.ofList_append,
      String.ofList_toList]

/-- Unfold the PROBE spelling, substitute the state-name root, fold the literal head, peel. -/
macro "p5_tac" hr:ident : tactic =>
  `(tactic| (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
      paritySpell, guidePortSpell, resetKeySpell]
             simp only [$hr:ident, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]
             p5_head_tac))

/-- The same for a spelling without a state name. -/
macro "p5_tac0" : tactic =>
  `(tactic| (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
      paritySpell, guidePortSpell, resetKeySpell]
             simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]
             p5_head_tac))

/-- The north ports (fifteen constructors, both parities; one `decide` per case). -/
theorem north_headIn (g : NorthPort) : HeadIn HProbe (labelSpell (.north g)) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := sourceName_stem s
    cases p <;> p5_tac hr
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    obtain ⟨r, hr⟩ := sourceName_stem c
    cases p <;> p5_tac hr

/-- The guide ports. -/
theorem guide_headIn (p : Parity) (s : State) (port : GuidePort) :
    HeadIn HProbe (labelSpell (.guide p s port)) := by
  obtain ⟨r, hr⟩ := sourceName_stem s
  cases p <;> cases port <;> p5_tac hr

/-- The reset-start ports. -/
theorem resetStart_headIn (p : Parity) (key : ResetKey) :
    HeadIn HProbe (labelSpell (.resetStart p key)) := by
  cases key with
  | continueKey => cases p <;> p5_tac0
  | terminalKey => cases p <;> p5_tac0
  | dormant s =>
    obtain ⟨r, hr⟩ := sourceName_stem s
    cases p <;> p5_tac hr

/-- **Every typed PROBE label begins with a PROBE head**, at both parities. -/
theorem probe_label_headIn (l : Label) : HeadIn HProbe (labelSpell l) := by
  cases l with
  | north g => exact north_headIn g
  | guide p s port => exact guide_headIn p s port
  | resetStart p key => exact resetStart_headIn p key

theorem probe_headIn (l : Label) : P5Cls (labelSpell l) :=
  headIn_mono (probe_label_headIn l) hprobe_sub

/-- Unfold a reset spelling, evaluate the parity, fold and peel. -/
macro "p5reset_tac" : tactic =>
  `(tactic| (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
      Tile.Construction.Prefix.ProbeResetLN.phaseStem,
      paritySpell]
             simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]
             p5_head_tac))

/-- The serial edges of the six phases, both parities. -/
theorem edge_headIn (p : Bool) (ph : Tile.Construction.Prefix.ProbeResetLN.Phase) (i : Nat) :
    P5Cls (Tile.Construction.Prefix.ProbeResetLN.spell (.edge p ph i)) := by
  cases p <;> cases ph <;> p5reset_tac

/-- **Every PROBE reset port is in the class.** -/
theorem reset_port_headIn (p : Tile.Construction.Prefix.ProbeResetLN.Port) :
    P5Cls (Tile.Construction.Prefix.ProbeResetLN.spell p) := by
  cases p with
  | edge p ph i => exact edge_headIn p ph i
  | continueIn p => cases p <;> p5reset_tac
  | terminalIn p => cases p <;> p5reset_tac
  | tailFork p => cases p <;> p5reset_tac
  | lower p first => cases p <;> cases first <;> p5reset_tac
  | westIn p => cases p <;> p5reset_tac
  | arrive p => cases p <;> p5reset_tac
  | upper p => cases p <;> p5reset_tac
  | launch p => exact probe_headIn (.north (.lo (!p) .head 3))
  | r2 => exact headIn_of_any (by decide)

/-! ## 3. The faces of the two PROBE families -/

/-- **Every face label of the repaired PROBE station family is in the class.** -/
theorem station_headIn (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : P5Cls ℓ := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (physicalSpell (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i)) d = some ℓ at h
  generalize Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i = a at h
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ h with h' | ⟨ℓ0, h', rfl⟩
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact probe_headIn l
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact (probe_headIn l).append _

/-- **Every face label of the retained PROBE reset family is in the class.** -/
theorem reset_headIn (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : P5Cls ℓ := by
  obtain ⟨r, -, rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp ht
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r d).map
      Tile.Construction.Prefix.ProbeResetLN.spell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact reset_port_headIn p

/-- The class labels of the station family are closed or side-zero tagged. -/
theorem station_shaped (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : Shaped ℓ := by
  rcases Tile.Construction.Prefix.EvenSourceLabels.probeStation_shape t ht d ℓ h with
      hs | ⟨a, -, rfl⟩
  · exact Or.inl hs.2
  · right
    rw [lastChar_append _ (by decide)]
    rfl

/-- The class labels of the reset family are closed. -/
theorem reset_shaped (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : Shaped ℓ :=
  Or.inl (Tile.Construction.Prefix.EvenSourceLabels.reset_shaped t ht d ℓ h).2

/-! ## 4. The seam label and the side-zero tag -/

theorem resetTerminal_headIn (p : Bool) : P5Cls (Tile.Construction.Race.Race55Source.baseSpell
    (.resetTerminal p)) := by
  cases p
  · exact headIn_of_any (by decide)
  · exact headIn_of_any (by decide)

/-- **The seam label is in the class.** -/
theorem seam_headIn (s : Fin 4) (p : Bool) :
    P5Cls (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  change P5Cls ((Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
      ("#side" ++ toString s.val)) ++
    Tile.Construction.Frames.Frozen.suffix 2)
  exact ((resetTerminal_headIn p).append _).append _

/-- **The side-zero reset-terminal tag of the old forks is in the class.** -/
theorem sideZero_headIn (p : Bool) : P5Cls (sideZeroLabel p) :=
  (resetTerminal_headIn p).append _

end Tile.Construction.FrameZero.ProbeTailOwnClass

#print axioms Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn
#print axioms Tile.Construction.FrameZero.ProbeTailOwnClass.reset_port_headIn
#print axioms Tile.Construction.FrameZero.ProbeTailOwnClass.station_headIn
#print axioms Tile.Construction.FrameZero.ProbeTailOwnClass.reset_headIn
#print axioms Tile.Construction.FrameZero.ProbeTailOwnClass.station_shaped
#print axioms Tile.Construction.FrameZero.ProbeTailOwnClass.seam_headIn
#print axioms Tile.Construction.FrameZero.ProbeTailOwnClass.sideZero_headIn
