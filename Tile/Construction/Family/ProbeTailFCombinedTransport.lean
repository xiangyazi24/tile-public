/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.ProbeTailFInstalledTransport
import Tile.Construction.Prefix.ProbeTailChainPrivateWire

/-! One source grammar serves closed PROBE, reset and private CHAIN queries.
The completed-Q6 reset-entry spelling remains explicitly outside this head
list. The generic reset-port heads `HReset` are explicitly included.
All component source producers remain obligations for the assembly caller. -/
set_option autoImplicit false
namespace Tile.Construction.Family.ProbeTailFCombinedTransport
open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedCore (HeadIn)
open Tile.Construction.FrameZero.ProbeTailOwnClass (HProbe HP5)
open Tile.Construction.Family.ProbeTailChainPrivateClass (chainHeads ChainCls)
open Tile.Construction.Family.ProbeTailFSourceExclusion (SourceOK)
open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW)

/-- Query heads served by the common five-component F source proof. -/
def heads : List String := HP5 ++ chainHeads

/-- A producer separated from a larger head list also serves a smaller list. -/
theorem sourceOK_mono {H K : List String} {s : String}
    (hsub : ∀ p ∈ H, p ∈ K) (hs : SourceOK K s) : SourceOK H s := by
  rcases hs with ⟨pre, rest, hp, he⟩ | h
  · exact Or.inl ⟨pre, rest, fun p hm => hp p (hsub p hm), he⟩
  · exact Or.inr h

/-- Source exclusion for the combined heads supplies the guide exclusion
needed to prove exact seam-repair identity on every actual F stock tile. -/
theorem guide_source
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK heads g.1) :
    ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK HProbe g.1 := by
  intro d g hg
  exact sourceOK_mono
    (fun p hp => List.mem_append_left _ (Tile.Construction.FrameZero.ProbeTailOwnClass.hprobe_sub p
        hp)) (hs d g hg)

/-- Every PROBE label is covered by the combined query grammar. -/
theorem probe_head (l : Tile.Construction.Prefix.ProbeReader.Label) :
    HeadIn heads (Tile.Construction.Prefix.ProbeReader.labelSpell l) :=
  Tile.Construction.Family.ProbeTailOwnStrings.headIn_mono
      (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn l)
    (fun p hp => List.mem_append_left _ hp)

/-- All actual installed F frames exclude each framed PROBE spelling once
the five source producers have supplied the combined invariant. -/
theorem probe_absent
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK heads g.1)
    (j k : Fin 4) (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
        (Tile.Construction.Frames.Frozen.label k (Tile.Construction.Prefix.ProbeReader.labelSpell
        l)) :=
  Tile.Construction.Family.ProbeTailFInstalledTransport.installed_absent heads hs (guide_source hs)
      j k _
    (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped l).2 (probe_head l)

/-- Every actual PROBE reset port is explicitly covered by the combined heads. -/
theorem reset_head (r : Tile.Construction.Prefix.ProbeResetLN.Port) :
    HeadIn heads (Tile.Construction.Prefix.ProbeResetLN.spell r) :=
  Tile.Construction.Family.ProbeTailOwnStrings.headIn_mono
      (Tile.Construction.FrameZero.ProbeTailOwnClass.reset_port_headIn r)
    (fun p hp => List.mem_append_left _ hp)

/-- The same completed source invariant excludes every closed reset port,
including the private internal edges and the continue/launch boundary labels. -/
theorem reset_absent
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK heads g.1)
    (j k : Fin 4) (r : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
      (Tile.Construction.Frames.Frozen.label k (Tile.Construction.Prefix.ProbeResetLN.spell r)) :=
  Tile.Construction.Family.ProbeTailFInstalledTransport.installed_absent heads hs (guide_source hs)
      j k _
    (Tile.Construction.Prefix.EvenSourceLabels.resetSpell_shaped r).2 (reset_head r)

end Tile.Construction.Family.ProbeTailFCombinedTransport
#print axioms Tile.Construction.Family.ProbeTailFCombinedTransport.probe_absent

#print axioms Tile.Construction.Family.ProbeTailFCombinedTransport.reset_absent
