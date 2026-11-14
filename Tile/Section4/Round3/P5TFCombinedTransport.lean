/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5TFInstalledTransport
import Tile.Section4.Round3.P5TChainPrivateWire

/-! One source grammar serves closed PROBE, reset and private CHAIN queries.
The completed-Q6 reset-entry spelling remains explicitly outside this head
list. The generic reset-port heads `HReset` are explicitly included.
All component source producers remain obligations for the assembly caller. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.P5TFCombinedTransport
open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open OwnedCore (HeadIn)
open P5TOwnClass (HProbe HP5)
open P5TChainPrivateClass (chainHeads ChainCls)
open P5TFSourceExclusion (SourceOK)
open P5TRouteChainWire (W spellW)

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
    (hs : ∀ d g, R5LabelOwnershipR1F.sourceAllows d g → SourceOK heads g.1) :
    ∀ d g, R5LabelOwnershipR1F.sourceAllows d g → SourceOK HProbe g.1 := by
  intro d g hg
  exact sourceOK_mono
    (fun p hp => List.mem_append_left _ (P5TOwnClass.hprobe_sub p hp)) (hs d g hg)

/-- Every PROBE label is covered by the combined query grammar. -/
theorem probe_head (l : Q6StructuralProbeReader.Label) :
    HeadIn heads (Q6StructuralProbeReader.labelSpell l) :=
  P5TOwnStrings.headIn_mono (P5TOwnClass.probe_headIn l)
    (fun p hp => List.mem_append_left _ hp)

/-- The actual CHAIN wires except the completed-Q6 input are covered,
including the final PROBE launch. No source boundary is silently dropped. -/
theorem chain_head (w : W) (hr : w ≠ .resetEntry) : HeadIn heads (spellW w) := by
  rcases P5TChainPrivateWire.wire_classification w with hc | he | he
  · exact P5TOwnStrings.headIn_mono hc (fun p hp => List.mem_append_right _ hp)
  · exact False.elim (hr he)
  · subst w
    exact probe_head (.north (.lo false .head 3))

/-- All actual installed F frames exclude each framed PROBE spelling once
the five source producers have supplied the combined invariant. -/
theorem probe_absent
    (hs : ∀ d g, R5LabelOwnershipR1F.sourceAllows d g → SourceOK heads g.1)
    (j k : Fin 4) (l : Q6StructuralProbeReader.Label) :
    P5TOwnPlatform.Absent (.f j) (FrozenFrames.label k (Q6StructuralProbeReader.labelSpell l)) :=
  P5TFInstalledTransport.installed_absent heads hs (guide_source hs) j k _
    (Q6ESourceLabels.probeSpell_shaped l).2 (probe_head l)

/-- All actual installed F frames exclude every closed CHAIN wire except
its separately identified completed-Q6 input spelling. -/
theorem chain_absent
    (hs : ∀ d g, R5LabelOwnershipR1F.sourceAllows d g → SourceOK heads g.1)
    (j k : Fin 4) (w : W) (hr : w ≠ .resetEntry) :
    P5TOwnPlatform.Absent (.f j) (FrozenFrames.label k (spellW w)) :=
  P5TFInstalledTransport.installed_absent heads hs (guide_source hs) j k _
    (P5TChainPrivateWire.wire_closed w) (chain_head w hr)

/-- Every actual PROBE reset port is explicitly covered by the combined heads. -/
theorem reset_head (r : Q6StructuralProbeResetLN.Port) :
    HeadIn heads (Q6StructuralProbeResetLN.spell r) :=
  P5TOwnStrings.headIn_mono (P5TOwnClass.reset_port_headIn r)
    (fun p hp => List.mem_append_left _ hp)

/-- The same completed source invariant excludes every closed reset port,
including the private internal edges and the continue/launch boundary labels. -/
theorem reset_absent
    (hs : ∀ d g, R5LabelOwnershipR1F.sourceAllows d g → SourceOK heads g.1)
    (j k : Fin 4) (r : Q6StructuralProbeResetLN.Port) :
    P5TOwnPlatform.Absent (.f j)
      (FrozenFrames.label k (Q6StructuralProbeResetLN.spell r)) :=
  P5TFInstalledTransport.installed_absent heads hs (guide_source hs) j k _
    (Q6ESourceLabels.resetSpell_shaped r).2 (reset_head r)

end Tile.Section4.Round3.P5TFCombinedTransport
#print axioms Tile.Section4.Round3.P5TFCombinedTransport.probe_absent
#print axioms Tile.Section4.Round3.P5TFCombinedTransport.chain_absent

#print axioms Tile.Section4.Round3.P5TFCombinedTransport.reset_absent
