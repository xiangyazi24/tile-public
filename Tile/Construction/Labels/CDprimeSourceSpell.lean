/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Labels.CDprime
public import Tile.Construction.Labels.SourceSpell
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Core
import all Init.Data.Repr
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Decode
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice

@[expose] public section


/-!
# CDPRIME through the shared source spelling algebra

This pilot reuses the source analysis's typed roles, ports, and face equations from
`Tile.Construction.Labels.CDprime`. Only spelling is supplied here: the source `walker.chain`
tuple arguments and the direct return arguments pass through `Tile.Construction.Labels.SourceSpell`.
The family is constructed from those roles, independently of the installed
catalog. No relationship to the installed family is asserted here.
-/

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprimeSourceSpell

open Tile.ATAM Tile.Geometry
open Tile.Construction.Labels.CDprime

/-- Render source ports using the common return namespace and driver wrapper.
Chain edges retain their singleton-tuple argument; fork interfaces use direct
arguments, as in the source generator audited in the source analysis. -/
def spell : Port → String
  | .konn => Tile.Construction.Labels.SourceSpell.pfx "RET"
              (Tile.Construction.Labels.SourceSpell.rlab "ret" ["konn"])
  | .cEdge i => Tile.Construction.Labels.SourceSpell.pfx "RET"
                  (Tile.Construction.Labels.SourceSpell.chain .c i.val)
  | .dEntry => Tile.Construction.Labels.SourceSpell.pfx "RET"
                  (Tile.Construction.Labels.SourceSpell.rlab "ret" ["D", "entry"])
  | .dCont => Tile.Construction.Labels.SourceSpell.pfx "RET"
                  (Tile.Construction.Labels.SourceSpell.rlab "ret" ["D", "cont"])
  | .dStop => Tile.Construction.Labels.SourceSpell.pfx "RET"
                  (Tile.Construction.Labels.SourceSpell.rlab "ret" ["D", "stop"])
  | .contEdge i => Tile.Construction.Labels.SourceSpell.pfx "RET"
                      (Tile.Construction.Labels.SourceSpell.chain .dcont i.val)
  | .dGate => Tile.Construction.Labels.SourceSpell.pfx "RET"
                  (Tile.Construction.Labels.SourceSpell.rlab "ret" ["D", "gate"])

/-- The shared algebra preserves the existing source port spelling, including
the two arbitrary chain indices. This compares source definitions only. -/
private theorem c_chain_spell (s : String) :
    Tile.Construction.Labels.SourceSpell.pfx "RET" (Tile.Construction.Labels.SourceSpell.rlab "ret"
        ["('C',)", s]) =
      "c43-r1-RET:ret[('C',)," ++ s ++ "]" := by
  apply String.toList_injective
  simp [Tile.Construction.Labels.SourceSpell.pfx, Tile.Construction.Labels.SourceSpell.rlab,
      Tile.Construction.Labels.SourceSpell.lab,
    String.startsWith_string_iff, String.toList_append]

private theorem dcont_chain_spell (s : String) :
    Tile.Construction.Labels.SourceSpell.pfx "RET" (Tile.Construction.Labels.SourceSpell.rlab "ret"
        ["('Dcont',)", s]) =
      "c43-r1-RET:ret[('Dcont',)," ++ s ++ "]" := by
  apply String.toList_injective
  simp [Tile.Construction.Labels.SourceSpell.pfx, Tile.Construction.Labels.SourceSpell.rlab,
      Tile.Construction.Labels.SourceSpell.lab,
    String.startsWith_string_iff, String.toList_append]

theorem spell_eq_legacy (p : Port) : spell p = Tile.Construction.Labels.CDprime.spell p := by
  cases p with
  | cEdge i =>
      change Tile.Construction.Labels.SourceSpell.pfx "RET"
        (Tile.Construction.Labels.SourceSpell.rlab "ret" ["('C',)", toString i.val]) =
          "c43-r1-RET:ret[('C',)," ++ toString i.val ++ "]"
      exact c_chain_spell _
  | contEdge i =>
      change Tile.Construction.Labels.SourceSpell.pfx "RET"
        (Tile.Construction.Labels.SourceSpell.rlab "ret" ["('Dcont',)", toString i.val]) =
          "c43-r1-RET:ret[('Dcont',)," ++ toString i.val ++ "]"
      exact dcont_chain_spell _
  | konn =>
      decide +kernel
  | dEntry =>
      exact Tile.Construction.Labels.SourceSpell.d_entry
  | dCont =>
      decide +kernel
  | dStop =>
      decide +kernel
  | dGate =>
      decide +kernel

/-- Direction-sensitive grammar from semantic ports, independent of family
membership. In particular KONN is an xp input and the gate is an ym output. -/
def baseAllows (d : Direction 3) (s : String) : Prop :=
  ∃ p : Port, PortFace d p ∧ spell p = s

/-- Frame-zero CDPRIME generated by C-chain, continuation, fork, and stop roles.
The existing structural face constructor supplies geometry and typed ports. -/
def stringFamily : Tile.Construction.Family.Family String where
  Index := Role
  gen r d := (sourceFaces r d).map spell

/-- A source face satisfies the independent direction/port grammar after
rendering. The proof eliminates a single optional face, not a stock. -/
theorem stringFamily_faceLabelsIn : stringFamily.FaceLabelsIn baseAllows := by
  intro r d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p, sourceFaces_portFace r d p hp, hs⟩

#print axioms spell_eq_legacy
#print axioms stringFamily_faceLabelsIn

end Tile.Construction.Labels.CDprimeSourceSpell
