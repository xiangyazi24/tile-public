/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.StemClash

/-!
# The station constructor heads of a TDM or TDN pass, by their grammar

A station label of a pass with mode name `m` (`TDM`, `TDN`) begins with one of these heads:
a north17 base port `w` of `Tile.Construction.Passes.Delay.StemClash.northPorts` at parity `p` (`northBase ++ w[p,p:k<m>.`), the
north17 bridge, the guide entry, the guide edge and the guide fork at parity `p`, for TDM the
reset start, and the shear tag.  `heads m t reset` lists them as character lists in this order.

A literal head list `H` with `H.map String.toList = heads m t reset` is separated from a stem
`p` exactly when `p` is prefix-incomparable with every listed character list (`sep_of_sepL`,
`sepL_of_sep`), and a label beginning with a listed head begins with a head of `H`
(`stemIn_of_stemInL`).  So checks against the head list read the grammar, not the literal list.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationHeadGrammar

open Tile.Construction.Family.OwnedCore
open Tile.Construction.Passes.Delay.StemClash (northBase northPorts)

/-- The station heads of a pass with mode name `m` and shear tag `t`, as character lists:
the north17 base ports and the bridge at both parities, the guide entry, edge and fork, the reset
start when `reset`, and the shear tag. -/
def heads (m t : String) (reset : Bool) : List (List Char) :=
  let key := ":k".toList ++ m.toList ++ ['.']
  let mode (p : Char) : List Char := p :: ',' :: m.toList ++ ['.']
  (northPorts.flatMap fun w =>
      ['e', 'o'].map fun p => northBase.toList ++ w.toList ++ '[' :: p :: ',' :: p :: key) ++
    (['e', 'o'].map fun p => "c43-r1-north[north17[bridge,".toList ++ p :: ',' :: p :: key) ++
    (['e', 'o'].map fun p => "c43-r1-guide-in[".toList ++ mode p) ++
    (['e', 'o'].map fun p => "c43-r1-edge[guide,".toList ++ mode p) ++
    (['e', 'o'].map fun p => "c43-r1-guide-fork[".toList ++ mode p) ++
    (if reset then ['e', 'o'].map (fun p => "c43-r1-reset-start[".toList ++ p :: ',' :: m.toList)
     else []) ++
    ["c43-r1-shear[".toList ++ t.toList ++ [',']]

/-- `p` is prefix-incomparable with every character list of `HL`. -/
def SepL (HL : List (List Char)) (p : String) : Prop :=
  ∀ h ∈ HL, ¬ p.toList <+: h ∧ ¬ h <+: p.toList

instance (HL : List (List Char)) (p : String) : Decidable (SepL HL p) := by
  unfold SepL; infer_instance

/-- Separation from the character lists of `H` is separation from `H`. -/
theorem sep_of_sepL {H : List String} {HL : List (List Char)} (hH : H.map String.toList = HL)
    {p : String} (hp : SepL HL p) : Sep p H := by
  intro h hh
  exact hp h.toList (hH ▸ List.mem_map_of_mem (f := String.toList) hh)

theorem sepL_of_sep {H : List String} {HL : List (List Char)} (hH : H.map String.toList = HL)
    {p : String} (hp : Sep p H) : SepL HL p := by
  intro h hh
  rw [← hH] at hh
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hh
  exact hp q hq

/-- `ℓ` begins with one of the character lists of `HL`. -/
def StemInL (HL : List (List Char)) (ℓ : String) : Prop := ∃ q ∈ HL, q <+: ℓ.toList

theorem StemInL.lit {HL : List (List Char)} {ℓ : String} (h : ℓ.toList ∈ HL) : StemInL HL ℓ :=
  ⟨_, h, List.prefix_refl _⟩

theorem StemInL.append {HL : List (List Char)} {ℓ : String} (h : StemInL HL ℓ) (x : String) :
    StemInL HL (ℓ ++ x) := by
  obtain ⟨q, hq, hpre⟩ := h
  exact ⟨q, hq, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

/-- A label beginning with a character list of `HL` begins with a head of `H`. -/
theorem stemIn_of_stemInL {H : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) {ℓ : String} (h : StemInL HL ℓ) : StemIn H ℓ := by
  obtain ⟨q, hq, tail, htail⟩ := h
  rw [← hH] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  refine ⟨p, hp, String.ofList tail, ?_⟩
  apply String.toList_injective
  simpa using htail.symm

end Tile.Construction.Passes.Tdm.StationHeadGrammar
