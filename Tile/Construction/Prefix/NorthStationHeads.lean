/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Infix

@[expose] public section

/-!
# The fine odd Q6SER heads and the PROBE heads, by their grammar

A station label of mode `m` (`Q6SER`, `PROBE6`) at parity `p` begins with one of these heads:
a north17 base port of port word `w` (`c43-r1-north[north17[base,<w>[<p>,<p>:k<m>.`), the north17
bridge (`c43-r1-north[north17[bridge,<p>,<p>:k<m>.`), or one of the other constructor heads of the
mode.  The lists below are these heads written as character lists:

* `oddHeadsL`: the 43 fine odd Q6SER heads: the fifteen north heads at parity `o`, the same
  fifteen under the tail wrapper `z9-down[z9-down[`, and the thirteen other Q6SER heads;
* `HrestL`: the 53 heads of the odd station labels other than the launch port `lo o head n` and
  the reader port `ln o head 0`: the north heads with the two coarse heads `lo`, `ln` replaced by
  the six state initials other than `H` and by `ln … HEAD,1`, the wrapped north heads and the
  Q6SER heads other than the entry route;
* `HProbeL`: the 42 PROBE heads: at each parity the fifteen north heads and the guide entry,
  guide edge, guide fork and the three reset-start keys.

The installed string lists (`Tile.Construction.Family.OwnedFrameZero.oddHeads`,
`Tile.Construction.Family.OwnedSplit.Hrest`, `Tile.Construction.FrameZero.ProbeTailOwnClass.HProbe`)
are compared with these lists once each, where they are defined or first read.  A label under a head
of a string list is under its character list (`headInL_of_mem`), and a stem separated from every
character list is separated from the strings (`sep_of_charSep`), so checks against the heads read
the grammar.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.NorthStationHeads

/-- The port words of the north17 base stations. -/
def portWords : List String :=
  ["lo", "ln", "bi", "cp", "branch", "q", "d", "sa", "store", "np", "even-jog", "even-drop",
   "odd-repair", "return"]

/-- The north17 base port head of the port word `w` at parity `p` in mode `m`. -/
def portHead (m : String) (p : Char) (w : String) : List Char :=
  "c43-r1-north[north17[base,".toList ++ w.toList ++
    ('[' :: p :: ',' :: p :: ':' :: 'k' :: (m.toList ++ ['.']))

/-- The north17 bridge head at parity `p` in mode `m`. -/
def bridgeHead (m : String) (p : Char) : List Char :=
  "c43-r1-north[north17[bridge,".toList ++ (p :: ',' :: p :: ':' :: 'k' :: (m.toList ++ ['.']))

/-- The fifteen north heads at parity `p` in mode `m`: the base ports, then the bridge. -/
def northHeads (m : String) (p : Char) : List (List Char) :=
  portWords.map (portHead m p) ++ [bridgeHead m p]

/-- The wrapper of a tail station label. -/
def wrap (h : List Char) : List Char := "z9-down[z9-down[".toList ++ h

/-- The thirteen fine odd Q6SER heads that are not north heads: the entry route, the guide entry,
edge and fork, the two reset-start keys, the double-store ports, the seal mark ports and the
backwrite ports. -/
def q6Tame : List String :=
  ["c43-r1-Q6SER[entry-route]",
   "c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[guide,o,Q6SER.",
   "c43-r1-guide-fork[o,Q6SER.",
   "c43-r1-reset-start[o,Q6SER-complete]",
   "c43-r1-reset-start[o,dormant-Q6SER.",
   "c43-r1-Q6SER-double-in[o,Q6SER.",
   "c43-r1-Q6SER-double-out[o,Q6SER.",
   "c43-r1-edge[Q6SER,double-store,o,Q6SER.",
   "c43-r1-Q6SEAL-mark[c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[Q6SEAL,mark,c43-r1-guide-in[o,Q6SER.",
   "c43-r1-Q6SER[backwrite,o,",
   "c43-r1-edge[Q6SER,backwrite,o,"]

/-- **The 43 fine odd Q6SER heads**, as character lists. -/
def oddHeadsL : List (List Char) :=
  northHeads "Q6SER" 'o' ++ (northHeads "Q6SER" 'o').map wrap ++ q6Tame.map String.toList

/-- The initials of the Q6SER state names other than `HEAD`. -/
def stateInitials : List Char := ['B', 'D', 'M', 'A', 'P', 'E']

/-- **The heads of the odd station labels other than the two `head` ports**, as character
lists. -/
def HrestL : List (List Char) :=
  (portWords.drop 2).map (portHead "Q6SER" 'o') ++ [bridgeHead "Q6SER" 'o'] ++
    stateInitials.map (fun c => portHead "Q6SER" 'o' "lo" ++ [c]) ++
    stateInitials.map (fun c => portHead "Q6SER" 'o' "ln" ++ [c]) ++
    [portHead "Q6SER" 'o' "ln" ++ "HEAD,1".toList] ++
    (northHeads "Q6SER" 'o').map wrap ++ q6Tame.tail.map String.toList

/-- The PROBE heads at parity `p` that are not north heads: the guide entry, edge and fork and
the three reset-start keys. -/
def probeTame (p : Char) : List (List Char) :=
  ["c43-r1-guide-in[".toList ++ (p :: ",PROBE6.".toList),
   "c43-r1-edge[guide,".toList ++ (p :: ",PROBE6.".toList),
   "c43-r1-guide-fork[".toList ++ (p :: ",PROBE6.".toList),
   "c43-r1-reset-start[".toList ++ (p :: ",continue]".toList),
   "c43-r1-reset-start[".toList ++ (p :: ",terminal]".toList),
   "c43-r1-reset-start[".toList ++ (p :: ",dormant-PROBE6.".toList)]

/-- **The 42 PROBE heads**, as character lists: parity `o`, then parity `e`. -/
def HProbeL : List (List Char) :=
  ['o', 'e'].flatMap fun p => northHeads "PROBE6" p ++ probeTame p

/-! ## Reading string heads through their character lists -/

/-- `ℓ` begins with one of the character lists `HL`. -/
def HeadInL (HL : List (List Char)) (ℓ : String) : Prop := ∃ c ∈ HL, c <+: ℓ.toList

instance (HL : List (List Char)) (ℓ : String) : Decidable (HeadInL HL ℓ) := by
  unfold HeadInL
  infer_instance

/-- The character list of a head of `H` is in `HL`. -/
theorem mem_of_map {H : List String} {HL : List (List Char)} (hH : H.map String.toList = HL)
    {s : String} (hs : s ∈ H) : s.toList ∈ HL := by
  rw [← hH]
  exact List.mem_map.mpr ⟨s, hs, rfl⟩

/-- A label under a head of the string list `H` (the unfolded
`Tile.Construction.Family.OwnedCore.HeadIn H ℓ`) is under a character list of `HL`. -/
theorem headInL_of_mem {H : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) {ℓ : String} (h : ∃ s ∈ H, s.toList <+: ℓ.toList) :
    HeadInL HL ℓ := by
  obtain ⟨s, hs, hp⟩ := h
  exact ⟨s.toList, mem_of_map hH hs, hp⟩

/-- A stem prefix-incomparable with every character list of `HL` is prefix-incomparable with
every head of `H` (the unfolded `Tile.Construction.Family.OwnedCore.Sep p H`). -/
theorem sep_of_charSep {H : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) {p : String}
    (h : ∀ c ∈ HL, ¬ p.toList <+: c ∧ ¬ c <+: p.toList) :
    ∀ s ∈ H, ¬ p.toList <+: s.toList ∧ ¬ s.toList <+: p.toList :=
  fun _ hs => h _ (mem_of_map hH hs)

/-- The character lists of a head list with one more head in front. -/
theorem map_cons_toList {H : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) (s : String) :
    (s :: H).map String.toList = s.toList :: HL := by
  rw [List.map_cons, hH]

/-- The strings of character lists have those character lists. -/
theorem map_toList_ofList : ∀ L : List (List Char), (L.map String.ofList).map String.toList = L
  | [] => rfl
  | c :: L => by rw [List.map_cons, List.map_cons, String.toList_ofList, map_toList_ofList L]

/-- Two string lists with the same character lists are equal. -/
theorem eq_of_map_toList {H H' : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) (hH' : H'.map String.toList = HL) : H = H' :=
  List.map_injective_iff.mpr (fun _ _ h => String.toList_injective h)
    (hH.trans hH'.symm)

end Tile.Construction.Prefix.NorthStationHeads
