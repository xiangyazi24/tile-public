/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedSplit
import Tile.Construction.Prefix.PrefixeTypedEven

/-!
# The fine head namespace of the even Q6SER station

`Tile.Construction.Prefix.EvenStation.family` (the direct even bit stations: reader, store, the
28-cell double store, return, LO tail, tail marker, the 644-cell BACKWRITE detour, guide, fork)
spells its labels at parity `e`.  This module fixes one literal head list `heads` for them, and
generates the same list from the even spelling grammar (`headsChars`, `heads_chars`); every
check below is decided on the generated list:

* `ln0E` (`…ln[e,e:kQ6SER.HEAD,0`, the LN0 port, shared with the even ordinary HEAD output),
* `doneE` (`c43-r1-reset-start[e,Q6SER-complete]`, the final fork's `yp` port, shared with the
  even working reset of the stitch and the even seal's original-reset port),
* `restE`: the odd `Tile.Construction.Family.OwnedSplit.Hrest` at parity `e` (state initials
  `B,D,M,A,P,E` for the `lo`/`ln` ports, `…ln[e,e:kQ6SER.HEAD,1`, the `z9-down` wrappers, guide,
  dormant reset start, double store, seal marker, and the even BACKWRITE literals).

Results:

* `station_cases`: a predicate holding on the even spelling of every `EvenL` label and on the
  three BACKWRITE detour labels holds on every face label of every station tile (the generator
  walk of `Tile.Construction.Prefix.PrefixeTypedEven`, reused; nothing enumerated);
* `evenSpell_split`: the even spelling of an `EvenL` label is the launch port
  `lo e head n` or lies under `heads`;
* `station_label`: **every face label of an even station tile is `lo e head n` or lies under
  `heads`**; `loE_sep`: the launch head `loE` is prefix-incomparable with every head, so the
  launch port is never under `heads`.

No `sorry`, `axiom` or `native_decide`; the decisions compare literal stems with the
generated heads, and `restE_chars`, proved by rewriting alone, is the one equation read against
the literal list.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationHeads

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamOddHeads (sourceName_stem)
open Tile.Construction.Family.OwnedSplit (toString_zero toString_one)
open Tile.Construction.Prefix.PrefixeTypedEven
open Tile.Construction.Prefix.State
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling

/-! ## 1. The heads -/

/-- The head of the even launch port `lo e head n` (outside the namespace). -/
def loE : String := "c43-r1-north[north17[base,lo[e,e:kQ6SER.HEAD,"

/-- The head of the even reader port `ln e head 0`. -/
def ln0E : String := "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0"

/-- The final fork's reset-start port. -/
def doneE : String := "c43-r1-reset-start[e,Q6SER-complete]"

/-- The heads of every other even station label. -/
def restE : List String :=
  ["c43-r1-north[north17[base,bi[e,e:kQ6SER.",
   "c43-r1-north[north17[base,cp[e,e:kQ6SER.",
   "c43-r1-north[north17[base,branch[e,e:kQ6SER.",
   "c43-r1-north[north17[base,q[e,e:kQ6SER.",
   "c43-r1-north[north17[base,d[e,e:kQ6SER.",
   "c43-r1-north[north17[base,sa[e,e:kQ6SER.",
   "c43-r1-north[north17[base,store[e,e:kQ6SER.",
   "c43-r1-north[north17[base,np[e,e:kQ6SER.",
   "c43-r1-north[north17[base,even-jog[e,e:kQ6SER.",
   "c43-r1-north[north17[base,even-drop[e,e:kQ6SER.",
   "c43-r1-north[north17[base,odd-repair[e,e:kQ6SER.",
   "c43-r1-north[north17[base,return[e,e:kQ6SER.",
   "c43-r1-north[north17[bridge,e,e:kQ6SER.",
   "c43-r1-north[north17[base,lo[e,e:kQ6SER.B",
   "c43-r1-north[north17[base,lo[e,e:kQ6SER.D",
   "c43-r1-north[north17[base,lo[e,e:kQ6SER.M",
   "c43-r1-north[north17[base,lo[e,e:kQ6SER.A",
   "c43-r1-north[north17[base,lo[e,e:kQ6SER.P",
   "c43-r1-north[north17[base,lo[e,e:kQ6SER.E",
   "c43-r1-north[north17[base,ln[e,e:kQ6SER.B",
   "c43-r1-north[north17[base,ln[e,e:kQ6SER.D",
   "c43-r1-north[north17[base,ln[e,e:kQ6SER.M",
   "c43-r1-north[north17[base,ln[e,e:kQ6SER.A",
   "c43-r1-north[north17[base,ln[e,e:kQ6SER.P",
   "c43-r1-north[north17[base,ln[e,e:kQ6SER.E",
   "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,1",
   "z9-down[z9-down[c43-r1-north[north17[base,lo[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,ln[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,bi[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,cp[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,branch[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,q[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,d[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,sa[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,store[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,np[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-jog[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-drop[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,odd-repair[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,return[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[bridge,e,e:kQ6SER.",
   "c43-r1-guide-in[e,Q6SER.",
   "c43-r1-edge[guide,e,Q6SER.",
   "c43-r1-guide-fork[e,Q6SER.",
   "c43-r1-reset-start[e,dormant-Q6SER.",
   "c43-r1-Q6SER-double-in[e,Q6SER.",
   "c43-r1-Q6SER-double-out[e,Q6SER.",
   "c43-r1-edge[Q6SER,double-store,e,Q6SER.",
   "c43-r1-Q6SEAL-mark[c43-r1-guide-in[e,Q6SER.",
   "c43-r1-edge[Q6SEAL,mark,c43-r1-guide-in[e,Q6SER.",
   "c43-r1-Q6SER[backwrite,e,",
   "c43-r1-edge[Q6SER,backwrite,e,"]

/-- **The namespace of the even station labels** (all but the launch port). -/
def heads : List String := ln0E :: doneE :: restE

/-- A label under one of the even station heads. -/
abbrev EvenNs (ℓ : String) : Prop := HeadIn heads ℓ

/-! ## 1a. The heads from the even spelling grammar

The same heads, generated from the even spelling grammar of `Tile.Construction.Prefix.Spelling`
(`northBase`, `northPortSpell`, `labelSpell`) over character lists.  Every separation and
membership check of this module and of `Tile.Construction.Prefix.EvenStationForeign` is stated on
this generated list; `restE_chars` is the one equation identifying it with the literal list. -/

/-- The head of an even north port with role `r`: `northBase` opened, the role, the parity
`e`, the even state prefix `e:k` and the state-name root `Q6SER.`. -/
def northC (r : List Char) : List Char :=
  chars% "c43-r1-north[north17[base," ++ r ++ chars% "[e,e:kQ6SER."

/-- The head of the even bridge port (`northBase` with the bridge role, parity `e`). -/
def bridgeC : List Char := chars% "c43-r1-north[north17[bridge,e,e:kQ6SER."

/-- The north roles whose even spelling lies under one head each (`northPortSpell`, all
constructors but `lo`, `ln` and `bridge`). -/
def rolesC : List (List Char) :=
  [chars% "bi", chars% "cp", chars% "branch", chars% "q", chars% "d", chars% "sa",
   chars% "store", chars% "np", chars% "even-jog", chars% "even-drop", chars% "odd-repair",
   chars% "return"]

/-- The heads of the even north ports with one head per role, and the bridge. -/
def portsC : List (List Char) := rolesC.map northC ++ [bridgeC]

/-- The initials of the non-HEAD state names after `Q6SER.`. -/
def initialsC : List Char := ['B', 'D', 'M', 'A', 'P', 'E']

/-- The heads of the role `r` refined by the state initial (the HEAD state excluded). -/
def stateHeadsC (r : List Char) : List (List Char) :=
  initialsC.map fun c => northC r ++ [c]

/-- The `z9-down[z9-down[` wrapper of `labelSpell (.downDown _)`. -/
def wrapC (c : List Char) : List Char := chars% "z9-down[z9-down[" ++ c

/-- The heads of the even guide, dormant reset, double store, seal mark and BACKWRITE labels. -/
def auxC : List (List Char) :=
  [chars% "c43-r1-guide-in[e,Q6SER.",
   chars% "c43-r1-edge[guide,e,Q6SER.",
   chars% "c43-r1-guide-fork[e,Q6SER.",
   chars% "c43-r1-reset-start[e,dormant-Q6SER.",
   chars% "c43-r1-Q6SER-double-in[e,Q6SER.",
   chars% "c43-r1-Q6SER-double-out[e,Q6SER.",
   chars% "c43-r1-edge[Q6SER,double-store,e,Q6SER.",
   chars% "c43-r1-Q6SEAL-mark[c43-r1-guide-in[e,Q6SER.",
   chars% "c43-r1-edge[Q6SEAL,mark,c43-r1-guide-in[e,Q6SER.",
   chars% "c43-r1-Q6SER[backwrite,e,",
   chars% "c43-r1-edge[Q6SER,backwrite,e,"]

/-- `restE` generated: the one-head ports, the `lo` and `ln` ports refined by state initial, the
`ln` HEAD port at index 1, the wrapped north ports, and the auxiliary heads. -/
def restC : List (List Char) :=
  portsC ++ stateHeadsC (chars% "lo") ++ stateHeadsC (chars% "ln") ++
    [northC (chars% "ln") ++ chars% "HEAD,1"] ++
    (northC (chars% "lo") :: northC (chars% "ln") :: portsC).map wrapC ++ auxC

/-- The reader port head `ln0E` as characters: `northC "ln"` at the HEAD state, index 0. -/
def ln0C : List Char := northC (chars% "ln") ++ chars% "HEAD,0"

/-- The final reset port `doneE` as characters. -/
def doneC : List Char := chars% "c43-r1-reset-start[e,Q6SER-complete]"

/-- `heads` generated. -/
def headsChars : List (List Char) := ln0C :: doneC :: restC

/-- **The literal list is the generated list.**  The grammar side is normalised by rewriting:
the character lists are concatenated (`List.cons_append`) and each is read back as a string
literal (`String.reduceOfList`); the literal side is only unfolded.  Nothing is decided. -/
theorem restE_chars : restE = restC.map String.ofList := by
  simp only [restE, restC, portsC, rolesC, northC, bridgeC, stateHeadsC, initialsC, wrapC, auxC,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, String.reduceOfList]

theorem ln0E_chars : ln0E = String.ofList ln0C := by kernel_rfl

theorem doneE_chars : doneE = String.ofList doneC := by kernel_rfl

theorem heads_chars : heads = headsChars.map String.ofList := by
  rw [heads, restE_chars, ln0E_chars, doneE_chars, headsChars, List.map_cons, List.map_cons]

theorem rest_chars : ln0E :: restE = (ln0C :: restC).map String.ofList := by
  rw [restE_chars, ln0E_chars, List.map_cons]

/-- A character prefix incomparable with every member of `H`.  Reducible, so `decide` finds the
list instances through it without a new global instance in this widely imported module. -/
abbrev CharSepIn (H : List (List Char)) (pc : List Char) : Prop := ∀ c ∈ H, ¬ pc <+: c ∧ ¬ c <+: pc

theorem sep_of_charSepIn {H : List (List Char)} {p : String} (h : CharSepIn H p.toList) :
    Sep p (H.map String.ofList) := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  rw [String.toList_ofList]
  exact h c hc

/-- A stem separated from the generated heads is separated from `heads`. -/
theorem sep_heads {p : String} (h : CharSepIn headsChars p.toList) : Sep p heads := by
  rw [heads_chars]
  exact sep_of_charSepIn h

theorem sep_heads_all {P : List String} (h : ∀ p ∈ P, CharSepIn headsChars p.toList) :
    ∀ p ∈ P, Sep p heads :=
  fun p hp => sep_heads (h p hp)

theorem sep_rest_all {P : List String} (h : ∀ p ∈ P, CharSepIn (ln0C :: restC) p.toList) :
    ∀ p ∈ P, Sep p (ln0E :: restE) := by
  rw [rest_chars]
  exact fun p hp => sep_of_charSepIn (h p hp)

theorem headIn_of_charsAny {H : List (List Char)} {ℓ : String}
    (h : (H.any fun c => c.isPrefixOf ℓ.toList) = true) : HeadIn (H.map String.ofList) ℓ := by
  obtain ⟨c, hc, hpre⟩ := List.any_eq_true.mp h
  refine ⟨String.ofList c, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
  rw [String.toList_ofList]
  exact List.isPrefixOf_iff_prefix.mp hpre

/-- A label one of whose generated heads is found by evaluation lies under `heads`. -/
theorem evenNs_of_chars {ℓ : String} (h : (headsChars.any fun c => c.isPrefixOf ℓ.toList) = true) :
    EvenNs ℓ := by
  change HeadIn heads ℓ
  rw [heads_chars]
  exact headIn_of_charsAny h

/-- Peel a left-associated spelling down to a closed prefix under the generated heads. -/
macro "heads_tac" : tactic =>
  `(tactic| repeat (first
      | (closed_goal; exact evenNs_of_chars (by decide +kernel))
      | apply HeadIn.append))

theorem loE_charSep : CharSepIn headsChars loE.toList := by decide +kernel

/-- The launch head is prefix-incomparable with every station head. -/
theorem loE_sep : Sep loE heads := sep_heads loE_charSep

theorem lo_headIn (n : Nat) : HeadIn [loE] (labelSpell (.north (.lo false .head n))) := by
  unfold loE
  state_tac

/-- The launch port is never under the station heads, after any suffix. -/
theorem lo_not_evenNs (n : Nat) (x : String) :
    ¬ EvenNs (labelSpell (.north (.lo false .head n)) ++ x) := by
  intro h
  exact Tile.Construction.Family.OwnedSplit.not_both loE_sep ((lo_headIn n).append x) h

/-- Unfold an even spelling, substitute the state-name root, fold the literal prefix, peel. -/
macro "even_ns_tac" hr:ident : tactic =>
  `(tactic| (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
      paritySpell, guidePortSpell, resetKeySpell]
             simp only [$hr:ident, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
               String.reduceAppend]
             heads_tac))

/-- Unfold a north-port spelling whose state is a constructor, fold the literal prefix, peel. -/
macro "even_state_tac" : tactic =>
  `(tactic| (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
      sourceName]
             simp only [toString_zero, toString_one, ↓reduceIte, Bool.false_eq_true,
               ← String.append_assoc, String.reduceAppend]
             heads_tac))

/-! ## 2. The even typed labels -/

/-- **An even north port is the launch port or is spelled under the station heads.** -/
theorem north_split (g : NorthPort) (h : NorthEven g) :
    (∃ n, g = .lo false .head n) ∨ EvenNs (northPortSpell g) := by
  cases g with
  | lo p s n =>
    dsimp only [NorthEven] at h
    subst h
    cases s with
    | head => exact Or.inl ⟨n, rfl⟩
    | _ =>
      right
      even_state_tac
  | ln p s i =>
    dsimp only [NorthEven] at h
    subst h
    cases s with
    | head =>
      obtain ⟨iv, hi⟩ := i
      have hv : iv = 0 ∨ iv = 1 := by omega
      right
      rcases hv with rfl | rfl
      · even_state_tac
      · even_state_tac
    | _ =>
      right
      even_state_tac
  | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem s
    right
    even_ns_tac hr
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem c
    right
    even_ns_tac hr

/-- The wrapped even north ports are spelled under the wrapped station heads. -/
theorem wrapped_ns (g : NorthPort) (h : NorthEven g) :
    EvenNs (labelSpell (.downDown (.north g))) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem s
    even_ns_tac hr
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem c
    even_ns_tac hr

theorem backwriteIn_found :
    (headsChars.any fun c => c.isPrefixOf Tile.Construction.Prefix.EvenStation.backwriteIn.toList) =
        true := by
  decide +kernel

theorem backwriteResume_found :
    (headsChars.any fun c =>
      c.isPrefixOf Tile.Construction.Prefix.EvenStation.backwriteResume.toList) = true := by
  decide +kernel

theorem backwriteEdge_found :
    (headsChars.any fun c => c.isPrefixOf "c43-r1-edge[Q6SER,backwrite,e,".toList) = true := by
  decide +kernel

theorem complete_found :
    (headsChars.any fun c =>
      c.isPrefixOf (labelSpell (.resetStart false .complete)).toList) = true := by
  decide +kernel

theorem backwriteIn_ns : EvenNs Tile.Construction.Prefix.EvenStation.backwriteIn :=
  evenNs_of_chars backwriteIn_found

theorem backwriteResume_ns : EvenNs Tile.Construction.Prefix.EvenStation.backwriteResume :=
  evenNs_of_chars backwriteResume_found

theorem backwriteEdge_ns (k : Nat) : EvenNs (Tile.Construction.Prefix.EvenStation.backwriteEdge
    k) := by
  dsimp only [Tile.Construction.Prefix.EvenStation.backwriteEdge]
  exact ((evenNs_of_chars backwriteEdge_found).append _).append _

/-- **The even spelling of an even typed label is the launch port or lies under the station
heads.** -/
theorem evenSpell_split (l : Label) (h : EvenL l) :
    (∃ n, l = .north (.lo false .head n)) ∨ EvenNs (Tile.Construction.Prefix.EvenStation.evenSpell
        l) := by
  cases l with
  | north g =>
    rcases north_split g h with ⟨n, rfl⟩ | h'
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr h'
  | downDown g =>
    right
    cases g with
    | north g' => exact wrapped_ns g' h
    | _ => exact False.elim h
  | entryRoute => exact False.elim h
  | guide p s port =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    cases port
    · change EvenNs (labelSpell (.guide false s .entrance))
      even_ns_tac hr
    · rename_i i
      change EvenNs (labelSpell (.guide false s (.edge i)))
      even_ns_tac hr
    · change EvenNs (labelSpell (.guide false s .fork))
      even_ns_tac hr
  | resetStart p key =>
    replace h : p = false := h
    subst h
    right
    cases key with
    | complete =>
      change EvenNs (labelSpell (.resetStart false .complete))
      exact evenNs_of_chars complete_found
    | dormant s =>
      obtain ⟨r, hr⟩ := sourceName_stem s
      change EvenNs (labelSpell (.resetStart false (.dormant s)))
      even_ns_tac hr
  | doubleIn p s b =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.doubleIn false s b))
    even_ns_tac hr
  | doubleOut p s b =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.doubleOut false s b))
    even_ns_tac hr
  | doubleEdge p s b i =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.doubleEdge false s b i))
    even_ns_tac hr
  | markIn p s =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.markIn false s))
    even_ns_tac hr
  | markEdge p s i =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.markEdge false s i))
    even_ns_tac hr
  | backwriteIn => exact Or.inr backwriteIn_ns
  | backwriteEdge i => exact False.elim h
  | backwriteResume => exact Or.inr backwriteResume_ns

/-! ## 3. The station walk -/

/-- **A label predicate closed over the even typed spellings and the three detour labels
holds on every face label of every even station piece.** -/
theorem stationPiece_cases (P : String → Prop)
    (htyped : ∀ l : Label, EvenL l → P (Tile.Construction.Prefix.EvenStation.evenSpell l))
    (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 String)
    (hm : (q, t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : P ℓ := by
  have hsp : ∀ {t0 : PhysicalTile 3 Label}, AllEven t0 →
      Tile.Construction.Prefix.EvenStation.spellTile t0 e = some ℓ → P ℓ := by
    intro t0 ht0 hs
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact htyped l (ht0 e l hl)
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine hsp ?_ h
    rcases List.mem_append.mp hsource with hn | hn
    · exact native_even s b q0 t0 hn
    · exact marker_even _ _ (mem_ite_nil hn)
  · obtain ⟨i, -, he⟩ := List.mem_map.mp (mem_ite_nil hm)
    cases he
    exact detour_cases P hin hres hedge i e ℓ h
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine hsp ?_ h
    rcases List.mem_append.mp hsource with hg | hf
    · unfold Tile.Construction.Prefix.Station.patchedGuidePiece at hg
      obtain ⟨⟨q1, t1⟩, hm1, he⟩ := List.mem_map.mp hg
      cases he
      exact firstGuide_even s b _ (guide_even _ _ hm1)
    · rw [List.mem_singleton] at hf
      cases hf
      exact fork_even s b

/-- The same for the stock of the even station family. -/
theorem station_cases (P : String → Prop)
    (htyped : ∀ l : Label, EvenL l → P (Tile.Construction.Prefix.EvenStation.evenSpell l))
    (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : P ℓ := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact stationPiece_cases P htyped hin hres hedge i.1.1 i.1.2 cell.1 cell.2 hm e ℓ h

/-- **Every face label of an even station tile is the launch port `lo e head n` or lies under
the station heads.** -/
theorem station_label (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (h : t e = some ℓ) :
    (∃ n, ℓ = labelSpell (.north (.lo false .head n))) ∨ EvenNs ℓ := by
  refine station_cases
    (fun ℓ => (∃ n, ℓ = labelSpell (.north (.lo false .head n))) ∨ EvenNs ℓ)
    ?_ (Or.inr backwriteIn_ns) (Or.inr backwriteResume_ns)
    (fun k => Or.inr (backwriteEdge_ns k)) t ht e ℓ h
  intro l hl
  rcases evenSpell_split l hl with ⟨n, rfl⟩ | h'
  · exact Or.inl ⟨n, rfl⟩
  · exact Or.inr h'

end Tile.Construction.Prefix.EvenStationHeads

#print axioms Tile.Construction.Prefix.EvenStationHeads.restE_chars
#print axioms Tile.Construction.Prefix.EvenStationHeads.heads_chars
#print axioms Tile.Construction.Prefix.EvenStationHeads.sep_heads_all
#print axioms Tile.Construction.Prefix.EvenStationHeads.sep_rest_all
#print axioms Tile.Construction.Prefix.EvenStationHeads.evenNs_of_chars
#print axioms Tile.Construction.Prefix.EvenStationHeads.loE_sep
#print axioms Tile.Construction.Prefix.EvenStationHeads.backwriteEdge_ns
#print axioms Tile.Construction.Prefix.EvenStationHeads.lo_not_evenNs
#print axioms Tile.Construction.Prefix.EvenStationHeads.evenSpell_split
#print axioms Tile.Construction.Prefix.EvenStationHeads.station_cases
#print axioms Tile.Construction.Prefix.EvenStationHeads.station_label
