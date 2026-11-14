/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedG2Split
import Tile.Section4.Round3.Q6eTypedEven

/-!
# The fine head namespace of the even Q6SER station

`Q6StructuralEvenStation.family` (the direct even bit stations: reader, store, the 28-cell
double store, return, LO tail, tail marker, the 644-cell BACKWRITE detour, guide, fork) spells
its labels at parity `e`.  This module fixes one literal head list `heads` for them:

* `ln0E` (`…ln[e,e:kQ6SER.HEAD,0`, the LN0 port, shared with the even ordinary HEAD output),
* `doneE` (`c43-r1-reset-start[e,Q6SER-complete]`, the final fork's `yp` port, shared with the
  even working reset of the stitch and the even seal's original-reset port),
* `restE`: the odd `OwnedG2Split.Hrest` at parity `e` (state initials `B,D,M,A,P,E`
  for the `lo`/`ln` ports, `…ln[e,e:kQ6SER.HEAD,1`, the `z9-down` wrappers, guide, dormant
  reset start, double store, seal marker, and the even BACKWRITE literals).

Results:

* `station_cases`: a predicate holding on the even spelling of every `EvenL` label and on the
  three BACKWRITE detour labels holds on every face label of every station tile (the generator
  walk of `Q6eTypedEven`, reused; nothing enumerated);
* `evenSpell_split`: the even spelling of an `EvenL` label is the launch port
  `lo e head n` or lies under `heads`;
* `station_label`: **every face label of an even station tile is `lo e head n` or lies under
  `heads`**; `loE_sep`: the launch head `loE` is prefix-incomparable with every head, so the
  launch port is never under `heads`.

No `sorry`, `axiom` or `native_decide`; the only decisions compare literal heads.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarQ6EvenStationHeads

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedFamHeads
open Tile.Section4.Round3.OwnedFamOddHeads (headIn_of_any sourceName_stem)
open Tile.Section4.Round3.OwnedG2Split (toString_zero toString_one)
open Tile.Section4.Round3.Q6eTypedEven
open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralReader
open Tile.Section4.Round3.Q6StructuralSpelling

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

theorem evenNs_append {ℓ : String} (h : EvenNs ℓ) (x : String) : EvenNs (ℓ ++ x) :=
  h.append x

/-- The launch head is prefix-incomparable with every station head. -/
theorem loE_sep : Sep loE heads := by decide

theorem lo_headIn (n : Nat) : HeadIn [loE] (labelSpell (.north (.lo false .head n))) := by
  unfold loE
  state_tac

/-- The launch port is never under the station heads, after any suffix. -/
theorem lo_not_evenNs (n : Nat) (x : String) :
    ¬ EvenNs (labelSpell (.north (.lo false .head n)) ++ x) := by
  intro h
  exact OwnedG2Split.not_both loE_sep ((lo_headIn n).append x) h

/-- Unfold an even spelling, substitute the state-name root, fold the literal prefix, peel. -/
macro "even_ns_tac" hr:ident : tactic =>
  `(tactic| (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
      paritySpell, guidePortSpell, resetKeySpell]
             simp only [$hr:ident, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
               String.reduceAppend]
             head_tac))

/-- Unfold a north-port spelling whose state is a constructor, fold the literal prefix, peel. -/
macro "even_state_tac" : tactic =>
  `(tactic| (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
      sourceName]
             simp only [toString_zero, toString_one, ↓reduceIte, Bool.false_eq_true,
               ← String.append_assoc, String.reduceAppend]
             head_tac))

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

theorem backwriteIn_ns : EvenNs Q6StructuralEvenStation.backwriteIn :=
  headIn_of_any (by decide)

theorem backwriteResume_ns : EvenNs Q6StructuralEvenStation.backwriteResume :=
  headIn_of_any (by decide)

theorem backwriteEdge_ns (k : Nat) : EvenNs (Q6StructuralEvenStation.backwriteEdge k) := by
  dsimp only [Q6StructuralEvenStation.backwriteEdge]
  head_tac

/-- **The even spelling of an even typed label is the launch port or lies under the station
heads.** -/
theorem evenSpell_split (l : Label) (h : EvenL l) :
    (∃ n, l = .north (.lo false .head n)) ∨ EvenNs (Q6StructuralEvenStation.evenSpell l) := by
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
    · show EvenNs (labelSpell (.guide false s .entrance))
      even_ns_tac hr
    · rename_i i
      show EvenNs (labelSpell (.guide false s (.edge i)))
      even_ns_tac hr
    · show EvenNs (labelSpell (.guide false s .fork))
      even_ns_tac hr
  | resetStart p key =>
    replace h : p = false := h
    subst h
    right
    cases key with
    | complete =>
      show EvenNs (labelSpell (.resetStart false .complete))
      exact headIn_of_any (by decide)
    | dormant s =>
      obtain ⟨r, hr⟩ := sourceName_stem s
      show EvenNs (labelSpell (.resetStart false (.dormant s)))
      even_ns_tac hr
  | doubleIn p s b =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    show EvenNs (labelSpell (.doubleIn false s b))
    even_ns_tac hr
  | doubleOut p s b =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    show EvenNs (labelSpell (.doubleOut false s b))
    even_ns_tac hr
  | doubleEdge p s b i =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    show EvenNs (labelSpell (.doubleEdge false s b i))
    even_ns_tac hr
  | markIn p s =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    show EvenNs (labelSpell (.markIn false s))
    even_ns_tac hr
  | markEdge p s i =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    show EvenNs (labelSpell (.markEdge false s i))
    even_ns_tac hr
  | backwriteIn => exact Or.inr backwriteIn_ns
  | backwriteEdge i => exact False.elim h
  | backwriteResume => exact Or.inr backwriteResume_ns

/-! ## 3. The station walk -/

/-- **A label predicate closed over the even typed spellings and the three detour labels
holds on every face label of every even station piece.** -/
theorem stationPiece_cases (P : String → Prop)
    (htyped : ∀ l : Label, EvenL l → P (Q6StructuralEvenStation.evenSpell l))
    (hin : P Q6StructuralEvenStation.backwriteIn)
    (hres : P Q6StructuralEvenStation.backwriteResume)
    (hedge : ∀ k, P (Q6StructuralEvenStation.backwriteEdge k))
    (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 String)
    (hm : (q, t) ∈ Q6StructuralEvenStation.stationPiece s b)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : P ℓ := by
  have hsp : ∀ {t0 : PhysicalTile 3 Label}, AllEven t0 →
      Q6StructuralEvenStation.spellTile t0 e = some ℓ → P ℓ := by
    intro t0 ht0 hs
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact htyped l (ht0 e l hl)
  simp only [Q6StructuralEvenStation.stationPiece, List.mem_append] at hm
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
    · unfold Q6StructuralStation.patchedGuidePiece at hg
      obtain ⟨⟨q1, t1⟩, hm1, he⟩ := List.mem_map.mp hg
      cases he
      exact firstGuide_even s b _ (guide_even _ _ hm1)
    · rw [List.mem_singleton] at hf
      cases hf
      exact fork_even s b

/-- The same for the stock of the even station family. -/
theorem station_cases (P : String → Prop)
    (htyped : ∀ l : Label, EvenL l → P (Q6StructuralEvenStation.evenSpell l))
    (hin : P Q6StructuralEvenStation.backwriteIn)
    (hres : P Q6StructuralEvenStation.backwriteResume)
    (hedge : ∀ k, P (Q6StructuralEvenStation.backwriteEdge k))
    (t : PhysicalTile 3 String) (ht : t ∈ Q6StructuralEvenStation.family.stock)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : P ℓ := by
  change t ∈ Q6StructuralEvenStation.recipe.family.stock at ht
  rw [Q6StructuralIndex.Recipe.family_stock,
    Q6StructuralIndex.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  let cell := (Q6StructuralEvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Q6StructuralEvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact stationPiece_cases P htyped hin hres hedge i.1.1 i.1.2 cell.1 cell.2 hm e ℓ h

/-- **Every face label of an even station tile is the launch port `lo e head n` or lies under
the station heads.** -/
theorem station_label (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralEvenStation.family.stock) (e : Direction 3) (ℓ : String)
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

end Tile.Section4.Round3.R5StarQ6EvenStationHeads

#print axioms Tile.Section4.Round3.R5StarQ6EvenStationHeads.loE_sep
#print axioms Tile.Section4.Round3.R5StarQ6EvenStationHeads.lo_not_evenNs
#print axioms Tile.Section4.Round3.R5StarQ6EvenStationHeads.evenSpell_split
#print axioms Tile.Section4.Round3.R5StarQ6EvenStationHeads.station_cases
#print axioms Tile.Section4.Round3.R5StarQ6EvenStationHeads.station_label
