/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedStation
import Tile.Construction.Prefix.NorthStationHeads

/-!
# The spelled odd station labels: the two `head` launch ports against the rest

`fine_split`: a label of the fine odd grammar (`Tile.Construction.Family.OwnedStation.FineL`) is

* the port `lo o head n` (spelled under `loH = …lo[o,o:kQ6SER.HEAD,`), or
* the port `ln o head 0` (spelled under `ln0H = …ln[o,o:kQ6SER.HEAD,0`), or
* spelled under one of the heads `Hrest`: the earlier draft's `oddHeads` with the two coarse heads
  `…lo[o,o:kQ6SER.` / `…ln[o,o:kQ6SER.` replaced by the state initials other than `H`
  (`B`, `D`, `M`, `A`, `P`, `E`) and by `…ln[o,o:kQ6SER.HEAD,1`.

`loH` and `ln0H` are prefix-incomparable with every head of `Hrest` and with each other
(`loH_sep`, `ln0H_sep`).  This is the spelling injectivity at the two literals
`lo[o,o:kQ6SER.HEAD,3]` and `ln[o,o:kQ6SER.HEAD,0]` in the only form its consumers use: a fine
label whose spelling begins with `loH` is `lo o head n` (`lo_of_headIn`), one beginning with
`ln0H` is `ln o head 0` (`ln0_of_headIn`).

Structural: one case per constructor of the label grammar and per constructor of the state
type; nothing is enumerated.  No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamOddHeads
open Tile.Construction.Family.OwnedStation
open Tile.Construction.Prefix.State
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling

/-- The head of the launch port `lo o head n`. -/
def loH : String := "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,"

/-- The head of the reader port `ln o head 0`. -/
def ln0H : String := "c43-r1-north[north17[base,ln[o,o:kQ6SER.HEAD,0"

/-- The heads of every other fine odd station label. -/
def Hrest : List String :=
  ["c43-r1-north[north17[base,bi[o,o:kQ6SER.",
   "c43-r1-north[north17[base,cp[o,o:kQ6SER.",
   "c43-r1-north[north17[base,branch[o,o:kQ6SER.",
   "c43-r1-north[north17[base,q[o,o:kQ6SER.",
   "c43-r1-north[north17[base,d[o,o:kQ6SER.",
   "c43-r1-north[north17[base,sa[o,o:kQ6SER.",
   "c43-r1-north[north17[base,store[o,o:kQ6SER.",
   "c43-r1-north[north17[base,np[o,o:kQ6SER.",
   "c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
   "c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
   "c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
   "c43-r1-north[north17[base,return[o,o:kQ6SER.",
   "c43-r1-north[north17[bridge,o,o:kQ6SER.",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.B",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.D",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.M",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.A",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.P",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.E",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.B",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.D",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.M",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.A",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.P",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.E",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.HEAD,1",
   "z9-down[z9-down[c43-r1-north[north17[base,lo[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,ln[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,bi[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,cp[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,branch[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,q[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,d[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,sa[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,store[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,np[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,return[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[bridge,o,o:kQ6SER.",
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

/-- `Hrest` is the grammar list `Tile.Construction.Prefix.NorthStationHeads.HrestL`: the one
comparison of the literal list with its grammar. -/
theorem Hrest_toList : Hrest.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.HrestL := by
  decide +kernel

theorem loH_charSep : ∀ c ∈ ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL,
    ¬ loH.toList <+: c ∧ ¬ c <+: loH.toList := by
  decide +kernel

theorem ln0H_charSep : ∀ c ∈ loH.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL,
    ¬ ln0H.toList <+: c ∧ ¬ c <+: ln0H.toList := by
  decide +kernel

theorem loH_sep : Sep loH (ln0H :: Hrest) :=
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep
      (Tile.Construction.Prefix.NorthStationHeads.map_cons_toList Hrest_toList ln0H)
    loH_charSep

theorem ln0H_sep : Sep ln0H (loH :: Hrest) :=
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep
      (Tile.Construction.Prefix.NorthStationHeads.map_cons_toList Hrest_toList loH)
    ln0H_charSep

theorem toString_zero : toString (0 : Nat) = "0" := rfl

theorem toString_one : toString (1 : Nat) = "1" := rfl

/-- Unfold a north-port spelling whose state is a constructor, fold the literal prefix, peel. -/
macro "state_tac" : tactic =>
  `(tactic| (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
      sourceName]
             simp only [toString_zero, toString_one, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]
             head_tac))

/-- The spelling of the launch port begins with `loH`. -/
theorem lo_headIn (n : Nat) : HeadIn [loH] (labelSpell (.north (.lo true .head n))) := by
  unfold loH
  state_tac

/-- The spelling of the reader port `ln o head 0` begins with `ln0H`. -/
theorem ln0_headIn : HeadIn [ln0H] (labelSpell (.north (.ln true .head ⟨0, by decide⟩))) := by
  unfold ln0H
  state_tac

/-- **The odd north ports**: the launch port, the reader port `ln o head 0`, or a spelling
under `Hrest`. -/
theorem north_split (g : NorthPort) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  cases g with
  | lo p s n =>
    dsimp only [NorthOdd] at h
    subst h
    cases s with
    | head => exact Or.inl ⟨n, rfl⟩
    | _ =>
      right; right
      state_tac
  | ln p s i =>
    dsimp only [NorthOdd] at h
    subst h
    cases s with
    | head =>
      obtain ⟨iv, hi⟩ := i
      have hv : iv = 0 ∨ iv = 1 := by omega
      rcases hv with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · right; right
        state_tac
    | _ =>
      right; right
      state_tac
  | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    dsimp only [NorthOdd] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem s
    right; right
    odd_tac hr
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    dsimp only [NorthOdd] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem c
    right; right
    odd_tac hr

/-- The wrapped odd north ports are spelled under the wrapped heads of `Hrest`. -/
theorem wrapped_headIn (g : NorthPort) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    dsimp only [NorthOdd] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem s
    odd_tac hr
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    dsimp only [NorthOdd] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem c
    odd_tac hr

/-- The tame labels that are not north ports are spelled under `Hrest`. -/
theorem tame_headIn (l : Label) (h : TameL l) (hn : ∀ g, l ≠ .north g) :
    HeadIn Hrest (labelSpell l) := by
  cases l with
  | north g => exact absurd rfl (hn g)
  | downDown l' =>
    cases l' with
    | north g => exact wrapped_headIn g h
    | _ => exact False.elim h
  | entryRoute => exact False.elim h
  | guide p s port =>
    dsimp only [TameL] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem s
    cases port <;> odd_tac hr
  | resetStart p key =>
    dsimp only [TameL] at h
    subst h
    cases key with
    | complete => exact headIn_of_any (by decide)
    | dormant s =>
      obtain ⟨r, hr⟩ := sourceName_stem s
      odd_tac hr
  | doubleIn p s b | doubleOut p s b | doubleEdge p s b i | markIn p s | markEdge p s i =>
    dsimp only [TameL] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem s
    odd_tac hr
  | backwriteIn => exact headIn_of_any (by decide)
  | backwriteEdge i =>
    dsimp only [labelSpell]
    head_tac
  | backwriteResume => exact headIn_of_any (by decide)

/-- **The fine odd labels**: the launch port, the reader port `ln o head 0`, or a spelling
under `Hrest`. -/
theorem fine_split (l : Label) (h : FineL l) :
    (∃ n, l = .north (.lo true .head n)) ∨ l = .north (.ln true .head 0) ∨
      HeadIn Hrest (labelSpell l) := by
  have hnorth : ∀ g, NorthOdd g → (∃ n, Label.north g = .north (.lo true .head n)) ∨
      Label.north g = .north (.ln true .head 0) ∨ HeadIn Hrest (labelSpell (.north g)) := by
    intro g hg
    rcases north_split g hg with ⟨n, rfl⟩ | rfl | h3
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h3)
  rcases h with h | ⟨g, rfl, ho⟩
  · by_cases hn : ∃ g, l = .north g
    · obtain ⟨g, rfl⟩ := hn
      exact hnorth g (tame_odd h)
    · exact Or.inr (Or.inr (tame_headIn l h (fun g hg => hn ⟨g, hg⟩)))
  · exact hnorth g ho

/-- Two heads that are prefix-incomparable cannot both begin the same label. -/
theorem not_both {p : String} {H : List String} (hsep : Sep p H) {ℓ : String}
    (h1 : HeadIn [p] ℓ) (h2 : HeadIn H ℓ) : False := by
  obtain ⟨p', hp', hpre1⟩ := h1
  rcases List.mem_singleton.mp hp' with rfl
  obtain ⟨q, hq, hpre2⟩ := h2
  obtain ⟨hD1, hD2⟩ := hsep q hq
  rcases List.prefix_or_prefix_of_prefix hpre1 hpre2 with h' | h'
  · exact hD1 h'
  · exact hD2 h'

/-- **Spelling injectivity at the launch literal**: a fine label spelled under `loH` is the
launch port. -/
theorem lo_of_headIn {l : Label} (h : FineL l) {x : String}
    (hp : HeadIn [loH] (labelSpell l ++ x)) : ∃ n, l = .north (.lo true .head n) := by
  rcases fine_split l h with h1 | rfl | h3
  · exact h1
  · exact (not_both loH_sep hp
      ((headIn_mono ln0_headIn (fun p hp => by
        rcases List.mem_singleton.mp hp with rfl
        exact List.mem_cons_self)).append x)).elim
  · exact (not_both loH_sep hp
      ((headIn_mono h3 (fun p hp => List.mem_cons_of_mem _ hp)).append x)).elim

/-- **Spelling injectivity at the reader literal**: a fine label spelled under `ln0H` is the
reader port `ln o head 0`. -/
theorem ln0_of_headIn {l : Label} (h : FineL l) {x : String}
    (hp : HeadIn [ln0H] (labelSpell l ++ x)) : l = .north (.ln true .head 0) := by
  rcases fine_split l h with ⟨n, rfl⟩ | h2 | h3
  · exact (not_both ln0H_sep hp
      ((headIn_mono (lo_headIn n) (fun p hp => by
        rcases List.mem_singleton.mp hp with rfl
        exact List.mem_cons_self)).append x)).elim
  · exact h2
  · exact (not_both ln0H_sep hp
      ((headIn_mono h3 (fun p hp => List.mem_cons_of_mem _ hp)).append x)).elim

end Tile.Construction.Family.OwnedSplit

#print axioms Tile.Construction.Family.OwnedSplit.fine_split
#print axioms Tile.Construction.Family.OwnedSplit.lo_of_headIn
#print axioms Tile.Construction.Family.OwnedSplit.ln0_of_headIn
