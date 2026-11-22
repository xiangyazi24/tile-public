/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.PrefixeTypedOff
public import Tile.Construction.Prefix.EvenStation

@[expose] public section


/-!
# The typed even Q6SER station spells no label under a fine odd head

`Tile.Construction.Prefix.EvenStation.stationPiece s b` is the typed generator of the even bit
station (native reader, store, double store, return, LO tail, tail marker, the repaired BACKWRITE
detour, guide and fork), all at parity `e`.

* `EvenL l`: the typed label `l` has parity `e` wherever its constructor carries a parity; a
  `downDown` wrapper occurs only around a north port of parity `e`; there is no `entryRoute`
  (the direct even source undoes that patch) and no typed `backwriteEdge` (the even detour is
  spelled directly, with `backwrite,e,`).
* `evenSpell_off`: the even spelling of such a label is `Off` (no fine odd head, whatever
  follows): one case per constructor, the stem ends at the parity character.
* `station_even` / `station_off`: every face label of every tile of the even station is such a
  label, resp. is `Off`.  The walk follows the generator piece by piece; no station, state or
  tile is enumerated.
* `family_off`: the same for the stock of `Tile.Construction.Prefix.EvenStation.family`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.PrefixeTypedOff
open Tile.Construction.Prefix.State
open Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Store
open Tile.Construction.Prefix.NativeReturn
open Tile.Construction.Prefix.Guide (guidePiece guideTile)
open Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Tail (markerPiece markerTile markerIncoming markerOutgoing)
open Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.Spelling

/-! ## 1. Even typed labels -/

/-- North ports of parity `e`. -/
def NorthEven : NorthPort → Prop
  | .lo p _ _ => p = false
  | .ln p _ _ => p = false
  | .bi p _ => p = false
  | .cp p _ => p = false
  | .branch p _ _ => p = false
  | .q p _ _ => p = false
  | .d p _ _ => p = false
  | .sa p _ _ => p = false
  | .store tr _ => tr.parity = false
  | .northPath tr _ => tr.parity = false
  | .evenJog tr _ => tr.parity = false
  | .evenDrop tr _ => tr.parity = false
  | .oddRepair tr _ => tr.parity = false
  | .returnPath tr _ => tr.parity = false
  | .bridge tr _ _ => tr.parity = false

/-- The typed labels of the even station. -/
def EvenL : Label → Prop
  | .north g => NorthEven g
  | .downDown (.north g) => NorthEven g
  | .downDown _ => False
  | .entryRoute => False
  | .guide p _ _ => p = false
  | .resetStart p _ => p = false
  | .doubleIn p _ _ => p = false
  | .doubleOut p _ _ => p = false
  | .doubleEdge p _ _ _ => p = false
  | .markIn p _ => p = false
  | .markEdge p _ _ => p = false
  | .backwriteIn => True
  | .backwriteEdge _ => False
  | .backwriteResume => True

/-! ## 2. Their spelling is `Off` -/

/-- Unfold the spelling by `dsimp`, evaluate the parity, fold the literal stem, and peel. -/
macro "even_tac" : tactic =>
  `(tactic| (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
      paritySpell, guidePortSpell, resetKeySpell]
             try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
               String.reduceAppend]
             off_tac))

/-- **An even north port is spelled outside the fine odd namespace.** -/
theorem north_off (g : NorthPort) (h : NorthEven g) : Off (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    dsimp only [NorthEven] at h
    subst h
    even_tac
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    dsimp only [NorthEven] at h
    subst h
    even_tac

theorem backwriteIn_off : Off Tile.Construction.Prefix.EvenStation.backwriteIn := by
  show Off "c43-r1-Q6SER[backwrite,e,in]"
  off_lit

theorem backwriteResume_off : Off Tile.Construction.Prefix.EvenStation.backwriteResume := by
  show Off "c43-r1-Q6SER[backwrite,e,resume]"
  off_lit

theorem backwriteEdge_off (i : Nat) : Off (Tile.Construction.Prefix.EvenStation.backwriteEdge
    i) := by
  show Off ("c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]")
  off_tac

/-- **The even spelling of an even typed label is outside the fine odd namespace.** -/
theorem evenSpell_off (l : Label) (h : EvenL l) : Off
    (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l with
  | north g => exact north_off g h
  | downDown g =>
    cases g with
    | north g' =>
      show Off ("z9-down[z9-down[" ++ northPortSpell g' ++ "]]")
      exact (north_off g' h).wrap
    | downDown _ => exact False.elim h
    | entryRoute => exact False.elim h
    | guide _ _ _ => exact False.elim h
    | resetStart _ _ => exact False.elim h
    | doubleIn _ _ _ => exact False.elim h
    | doubleOut _ _ _ => exact False.elim h
    | doubleEdge _ _ _ _ => exact False.elim h
    | markIn _ _ => exact False.elim h
    | markEdge _ _ _ => exact False.elim h
    | backwriteIn => exact False.elim h
    | backwriteEdge _ => exact False.elim h
    | backwriteResume => exact False.elim h
  | entryRoute => exact False.elim h
  | guide p s port =>
    replace h : p = false := h
    subst h
    cases port
    · show Off (labelSpell (.guide false s .entrance))
      even_tac
    · rename_i i
      show Off (labelSpell (.guide false s (.edge i)))
      even_tac
    · show Off (labelSpell (.guide false s .fork))
      even_tac
  | resetStart p key =>
    replace h : p = false := h
    subst h
    show Off (labelSpell (.resetStart false key))
    even_tac
  | doubleIn p s b =>
    replace h : p = false := h
    subst h
    show Off (labelSpell (.doubleIn false s b))
    even_tac
  | doubleOut p s b =>
    replace h : p = false := h
    subst h
    show Off (labelSpell (.doubleOut false s b))
    even_tac
  | doubleEdge p s b i =>
    replace h : p = false := h
    subst h
    show Off (labelSpell (.doubleEdge false s b i))
    even_tac
  | markIn p s =>
    replace h : p = false := h
    subst h
    show Off (labelSpell (.markIn false s))
    even_tac
  | markEdge p s i =>
    replace h : p = false := h
    subst h
    show Off (labelSpell (.markEdge false s i))
    even_tac
  | backwriteIn => exact backwriteIn_off
  | backwriteEdge i => exact False.elim h
  | backwriteResume => exact backwriteResume_off

/-! ## 3. The walk through the generator -/

/-- All face labels are even north ports (the raw north17 cells). -/
def PureE (t : PhysicalTile 3 Label) : Prop :=
  ∀ e l, t e = some l → ∃ g, l = .north g ∧ NorthEven g

/-- All face labels are even. -/
def AllEven (t : PhysicalTile 3 Label) : Prop := ∀ e l, t e = some l → EvenL l

/-- Close a `PureE` obligation whose hypothesis is `some (north _) = some l` or
`none = some l`. -/
macro "pure_close" h:ident : tactic =>
  `(tactic| (cases $h:ident <;> exact ⟨_, rfl, rfl⟩))

/-- Close an `AllEven` obligation whose hypothesis is `some _ = some l` or `none = some l`. -/
macro "lab_close" h:ident : tactic =>
  `(tactic| (cases $h:ident <;> first
      | exact rfl
      | exact trivial))

theorem pure_tile2 {d1 d2 : Direction 3} {g1 g2 : NorthPort} (h1 : NorthEven g1)
    (h2 : NorthEven g2) : PureE (tile2 d1 (.north g1) d2 (.north g2)) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h
  · cases h; exact ⟨_, rfl, h1⟩
  · cases h; exact ⟨_, rfl, h2⟩

theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {x : α} {L : List α}
    (h : x ∈ if c then L else []) : x ∈ L := by
  split_ifs at h
  · exact h
  · cases h

/-- A pure tile is even. -/
theorem allEven_of_pure {t : PhysicalTile 3 Label} (ht : PureE t) : AllEven t := by
  intro e l h
  obtain ⟨g, rfl, hg⟩ := ht e l h
  exact hg

/-- The double `downlabel` wrapper of a raw north cell is even. -/
theorem allEven_wrap (s : State) {t : PhysicalTile 3 Label} (ht : PureE t) :
    AllEven (wrapNative s t) := by
  intro e l h
  by_cases hT : hasTail s = true
  · rw [wrapNative, if_pos hT] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := ht e x hx
    exact hg
  · rw [wrapNative, if_neg hT] at h
    obtain ⟨g, rfl, hg⟩ := ht e l h
    exact hg

/-! ### Reader -/

theorem raw_pure (s : State) (b : Bool) (role : Role) : PureE (rawTile false s b role) := by
  intro e l h
  cases role <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;>
    exact ⟨_, rfl, rfl⟩

/-- The patched even reader away from the initial LU cell: no entry route. -/
theorem patched_even (s : State) (b : Bool) (role : Role)
    (hc : ¬ (s = State.head ∧ role = Role.lu)) : AllEven (readerTile false s b role) := by
  intro e l h
  unfold Tile.Construction.Prefix.PrefixStructuralReader.readerTile at h
  split_ifs at h with h1 h2 h3
  · exfalso
    simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h2
    exact hc h2.1
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := raw_pure s b role e x hx
    exact hg
  · obtain ⟨g, rfl, hg⟩ := raw_pure s b role e l h
    exact hg

/-- The direct even reader (native initial LU, patched elsewhere). -/
theorem reader_even (s : State) (b : Bool) (role : Role) :
    AllEven (Tile.Construction.Prefix.EvenStation.reader s b role) := by
  by_cases hc : s = State.head ∧ role = Role.lu
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_pos hc]
    exact allEven_of_pure (raw_pure s b role)
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_neg hc]
    exact patched_even s b role hc

/-! ### Store -/

theorem northRun_pure (s : State) (b : Bool) (i : Fin (northRunCount b (step s b).1)) :
    PureE (northRunTile false s b i) := by
  intro e l h
  simp only [northRunTile, tile2] at h
  split_ifs at h <;> pure_close h

theorem rawStore_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ rawStorePiece false s b) : PureE t := by
  have hh : ∀ a ∈ rawStorePiece false s b, PureE a.2 := by
    simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      evenTerminal, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_nil, List.forall_mem_map, and_true]
    repeat' apply And.intro
    all_goals first
      | exact fun _ he => absurd he List.not_mem_nil
      | (intro i hi; exact northRun_pure s b i)
      | (intro e l hl
         try simp only [startTile, bridgeStartTile, northCornerTile,
           Bool.false_eq_true, ↓reduceIte, tile2] at hl
         split_ifs at hl <;> pure_close hl)
  exact hh (q, t) hm

theorem storeBridge_pure (s : State) (b : Bool) : PureE (storeBridge false s b).2 := by
  intro e l h
  simp only [storeBridge, tile2] at h
  split_ifs at h <;> pure_close h

theorem shiftedStoreTile_pure (s : State) (b : Bool) (q : Position 3)
    {t : PhysicalTile 3 Label} (ht : PureE t) : PureE (shiftedStoreTile false s b q t) := by
  intro e l h
  simp only [shiftedStoreTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | pure_close h

theorem shiftedStore_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedStorePiece false s b, PureE m.2 := by
  intro m hm
  simp only [shiftedStorePiece, List.mem_flatMap] at hm
  obtain ⟨⟨q0, t0⟩, h0, hm⟩ := hm
  have ht0 : PureE t0 := rawStore_pure s b q0 t0 h0
  dsimp only at hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact storeBridge_pure s b
    · rw [List.mem_singleton] at hm
      subst hm
      exact shiftedStoreTile_pure s b q0 ht0
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedStoreTile_pure s b q0 ht0

theorem nativeStore_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeStoreTile false s b q t) := by
  intro e l h
  simp only [nativeStoreTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | lab_close h

/-! ### Double store, return, LO tail -/

theorem double_even (s : State) (b : Bool) :
    ∀ m ∈ Tile.Construction.Prefix.EvenStation.doublePiece s b, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : Tile.Construction.Prefix.EvenStation.doubleTile s b i e = some l := h
  unfold Tile.Construction.Prefix.EvenStation.doubleTile at h
  split_ifs at h <;> lab_close h

theorem returnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) : PureE (returnTile false s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> pure_close h

theorem shiftedReturnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    PureE (shiftedReturnTile false s b i) := by
  intro e l h
  simp only [shiftedReturnTile] at h
  split_ifs at h
  all_goals first
    | exact returnTile_pure s b i e l h
    | pure_close h

theorem returnBridge_pure (s : State) (b : Bool) : PureE (returnBridge false s b).2 := by
  intro e l h
  simp only [returnBridge, tile2] at h
  split_ifs at h <;> pure_close h

theorem shiftedReturn_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedReturnPiece false s b, PureE m.2 := by
  intro m hm
  simp only [shiftedReturnPiece, List.mem_flatMap] at hm
  obtain ⟨i, -, hm⟩ := hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact shiftedReturnTile_pure s b i
    · rw [List.mem_singleton] at hm
      subst hm
      exact returnBridge_pure s b
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedReturnTile_pure s b i

theorem nativeReturn_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeReturnTile false s b q t) := by
  intro e l h
  simp only [nativeReturnTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | lab_close h

theorem loTail_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedLoTail false s b) : PureE t := by
  simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  all_goals exact pure_tile2 (by exact rfl) (by exact rfl)

theorem nativeLo_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeLoTile false s b q t) := by
  intro e l h
  simp only [nativeLoTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | lab_close h

/-! ### Marker, guide, fork -/

theorem marker_even (next : State) : ∀ m ∈ markerPiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : markerTile false next i e = some l := h
  simp only [markerTile, markerIncoming, markerOutgoing] at h
  split_ifs at h <;> lab_close h

theorem guide_even (next : State) : ∀ m ∈ guidePiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : guideTile false next i e = some l := h
  simp only [guideTile] at h
  split_ifs at h <;> lab_close h

theorem firstGuide_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : AllEven t) : AllEven (firstGuideTile false s b q t) := by
  intro e l h
  simp only [firstGuideTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | lab_close h

theorem fork_even (s : State) (b : Bool) : AllEven (forkTile false s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> lab_close h

/-! ### The native block and the station -/

theorem native_even (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ Tile.Construction.Prefix.EvenStation.native s b) : AllEven t := by
  simp only [Tile.Construction.Prefix.EvenStation.native, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r, -, he⟩ := List.mem_map.mp h
    cases he
    exact reader_even s b r
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeStore_even s b q0 (shiftedStore_pure s b _ hm)
  · exact double_even s b _ (mem_ite_nil h)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeReturn_even s b q0 (shiftedReturn_pure s b _ hm)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeLo_even s b q0 (loTail_pure s b q0 t0 hm)

/-- The spelled faces of an even typed tile are `Off`. -/
theorem spellTile_off {t : PhysicalTile 3 Label} (ht : AllEven t) (e : Direction 3)
    (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.spellTile t e = some ℓ) : Off ℓ := by
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  exact evenSpell_off l (ht e l hl)

/-- The three label shapes of the repaired even BACKWRITE detour.  The predicate is a variable,
so that the case dispatch compares label terms only and never unfolds a spelling. -/
theorem detour_cases (P : String → Prop) (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (e : Direction 3)
    (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some ℓ) : P ℓ := by
  unfold Tile.Construction.Prefix.EvenStation.detourTile at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (have he := Option.some.inj h
       subst he
       first
         | exact hin
         | exact hres
         | exact hedge _)

/-- The repaired even BACKWRITE detour is spelled with `backwrite,e,`. -/
theorem detour_off (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (e : Direction 3)
    (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some ℓ) : Off ℓ :=
  detour_cases Off backwriteIn_off backwriteResume_off backwriteEdge_off i e ℓ h

/-- **Every face label of every tile of the typed even station is outside the fine odd
namespace.** -/
theorem station_off (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 String)
    (hm : (q, t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b) (e : Direction 3)
        (ℓ : String)
    (h : t e = some ℓ) : Off ℓ := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine spellTile_off ?_ e ℓ h
    rcases List.mem_append.mp hsource with hn | hn
    · exact native_even s b q0 t0 hn
    · exact marker_even _ _ (mem_ite_nil hn)
  · obtain ⟨i, -, he⟩ := List.mem_map.mp (mem_ite_nil hm)
    cases he
    exact detour_off i e ℓ h
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine spellTile_off ?_ e ℓ h
    rcases List.mem_append.mp hsource with hg | hf
    · unfold patchedGuidePiece at hg
      obtain ⟨⟨q1, t1⟩, hm1, he⟩ := List.mem_map.mp hg
      cases he
      exact firstGuide_even s b _ (guide_even _ _ hm1)
    · rw [List.mem_singleton] at hf
      cases hf
      exact fork_even s b

/-- **The stock of the typed even station family is outside the fine odd namespace.** -/
theorem family_off (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (h : t e = some ℓ) : Off ℓ := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact station_off i.1.1 i.1.2 cell.1 cell.2 hm e ℓ h

end Tile.Construction.Prefix.PrefixeTypedEven

#print axioms Tile.Construction.Prefix.PrefixeTypedEven.evenSpell_off
#print axioms Tile.Construction.Prefix.PrefixeTypedEven.station_off
#print axioms Tile.Construction.Prefix.PrefixeTypedEven.family_off
