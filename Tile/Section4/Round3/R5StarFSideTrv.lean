/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFSideTdm
import Tile.Section4.Round3.R5StarFSideTdn
import Tile.Section4.U4.TravelTrvR5Family

/-!
# F source exclusion against the combined PROBE/reset/CHAIN heads: the TRAVEL component

`trv_source_exclusion`: every face label of the frame-zero TRAVEL family
(`TravelTrvR5Family.trvFamily`: stations and the eleven keyed return routes) satisfies
`OK`, the TRAVEL producer of
`P5TFSourceExclusion.source_ok_of_components`.

The tile and list walk is that of `OwnedFamFTrv`.  The label leaves:

* **stem** (`Stem.ok`): every station north17 port, guide port and reset start is pushed at
  both parities to the state-name root `TRV` (or the reset token `TRV…`, `dormant-bad`,
  `dormant-TRV…`), which separates from the root `PROBE6.` and the tokens `continue`,
  `terminal`, `dormant-PROBE6.` of the heads; the TDN launch separates at `TDN.`.
* **keyed** (`keyed_ok`): the keyed route labels `c43-r1-edge[tail,…]#TRV…` share their prefix
  with the reset heads `HReset`, so they use the unframed nonclosed branch on the literal key
  suffix (`P5TFSourceLeaves.suffix_sourceOK`).
* the DELAY and TDM receiver launches end with their mode letter (`FDly.mode_ok`,
  `FTdm.TdmHard.lo_ok`).

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

/-! Copy of `R5StarFProbeTrv` with the side-tag aware leaf predicate `R5StarFSide.OK`
(`R5StarFSideStems`): keyed suffixes use `suffix_okS`, mode suffixes `mode_okS`. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Tile.Section4.Round3.R5StarFSide

namespace FTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4

/-! ## Tiles and placed lists -/

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every present face label of `t` is `OK`. -/
def TileOK (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → OK l

theorem TileStem.ok {t : PhysicalTile 3 String} (h : TileStem t) : TileOK t :=
  fun e l hl => (h e l hl).ok

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

/-- Every placed tile of `L` has only `OK` face labels. -/
def AllOK (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileOK x.2

theorem allStem_nil : AllStem [] := by intro x hx; simp at hx

theorem allStem_append {a b : List (Position 3 × PhysicalTile 3 String)}
    (ha : AllStem a) (hb : AllStem b) : AllStem (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem allStem_cons {x : Position 3 × PhysicalTile 3 String}
    {l : List (Position 3 × PhysicalTile 3 String)}
    (hx : TileStem x.2) (hl : AllStem l) : AllStem (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hl y h

theorem allStem_map {α : Type} (l : List α)
    (f : α → Position 3 × PhysicalTile 3 String)
    (h : ∀ a ∈ l, TileStem (f a).2) : AllStem (l.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem allStem_flatMap {α : Type} (l : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String))
    (h : ∀ a ∈ l, AllStem (f a)) : AllStem (l.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

theorem allOK_append {a b : List (Position 3 × PhysicalTile 3 String)}
    (ha : AllOK a) (hb : AllOK b) : AllOK (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem allOK_cons {x : Position 3 × PhysicalTile 3 String}
    {l : List (Position 3 × PhysicalTile 3 String)}
    (hx : TileOK x.2) (hl : AllOK l) : AllOK (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hl y h

theorem allOK_nil : AllOK [] := by intro x hx; simp at hx

theorem allOK_map {α : Type} (l : List α)
    (f : α → Position 3 × PhysicalTile 3 String)
    (h : ∀ a ∈ l, TileOK (f a).2) : AllOK (l.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem allOK_flatMap {α : Type} (l : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String))
    (h : ∀ a ∈ l, AllOK (f a)) : AllOK (l.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

/-! ## TRAVEL label spellings -/

section TRV

open TravelTrvR5Spelling TravelTrvR5Route

/-- Every TRAVEL source state name begins with `TRV`. -/
theorem trv_ssn (s : TravelTrvR5Control.State) :
    ∃ r, TravelTrvR5Control.sourceStateName s = "TRV" ++ r := by
  unfold TravelTrvR5Control.sourceStateName
  generalize TravelTrvR5Control.stateName s = n
  cases n with
  | q c =>
    refine ⟨".q" ++ toString c, ?_⟩
    show "TRV.q" ++ toString c = _
    rw [← String.append_assoc, show ("TRV" ++ ".q" : String) = "TRV.q" by decide]
  | header m =>
    cases m
    all_goals first | exact ⟨".HD", by decide⟩ | exact ⟨".HT", by decide⟩
  | final k =>
    refine ⟨".END." ++ TravelTrvR5Control.renderFinalKey k, ?_⟩
    show "TRV.END." ++ TravelTrvR5Control.renderFinalKey k = _
    rw [← String.append_assoc, show ("TRV" ++ ".END." : String) = "TRV.END." by decide]

/-- Unfolded TRAVEL spelling: substitute the state-name root, fold the literals, peel. -/
macro "trv_fold" hr:ident : tactic =>
  `(tactic| (simp only [$hr:ident, ↓reduceIte, ← String.append_assoc,
      String.reduceAppend]; fq_peel))

/-- Every north17 station port of TRAVEL: parity, then the state-name root `TRV`. -/
theorem trv_northPort_stem (g : NorthPort) : Stem (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := trv_ssn s
    cases p <;>
      (dsimp only [northPortSpell, northBase, TravelTrvR5Spelling.sourceStateName, paritySpell]
       trv_fold hr)
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    obtain ⟨r, hr⟩ := trv_ssn c
    cases p <;>
      (dsimp only [northPortSpell, northBase, transitionTuple,
        TravelTrvR5Spelling.sourceStateName, paritySpell]
       trv_fold hr)

/-- Every TRAVEL guide port: parity, then the state-name root. -/
theorem trv_guidePort_stem (p : Parity) (next : TravelTrvR5Control.State)
    (g : GuidePort) : Stem (guidePortSpell p next g) := by
  obtain ⟨r, hr⟩ := trv_ssn next
  cases g <;> cases p <;> (dsimp only [guidePortSpell, paritySpell]; trv_fold hr)

/-- Every TRAVEL route key name begins with `TRV`. -/
theorem trv_keyName_root (k : TravelTrvR5Key.Key) :
    ∃ r, TravelTrvR5Key.keyName k = "TRV" ++ r := by
  cases k with
  | contD => exact ⟨"cD", by decide⟩
  | contT => exact ⟨"cT", by decide⟩
  | nextD => exact ⟨"nD", by decide⟩
  | nextT => exact ⟨"nT", by decide⟩
  | delayD => exact ⟨"dlyD", by decide⟩
  | delayT => exact ⟨"dlyT", by decide⟩
  | tdmD => exact ⟨"tdmD", by decide⟩
  | tdmT => exact ⟨"tdmT", by decide⟩
  | tdn0 => exact ⟨"tdn0", by decide⟩
  | tdn1 => exact ⟨"tdn1", by decide⟩
  | tdn3 => exact ⟨"tdn3", by decide⟩

/-- The station reset start at either parity: the token is a `TRV…` key, `dormant-bad`, or
`dormant-TRV…`. -/
theorem trv_resetStartSpell_stem (p : Parity) (s : TravelTrvR5Control.State) :
    Stem (resetStartSpell p s) := by
  obtain ⟨r, hr⟩ := trv_ssn s
  cases p <;>
    (dsimp only [resetStartSpell, paritySpell, resetTokenSpell]
     split
     · rename_i key _
       obtain ⟨t, ht⟩ := trv_keyName_root key
       trv_fold ht
     · simp only [← String.append_assoc, String.reduceAppend]; fq_peel
     · trv_fold hr)

theorem trv_resetStart_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (resetStart p k) := by
  obtain ⟨t, ht⟩ := trv_keyName_root k
  cases p <;> (dsimp only [resetStart, paritySpell]; trv_fold ht)

/-- The literal key suffix `#TRV…`: last character not `]`, second-to-last not `F`. -/
theorem keySuffix_facts (k : TravelTrvR5Key.Key) :
    2 ≤ ("#" ++ TravelTrvR5Key.keyName k).toList.length ∧
      P5TOwnStrings.penult ("#" ++ TravelTrvR5Key.keyName k) ≠ some 'F' ∧
      P5TOwnStrings.penult ("#" ++ TravelTrvR5Key.keyName k) ≠ some 'e' := by
  cases k <;> decide

/-- **A keyed route label is `OK`** on the unframed nonclosed branch of its key suffix,
whatever its (possibly reset-head) prefix and fields. -/
theorem keyed_ok (k : TravelTrvR5Key.Key) (base : String) : OK (keyed k base) := by
  obtain ⟨h1, h2, h3⟩ := keySuffix_facts k
  unfold keyed
  rw [String.append_assoc]
  exact suffix_okS base _ h1 h2 h3

theorem trv_routeLabel_ok (k : TravelTrvR5Key.Key) (family : String) (fields : List String) :
    OK (routeLabel k family fields) := by
  unfold routeLabel
  exact keyed_ok k _

theorem trv_tailEdge_ok (p : Parity) (k : TravelTrvR5Key.Key) (i : Nat) :
    OK (tailEdge p k i) := trv_routeLabel_ok _ _ _
theorem trv_tailFork_ok (p : Parity) (k : TravelTrvR5Key.Key) :
    OK (tailFork p k) := trv_routeLabel_ok _ _ _
theorem trv_lowerStart_ok (p : Parity) (k : TravelTrvR5Key.Key) (b : Bool) :
    OK (lowerStart p k b) := trv_routeLabel_ok _ _ _
theorem trv_lowerEdge_ok (p : Parity) (k : TravelTrvR5Key.Key) (b : Bool) (i : Nat) :
    OK (lowerEdge p k b i) := trv_routeLabel_ok _ _ _
theorem trv_westIn_ok (p : Parity) (k : TravelTrvR5Key.Key) :
    OK (westIn p k) := trv_routeLabel_ok _ _ _
theorem trv_westEdge_ok (p : Parity) (k : TravelTrvR5Key.Key) (i : Nat) :
    OK (westEdge p k i) := trv_routeLabel_ok _ _ _
theorem trv_westArrive_ok (p : Parity) (k : TravelTrvR5Key.Key) :
    OK (westArrive p k) := trv_routeLabel_ok _ _ _
theorem trv_upperStart_ok (p : Parity) (k : TravelTrvR5Key.Key) :
    OK (upperStart p k) := trv_routeLabel_ok _ _ _
theorem trv_headEdge_ok (p : Parity) (k : TravelTrvR5Key.Key) (i : Nat) :
    OK (headEdge p k i) := trv_routeLabel_ok _ _ _

/-- A TDN launch `lo[<parity>,<parity>:kTDN.<pass>,3]`. -/
theorem trv_tdnLaunch_stem (q : Parity) (n : Nat) : Stem (tdnLaunch q n) := by
  cases q <;> (dsimp only [tdnLaunch, paritySpell]
               simp only [← String.append_assoc, String.reduceAppend]; fq_peel)

/-- Every receiver launch: TRV and TDN launches are stems, DELAY and TDM launches end with
their mode letter. -/
theorem trv_nextLaunch_ok (p : Parity) (k : TravelTrvR5Key.Key) :
    OK (nextLaunch p k) := by
  cases k
  · exact (trv_northPort_stem (.lo p.flip (TravelTrvR5Control.initial .D) 3)).ok
  · exact (trv_northPort_stem (.lo p.flip (TravelTrvR5Control.initial .T) 3)).ok
  · exact (trv_northPort_stem (.lo p.flip (TravelTrvR5Control.initial .D) 3)).ok
  · exact (trv_northPort_stem (.lo p.flip (TravelTrvR5Control.initial .T) 3)).ok
  · exact FDly.mode_ok (DelayStructuralNorthSpelling.portSpell _ ++ "~") _
  · exact FDly.mode_ok (DelayStructuralNorthSpelling.portSpell _ ++ "~") _
  · exact FTdm.TdmHard.lo_ok _ _ _ _
  · exact FTdm.TdmHard.lo_ok _ _ _ _
  · exact (trv_tdnLaunch_stem _ _).ok
  · exact (trv_tdnLaunch_stem _ _).ok
  · exact (trv_tdnLaunch_stem _ _).ok

end TRV

/-! ## TRAVEL station tiles -/

section TRVStation

open TravelTrvR5Spelling TravelTrvR5Control TravelTrvR5Reader TravelTrvR5Store
  TravelTrvR5Return TravelTrvR5Guide TravelTrvR5Station

theorem trv_tile2_stem (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : Stem g₁) (h₂ : Stem g₂) : TileStem (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_readerTile_stem (p : Parity) (s : State) (b : Bool) (r : Role) :
    TileStem (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact trv_northPort_stem _

theorem trv_rawStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (rawStorePiece p s b) := by
  have hn := trv_northPort_stem
  unfold rawStorePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append (allStem_append
    (allStem_cons ?_ allStem_nil) ?_) (allStem_cons ?_ (allStem_cons ?_ allStem_nil)))
    (allStem_map _ _ ?_)) ?_
  · dsimp only [startTile]; split_ifs <;> exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
    · exact allStem_nil
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · intro i _; exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · simp only [oddTerminal]
      repeat (first | exact allStem_nil |
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ‹_› |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    · simp only [evenTerminal]
      repeat (first | exact allStem_nil |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)

theorem trv_changedStoreTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact ht e l h

theorem trv_nativeStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  dsimp only
  apply allStem_flatMap
  intro x hx
  obtain ⟨q, t⟩ := x
  have ht : TileStem t := trv_rawStorePiece_stem p s b _ hx
  dsimp only
  split_ifs
  · exact allStem_cons (trv_tile2_stem _ _ _ _ (trv_northPort_stem _) (trv_northPort_stem _))
      (allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil)
  · exact allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil

theorem trv_returnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact trv_northPort_stem _

theorem trv_changedReturnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact trv_returnTile_stem p s b i e l h

theorem trv_changedLoTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (cases h; exact trv_guidePort_stem _ _ _)
    | exact ht e l h

theorem trv_nativeReturnPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeReturnPiece p s b) := by
  have hn := trv_northPort_stem
  unfold nativeReturnPiece
  refine allStem_append ?_ ?_
  · unfold nativeReturnPath
    dsimp only
    apply allStem_flatMap
    intro i _
    split_ifs
    · exact allStem_cons (trv_changedReturnTile_stem p s b i)
        (allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil)
    · exact allStem_cons (trv_changedReturnTile_stem p s b i) allStem_nil
  · apply allStem_map
    intro x hx
    obtain ⟨q, t⟩ := x
    apply trv_changedLoTile_stem
    have hl : AllStem (if p = .odd then oddLoTail p s b else evenLoTail p s b) := by
      split_ifs
      · simp only [oddLoTail]
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
      · simp only [evenLoTail]
        repeat (first | exact allStem_nil |
          refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    exact hl _ hx

theorem trv_guideTile_stem (p : Parity) (next : State) (i : Fin 63) :
    TileStem (guideTile p next i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact trv_guidePort_stem _ _ _

theorem trv_forkTile_stem (p : Parity) (s : State) (b : Bool) :
    TileStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact trv_guidePort_stem _ _ _
  · exact trv_northPort_stem _
  · exact trv_resetStartSpell_stem _ _

/-- Every placed tile of a TRAVEL station has only stemmed labels. -/
theorem trv_stationPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (stationPiece p s b) := by
  unfold stationPiece nativeStationPiece
  refine allStem_append (allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_)
    (allStem_cons (trv_forkTile_stem p s b) allStem_nil)
  · unfold readerPiece
    exact allStem_map _ _ (fun r _ => trv_readerTile_stem p s b r)
  · exact trv_nativeStorePiece_stem p s b
  · exact trv_nativeReturnPiece_stem p s b
  · unfold guidePiece
    exact allStem_map _ _ (fun i _ => trv_guideTile_stem p _ i)

end TRVStation
/-! ## TRAVEL keyed return routes -/

section TRVRoute

open TravelTrvR5Spelling TravelTrvR5Route

theorem trv_serialTile_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length)
    (hin : OK incoming) (hedge : ∀ n, OK (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → OK g) :
    TileOK (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  cases finalPort with
  | none =>
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
  | some dg =>
    obtain ⟨d₀, g₀⟩ := dg
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hfin d₀ _ rfl)

theorem trv_serialPiece_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : OK incoming) (hedge : ∀ n, OK (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → OK g) :
    AllOK (serialPiece xs producer incoming edge finalPort) := by
  unfold serialPiece
  exact allOK_map _ _ (fun i _ =>
    trv_serialTile_stem xs producer incoming edge finalPort i hin hedge hfin)

theorem trv_twoTile_stem (a b : String) (ha : OK a) (hb : OK b) :
    TileOK (fun e : Direction 3 =>
      if e = xp then some a else if e = xm then some b else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_westTile_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Fin 30) :
    TileOK (westTile p k i) := by
  unfold westTile
  apply trv_twoTile_stem
  · split
    · exact trv_westIn_ok _ _
    · exact trv_westEdge_ok _ _ _
  · split
    · exact trv_westEdge_ok _ _ _
    · exact trv_westArrive_ok _ _

theorem trv_threeTile_stem (a b c : String) (ha : OK a) (hb : OK b) (hc : OK c) :
    TileOK (fun e : Direction 3 =>
      if e = xp then some a else if e = zm then some b
      else if e = zp then some c else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

/-- Every placed tile of a TRAVEL keyed return route has only OK labels. -/
theorem trv_routePiece_stem (p : Parity) (k : TravelTrvR5Key.Key) (n0 : Fin 5) :
    AllOK (routePiece p k n0) := by
  unfold routePiece
  dsimp only
  refine allOK_append (allOK_append (allOK_append ?_ ?_) ?_) ?_
  · unfold tailPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_resetStart_stem p k).ok
      (trv_tailEdge_ok p k) (by intro d g h; cases h; exact trv_tailFork_ok p k)
  · exact allOK_cons (trv_threeTile_stem _ _ _ (trv_tailFork_ok p k)
      (trv_lowerStart_ok p k true) (trv_upperStart_ok p k)) allOK_nil
  · apply allOK_flatMap
    intro j _
    unfold segmentPiece
    dsimp only
    refine allOK_append (allOK_append ?_ ?_) ?_
    · unfold lowerPiece
      exact trv_serialPiece_stem _ _ _ _ _ (trv_lowerStart_ok p k _)
        (trv_lowerEdge_ok p k _) (by intro d g h; cases h; exact trv_westIn_ok p k)
    · unfold westPiece
      exact allOK_map _ _ (fun i _ => trv_westTile_stem p k i)
    · exact allOK_cons (trv_threeTile_stem _ _ _ (trv_westArrive_ok p k)
        (trv_lowerStart_ok p k false) (trv_upperStart_ok p k)) allOK_nil
  · unfold headPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_upperStart_ok p k)
      (trv_headEdge_ok p k) (by intro d g h; cases h; exact trv_nextLaunch_ok p k)

end TRVRoute

theorem trv_stationPiece_ok (p : TravelTrvR5Spelling.Parity) (s : TravelTrvR5Control.State)
    (b : Bool) : AllOK (TravelTrvR5Station.stationPiece p s b) :=
  fun x hx => (trv_stationPiece_stem p s b x hx).ok

end FTrv

/-- **TRAVEL source exclusion.** Every face label of the frame-zero TRAVEL family (stations and
the eleven keyed return routes) meets the combined PROBE/reset/CHAIN source grammar
`SourceOK heads`: a separated literal prefix, or (keyed route labels) an unframed nonclosed
key suffix. -/
theorem trv_source_exclusion :
    Tile.Section4.U4.TravelTrvR5Family.trvFamily.FaceLabelsIn
      (fun _ s => OK s) := by
  intro i e l h
  have ht : Tile.Section4.U4.TravelTrvR5Family.trvFamily.gen i ∈
      Tile.Section4.U4.TravelTrvR5Family.trvFamily.stock :=
    Tile.Section4.U4.Family.gen_mem_stock _ i
  generalize Tile.Section4.U4.TravelTrvR5Family.trvFamily.gen i = t at ht h
  rcases (Tile.Section4.U4.TravelTrvR5Family.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨p, u, b, q, hm⟩ :=
      (Tile.Section4.U4.TravelTrvR5Station.mem_stationFamily_stock_iff t).mp hs
    exact FTrv.trv_stationPiece_ok p u b (q, t) hm e l h
  · obtain ⟨i, rfl⟩ := Tile.Section4.U4.Family.mem_stock.mp hr
    exact FTrv.trv_routePiece_stem i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt) e l h

end Tile.Section4.Round3.R5StarFSide

#print axioms Tile.Section4.Round3.R5StarFSide.trv_source_exclusion
