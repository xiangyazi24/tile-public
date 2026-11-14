/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarHeadEvenFStem

@[expose] public section


/-! Structural TRAVEL/DELAY walks adapted from the pinned
OwnedFamFTrv source; the even LN leaf now retains its T/D state root.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Tile.Section4.Round3.R5StarHeadEvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4

namespace SourceRoots

/-- The source TRAVEL grammar begins with TRV, for every semantic state. -/
theorem trv_ssn (s : TravelTrvR5Control.State) :
    ∃ r, TravelTrvR5Control.sourceStateName s = "TRV" ++ r := by
  unfold TravelTrvR5Control.sourceStateName
  generalize TravelTrvR5Control.stateName s = n
  cases n with
  | q c =>
    refine ⟨".q" ++ toString c, ?_⟩
    show "TRV.q" ++ toString c = _
    simp only [← String.append_assoc, String.reduceAppend]
  | header m =>
    cases m
    all_goals first
      | exact ⟨".HD", by
          change "TRV.HD" = "TRV" ++ ".HD"
          simp only [String.reduceAppend]⟩
      | exact ⟨".HT", by
          change "TRV.HT" = "TRV" ++ ".HT"
          simp only [String.reduceAppend]⟩
  | final k =>
    refine ⟨".END." ++ TravelTrvR5Control.renderFinalKey k, ?_⟩
    show "TRV.END." ++ TravelTrvR5Control.renderFinalKey k = _
    simp only [← String.append_assoc, String.reduceAppend]

/-- The source DELAY grammar begins with DLY, without a driver-state table check. -/
theorem dly_ssn (s : DelayStructuralControl.DState) :
    ∃ r, DelayStructuralControl.stateName s = "DLY." ++ r := by
  obtain ⟨v, hv⟩ := s
  cases v with
  | idle phase =>
    refine ⟨"I" ++ toString phase.val, ?_⟩
    show "DLY.I" ++ toString phase.val = _
    simp only [← String.append_assoc, String.reduceAppend]
  | output phase first held seen =>
    refine ⟨"O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      DelayStructuralControl.bitName held ++ "s" ++ DelayStructuralControl.bitName seen, ?_⟩
    show "DLY.O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      DelayStructuralControl.bitName held ++ "s" ++ DelayStructuralControl.bitName seen = _
    simp only [← String.append_assoc, String.reduceAppend]

end SourceRoots

namespace FTrv

/-! ## Tiles and placed lists all of whose labels have a stem -/

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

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

/-! ## Shared north17 leaves: DELAY ports and the TDM/TDN station labels -/

section Shared

/-- Reduce the closed parity tests of the DELAY state spelling. -/
macro "eh_dly_fold" hr:ident : tactic =>
  `(tactic| (simp only [$hr:ident, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
      Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; eh_np_stem_tac))

/-- Every DELAY north17 station port: parity, then the state-name root `DLY.`. -/
theorem dly_north_stem (μ : DelayStructuralControl.Mode)
    (port : DelayStructuralCore.NorthPort) :
    Stem (DelayStructuralNorthSpelling.spell μ port) := by
  cases port with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := SourceRoots.dly_ssn s
    cases p <;>
      (dsimp only [DelayStructuralNorthSpelling.spell, DelayStructuralNorthSpelling.portSpell,
        DelayStructuralNorthSpelling.northBase, DelayStructuralControl.sourceStateName,
        DelayStructuralWestSpelling.paritySpell]
       eh_dly_fold hr)
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    obtain ⟨r, hr⟩ := SourceRoots.dly_ssn c
    cases p <;>
      (dsimp only [DelayStructuralNorthSpelling.spell, DelayStructuralNorthSpelling.portSpell,
        DelayStructuralNorthSpelling.northBase, DelayStructuralNorthSpelling.transitionTuple,
        DelayStructuralControl.sourceStateName, DelayStructuralWestSpelling.paritySpell]
       eh_dly_fold hr)

theorem dly_lo_stem (μ p s) (n : Nat) :
    Stem (DelayStructuralNorthSpelling.spell μ (.lo p s n)) := dly_north_stem _ _

theorem tdm_passName_root (j : TdmStructuralCore.Pass) :
    ∃ r, TdmStructuralCore.passName j = "T" ++ r :=
  ⟨"DM." ++ toString (j.val + 1), by
    unfold TdmStructuralCore.passName
    rw [← String.append_assoc, show ("T" ++ "DM." : String) = "TDM." by simp only [String.reduceAppend]]⟩

/-- A TDM station label: `north17[base,<family>[<parity>,<parity>:kTDM.…`. -/
theorem tdm_baseLab_stem (μ : TdmStructuralCore.Mode) (family : String)
    (j : TdmStructuralCore.Pass) (p : TdmStructuralCore.Parity) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (TdmStructuralNorth.baseLab μ family
      (TdmStructuralCore.parityName p :: TdmStructuralNorth.stateName j p :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head2 (TdmStructuralCore.parityName p)
    (TdmStructuralNorth.stateName j p) fields
  obtain ⟨t, ht⟩ := tdm_passName_root j
  unfold TdmStructuralNorth.baseLab TdmStructuralNorth.rawLab TdmStructuralCore.modeSpell
  rw [hr]
  apply Stem.append
  cases p
  · have h := (Stem.lit he).append (t ++ r ++ "]" ++ "]]")
    have e : ("[e,e:kT" : String) = "[" ++ ("e" ++ ("," ++ ("e" ++ (":k" ++ "T")))) := by
      simp only [String.reduceAppend]
    simpa only [TdmStructuralCore.parityName, TdmStructuralNorth.stateName, ht,
      Bool.false_eq_true, ↓reduceIte, e, String.append_assoc] using h
  · have h := (Stem.lit ho).append (t ++ r ++ "]" ++ "]]")
    have e : ("[o,o:kT" : String) = "[" ++ ("o" ++ ("," ++ ("o" ++ (":k" ++ "T")))) := by simp only [String.reduceAppend]
    simpa only [TdmStructuralCore.parityName, TdmStructuralNorth.stateName, ht, ↓reduceIte, e,
      String.append_assoc] using h

theorem tdm_localLab_stem (j : TdmStructuralCore.Pass) (μ : TdmStructuralCore.Mode)
    (p : TdmStructuralCore.Parity) (family : String) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (TdmStructuralNorth.localLab j μ p family fields) :=
  tdm_baseLab_stem μ family j p fields he ho

theorem tdm_transitionLab_stem (j : TdmStructuralCore.Pass) (μ : TdmStructuralCore.Mode)
    (p : TdmStructuralCore.Parity) (b : Bool) (family : String) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (TdmStructuralNorth.transitionLab j μ p b family fields) :=
  tdm_baseLab_stem μ family j p _ he ho

theorem tdm_lo_stem (j : TdmStructuralCore.Pass) (μ : TdmStructuralCore.Mode)
    (p : TdmStructuralCore.Parity) (k : Nat) : Stem (TdmStructuralNorth.lo j μ p k) :=
  tdm_localLab_stem j μ p "lo" _ (by eh_pre_tac) (by eh_pre_tac)

end Shared

/-! ## TRAVEL label spellings -/

section TRV

open TravelTrvR5Spelling TravelTrvR5Route

/-- Unfolded TRAVEL spelling: substitute the state-name root, fold the literals, peel. -/
macro "eh_trv_fold" hr:ident : tactic =>
  `(tactic| (simp only [$hr:ident, ↓reduceIte, ← String.append_assoc,
      String.reduceAppend]; eh_np_stem_tac))

/-- Every north17 station port of TRAVEL: parity, then the state-name root `TRV`. -/
theorem trv_northPort_stem (g : NorthPort) : Stem (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := SourceRoots.trv_ssn s
    cases p <;>
      (dsimp only [northPortSpell, northBase, TravelTrvR5Spelling.sourceStateName, paritySpell]
       eh_trv_fold hr)
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    obtain ⟨r, hr⟩ := SourceRoots.trv_ssn c
    cases p <;>
      (dsimp only [northPortSpell, northBase, transitionTuple,
        TravelTrvR5Spelling.sourceStateName, paritySpell]
       eh_trv_fold hr)

theorem trv_lo_stem (p s) (n : Nat) :
    Stem (TravelTrvR5Spelling.northPortSpell (.lo p s n)) := trv_northPort_stem _

/-- Every TRAVEL guide port: parity, then the state-name root. -/
theorem trv_guidePort_stem (p : Parity) (next : TravelTrvR5Control.State)
    (g : GuidePort) : Stem (guidePortSpell p next g) := by
  obtain ⟨r, hr⟩ := SourceRoots.trv_ssn next
  cases g <;> cases p <;> (dsimp only [guidePortSpell, paritySpell]; eh_trv_fold hr)

/-- Every TRAVEL route key name begins with `TRV`. -/
theorem trv_keyName_root (k : TravelTrvR5Key.Key) :
    ∃ r, TravelTrvR5Key.keyName k = "TRV" ++ r := by
  cases k with
  | contD => exact ⟨"cD", by simp [TravelTrvR5Key.keyName]⟩
  | contT => exact ⟨"cT", by simp [TravelTrvR5Key.keyName]⟩
  | nextD => exact ⟨"nD", by simp [TravelTrvR5Key.keyName]⟩
  | nextT => exact ⟨"nT", by simp [TravelTrvR5Key.keyName]⟩
  | delayD => exact ⟨"dlyD", by simp [TravelTrvR5Key.keyName]⟩
  | delayT => exact ⟨"dlyT", by simp [TravelTrvR5Key.keyName]⟩
  | tdmD => exact ⟨"tdmD", by simp [TravelTrvR5Key.keyName]⟩
  | tdmT => exact ⟨"tdmT", by simp [TravelTrvR5Key.keyName]⟩
  | tdn0 => exact ⟨"tdn0", by simp [TravelTrvR5Key.keyName]⟩
  | tdn1 => exact ⟨"tdn1", by simp [TravelTrvR5Key.keyName]⟩
  | tdn3 => exact ⟨"tdn3", by simp [TravelTrvR5Key.keyName]⟩

/-- The station reset start: the token is a `TRV…` key, `dormant-bad`, or `dormant-TRV…`. -/
theorem trv_resetStartSpell_stem (p : Parity) (s : TravelTrvR5Control.State) :
    Stem (resetStartSpell p s) := by
  obtain ⟨r, hr⟩ := SourceRoots.trv_ssn s
  cases p
  · dsimp only [resetStartSpell, paritySpell]
    eh_fold_stem
  · dsimp only [resetStartSpell, paritySpell, resetTokenSpell]
    split
    · rename_i key _
      obtain ⟨t, ht⟩ := trv_keyName_root key
      eh_trv_fold ht
    · eh_fold_stem
    · eh_trv_fold hr

theorem trv_resetStart_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (resetStart p k) := by
  obtain ⟨t, ht⟩ := trv_keyName_root k
  cases p <;> (dsimp only [resetStart, paritySpell]; eh_trv_fold ht)

/-- A keyed route label stems as soon as its `c43-r1-<family>` head does. -/
theorem trv_routeLabel_stem (k : TravelTrvR5Key.Key) (family : String)
    (fields : List String) (h : Pre ("c43-r1-" ++ family)) :
    Stem (routeLabel k family fields) := by
  simp only [routeLabel, keyed, ← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

/-- A keyed route label of the family `edge` stems at its first field. -/
theorem trv_routeLabel_stem1 (k : TravelTrvR5Key.Key) (family f0 : String)
    (fields : List String) (h : Pre ("c43-r1-" ++ family ++ "[" ++ f0)) :
    Stem (routeLabel k family (f0 :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head f0 fields
  simp only [routeLabel, keyed, hr, ← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem trv_tailEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Nat) :
    Stem (tailEdge p k i) := trv_routeLabel_stem1 _ _ _ _ (by eh_pre_tac)
theorem trv_tailFork_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (tailFork p k) := trv_routeLabel_stem _ _ _ (by eh_pre_tac)
theorem trv_lowerStart_stem (p : Parity) (k : TravelTrvR5Key.Key) (b : Bool) :
    Stem (lowerStart p k b) := trv_routeLabel_stem _ _ _ (by eh_pre_tac)
theorem trv_lowerEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (b : Bool) (i : Nat) :
    Stem (lowerEdge p k b i) := trv_routeLabel_stem1 _ _ _ _ (by eh_pre_tac)
theorem trv_westIn_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (westIn p k) := trv_routeLabel_stem _ _ _ (by eh_pre_tac)
theorem trv_westEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Nat) :
    Stem (westEdge p k i) := trv_routeLabel_stem1 _ _ _ _ (by eh_pre_tac)
theorem trv_westArrive_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (westArrive p k) := trv_routeLabel_stem _ _ _ (by eh_pre_tac)
theorem trv_upperStart_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (upperStart p k) := trv_routeLabel_stem _ _ _ (by eh_pre_tac)
theorem trv_headEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Nat) :
    Stem (headEdge p k i) := trv_routeLabel_stem1 _ _ _ _ (by eh_pre_tac)

/-- A TDN launch `lo[<parity>,<parity>:kTDN.<pass>,3]`. -/
theorem trv_tdnLaunch_stem (q : Parity) (n : Nat) : Stem (tdnLaunch q n) := by
  cases q <;> (dsimp only [tdnLaunch, paritySpell]; eh_fold_stem)

/-- Every receiver launch (TRV, DELAY, TDM, TDN) is a north17 `lo` port of that machine. -/
theorem trv_nextLaunch_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (nextLaunch p k) := by
  cases k <;> (dsimp only [nextLaunch, trvLaunch, delayLaunch, tdmLaunch]; try simp only []) <;>
  first
    | with_reducible exact trv_lo_stem _ _ _
    | with_reducible exact dly_lo_stem _ _ _ _
    | with_reducible exact tdm_lo_stem _ _ _ _
    | with_reducible exact trv_tdnLaunch_stem _ _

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
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    TileStem (serialTile xs producer incoming edge finalPort i) := by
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
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    AllStem (serialPiece xs producer incoming edge finalPort) := by
  unfold serialPiece
  exact allStem_map _ _ (fun i _ =>
    trv_serialTile_stem xs producer incoming edge finalPort i hin hedge hfin)

theorem trv_twoTile_stem (a b : String) (ha : Stem a) (hb : Stem b) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = xm then some b else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_westTile_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Fin 30) :
    TileStem (westTile p k i) := by
  unfold westTile
  apply trv_twoTile_stem
  · split
    · exact trv_westIn_stem _ _
    · exact trv_westEdge_stem _ _ _
  · split
    · exact trv_westEdge_stem _ _ _
    · exact trv_westArrive_stem _ _

theorem trv_threeTile_stem (a b c : String) (ha : Stem a) (hb : Stem b) (hc : Stem c) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = zm then some b
      else if e = zp then some c else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

/-- Every placed tile of a TRAVEL keyed return route has only stemmed labels. -/
theorem trv_routePiece_stem (p : Parity) (k : TravelTrvR5Key.Key) (n0 : Fin 5) :
    AllStem (routePiece p k n0) := by
  unfold routePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_
  · unfold tailPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_resetStart_stem p k)
      (trv_tailEdge_stem p k) (by intro d g h; cases h; exact trv_tailFork_stem p k)
  · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_tailFork_stem p k)
      (trv_lowerStart_stem p k true) (trv_upperStart_stem p k)) allStem_nil
  · apply allStem_flatMap
    intro j _
    unfold segmentPiece
    dsimp only
    refine allStem_append (allStem_append ?_ ?_) ?_
    · unfold lowerPiece
      exact trv_serialPiece_stem _ _ _ _ _ (trv_lowerStart_stem p k _)
        (trv_lowerEdge_stem p k _) (by intro d g h; cases h; exact trv_westIn_stem p k)
    · unfold westPiece
      exact allStem_map _ _ (fun i _ => trv_westTile_stem p k i)
    · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_westArrive_stem p k)
        (trv_lowerStart_stem p k false) (trv_upperStart_stem p k)) allStem_nil
  · unfold headPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_upperStart_stem p k)
      (trv_headEdge_stem p k) (by intro d g h; cases h; exact trv_nextLaunch_stem p k)

end TRVRoute

/-- **TRAVEL face labels are stemmed.**  Every face label generated by the
frame-zero TRAVEL family (stations and the eleven keyed return routes)
begins with a separating literal stem.  Proof: a station or route index
names a placed tile of `stationPiece` / `routePiece`, and every placed tile
of those lists has only stemmed labels (`trv_stationPiece_stem`,
`trv_routePiece_stem`). -/
theorem trv_stem :
    Tile.Section4.U4.TravelTrvR5Family.trvFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  have ht : Tile.Section4.U4.TravelTrvR5Family.trvFamily.gen i ∈
      Tile.Section4.U4.TravelTrvR5Family.trvFamily.stock := Family.mem_stock.mpr ⟨i, rfl⟩
  generalize Tile.Section4.U4.TravelTrvR5Family.trvFamily.gen i = t at ht h
  rcases (TravelTrvR5Family.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨p, u, b, q, hm⟩ := (TravelTrvR5Station.mem_stationFamily_stock_iff t).mp hs
    exact trv_stationPiece_stem p u b (q, t) hm e l h
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hr
    exact trv_routePiece_stem i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt) e l h

/-! ## DELAY labels -/

section DLY

open DelayStructuralCore

/-- Every DELAY label is spelled (after frame tagging) with a separated literal head: north17
station ports and guide ports through the parity to the root `DLY.`, reset starts to the
token initial (`DLY…`, `INVALID…`), west-chain and route ports at the family, the unused
excursion fallback, and the gate base `lo[<parity>,<parity>:kTRV.H`. -/
theorem delay_taggedSpell_stem (a : DelayStructuralCore.Label) :
    Stem (FamilyF0DelayTagged.taggedSpell a).1 := by
  cases a with
  | north μ port =>
    dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell]
    exact dly_north_stem _ _
  | guide μ p next port =>
    obtain ⟨r, hr⟩ := SourceRoots.dly_ssn next
    cases port <;> cases p <;>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell,
        DelayStructuralNorthSpelling.guidePortSpell, DelayStructuralWestSpelling.paritySpell,
        DelayStructuralStateView.stateName]
       eh_dly_fold hr)
  | excursion μ p k port =>
    dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell]
    exact Stem.lit (by eh_stem_lit)
  | resetStart μ p token =>
    cases p
    · dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell,
        DelayStructuralNorthSpelling.resetStartSpell, DelayStructuralWestSpelling.paritySpell]
      eh_fold_stem
    · cases token with
      | live key =>
        cases key <;>
          (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell,
            DelayStructuralNorthSpelling.resetStartSpell,
            DelayStructuralWestSpelling.paritySpell,
            DelayStructuralNorthSpelling.resetTokenSpell, DelayStructuralWestSpelling.keySpell]
           eh_fold_stem)
      | dormant state =>
        dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell,
          DelayStructuralNorthSpelling.resetStartSpell,
          DelayStructuralWestSpelling.paritySpell,
          DelayStructuralNorthSpelling.resetTokenSpell]
        split
        · split <;> eh_fold_stem
        · eh_fold_stem
  | west g =>
    obtain ⟨μ, p, k, port⟩ := g
    cases port <;>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell,
        DelayStructuralWestSpelling.spell, DelayStructuralWestSpelling.portSpell]
       eh_fold_stem)
  | route μ p k port =>
    cases port <;>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell,
        DelayStructuralSpelling.routeSpell, DelayStructuralSpelling.routePortSpell]
       eh_fold_stem)
  | gate μ p =>
    cases p <;>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, FamilyF0DelayTagged.gateBase,
        DelayStructuralWestSpelling.paritySpell]
       eh_fold_stem)

end DLY

/-- **DELAY face labels are stemmed.**  Every face label of the native DELAY
family, spelled through the frame-tagged `taggedSpell`, begins with a
separating literal stem; in fact this holds for every DELAY label
constructor (`delay_taggedSpell_stem`). -/
theorem delay_stem :
    Tile.Section4.U4.DelayStructuralInventory.delayFamily.FaceLabelsIn
      (fun _ a => Stem (Tile.Section4.U4.FamilyF0DelayTagged.taggedSpell a).1) :=
  fun _ _ a _ => delay_taggedSpell_stem a


/-- Every tagged DELAY constructor excludes any independently framed even HEAD output. -/
theorem delay_rendered_ne_evenHead (a : DelayStructuralCore.Label) (j k : Fin 4) :
    FamilyF0TaggedCore.render
      ((FrameAction.standard String).rotLabel j (FamilyF0DelayTagged.taggedSpell a)) ≠
      FrozenFrames.label k evenHead :=
  render_rotated_ne j k _ (delay_taggedSpell_stem a)

/-- Every actual TRAVEL face excludes the even HEAD output in any independent frame. -/
theorem trv_rendered_ne_evenHead
    (i : TravelTrvR5Family.trvFamily.Index) (e : Direction 3) (s : String)
    (hs : TravelTrvR5Family.trvFamily.gen i e = some s) (j k : Fin 4) :
    FamilyF0TaggedCore.render
      ((FrameAction.standard String).rotLabel j (FrameAction.tag0 String s)) ≠
      FrozenFrames.label k evenHead :=
  render_rotated_ne j k _ (trv_stem i e s hs)

end FTrv

end Tile.Section4.Round3.R5StarHeadEvenFExclusion

#print axioms Tile.Section4.Round3.R5StarHeadEvenFExclusion.FTrv.trv_stem
#print axioms Tile.Section4.Round3.R5StarHeadEvenFExclusion.FTrv.delay_stem

