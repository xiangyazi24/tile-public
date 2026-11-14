/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
# Exact receiver fibres of the original even reader prefix

Adapted from the complete the source analysis-894a50a3 source candidate, pinned to
36074b03ea785bc839637b4154e91614f23e8acf. The seven internal outputs have
singleton fibres in the whole original even station family, for arbitrary
semantic states and read bits. The actual restored HEAD LU is preserved.
No geometry or whole-U* receiver claim is made by this module.
-/
import Tile.Section4.Round3.Q6StructuralEvenRoute
import Tile.Section4.Round3.Q6StructuralReaderSchedule

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralEvenReaderRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralStore Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralStation Q6StructuralGuide
open Q6StructuralEvenStation (reader spellTile evenSpell)
open Q6StructuralReaderSchedule (Edge sourceRole targetRole out)

noncomputable section

/-! The exact seven even query labels. -/

def readerPort (s : State) (b : Bool) : Edge → NorthPort
  | .lu => .ln false s 0
  | .ln => .ln false s 1
  | .pb => .bi false s
  | .bl => .cp false s
  | .en => .branch false s b
  | .branch => .q false s b
  | .back => .d false s b

def readerQuery (s : State) (b : Bool) (k : Edge) : Label :=
  if hasTail s then .downDown (.north (readerPort s b k))
  else .north (readerPort s b k)

private def northKey : NorthPort → Option NorthPort
  | .ln p s i => some (.ln p s i)
  | .bi p s => some (.bi p s)
  | .cp p s => some (.cp p s)
  | .branch p s b => some (.branch p s b)
  | .q p s b => some (.q p s b)
  | .d p s b => some (.d p s b)
  | _ => none

private def readerKey : Label → Option NorthPort
  | .north n => northKey n
  | .downDown l => readerKey l
  | _ => none

private def NoReaderKey (t : PhysicalTile 3 Label) : Prop :=
  ∀ d, (t d).bind readerKey = none

private theorem readerQuery_key (s : State) (b : Bool) (k : Edge) :
    readerKey (readerQuery s b k) = some (readerPort s b k) := by
  cases k <;> unfold readerQuery <;> split_ifs <;> rfl

private theorem readerQuery_spell (s : State) (b : Bool) (k : Edge) :
    evenSpell (readerQuery s b k) =
      Q6StructuralSpelling.labelSpell (readerQuery s b k) := by
  unfold readerQuery
  split_ifs <;> rfl

/-! Restore HEAD first; only then erase the wrapper in a semantic key. -/

private theorem reader_normal (s : State) (b : Bool) (r : Role)
    (d : Direction 3) :
    reader s b r d =
      if hasTail s && !(r == .lu && d = zm) then
        (rawTile false s b r d).map Label.downDown
      else rawTile false s b r d := by
  by_cases hh : s = .head
  · subst s
    by_cases hr : r = .lu
    · subst r
      simp [Q6StructuralEvenStation.reader, readerTile, hasTail]
    · simp [Q6StructuralEvenStation.reader, readerTile, hasTail, hr]
  · simp [Q6StructuralEvenStation.reader, readerTile, hh]

private theorem reader_key_raw (s : State) (b : Bool) (r : Role)
    (d : Direction 3) :
    (reader s b r d).bind readerKey =
      (rawTile false s b r d).bind readerKey := by
  rw [reader_normal]
  split_ifs
  · cases h : rawTile false s b r d <;> simp [h, readerKey]
  · rfl

private theorem reader_output_typed (s : State) (b : Bool) (k : Edge) :
    reader s b (sourceRole k) (out b k) = some (readerQuery s b k) := by
  rw [reader_normal]
  cases k <;> cases b <;> by_cases ht : hasTail s = true <;>
    simp [readerQuery, readerPort, sourceRole, out, rawTile, ht,
      xm, xp, ym, yp, zm, zp]

private theorem reader_input_typed (s : State) (b : Bool) (k : Edge) :
    reader s b (targetRole k) (out b k).opposite =
      some (readerQuery s b k) := by
  rw [reader_normal]
  cases k <;> cases b <;> by_cases ht : hasTail s = true <;>
    simp [readerQuery, readerPort, targetRole, out, rawTile, ht,
      xm, xp, ym, yp, zm, zp, Direction.opposite, AxisSign.opposite]

/-- Explicit query identity for the ACTUAL original even source output. -/
theorem reader_output (s : State) (b : Bool) (k : Edge) :
    spellTile (reader s b (sourceRole k)) (out b k) =
      some (evenSpell (readerQuery s b k)) :=
  (Q6StructuralEvenRoute.spell_face_iff _ _ _).mpr
    (reader_output_typed s b k)

private theorem reader_input (s : State) (b : Bool) (k : Edge) :
    spellTile (reader s b (targetRole k)) (out b k).opposite =
      some (evenSpell (readerQuery s b k)) :=
  (Q6StructuralEvenRoute.spell_face_iff _ _ _).mpr
    (reader_input_typed s b k)

private theorem raw_key_of_face
    (s s' : State) (b b' : Bool) (k : Edge) (r : Role)
    (d : Direction 3)
    (hf : reader s' b' r d = some (readerQuery s b k)) :
    (rawTile false s' b' r d).bind readerKey =
      some (readerPort s b k) := by
  have hk := congrArg (fun v : Option Label => v.bind readerKey) hf
  rw [reader_key_raw] at hk
  simpa only [Option.bind_some, readerQuery_key] using hk

/-! Seven small typed inversions. No semantic state is enumerated. -/

private theorem ln0_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r xm = some (readerQuery s b .lu)) :
    reader s' b' r = reader s b .ln := by
  have hk := raw_key_of_face s s' b b' .lu r xm hf
  cases r <;> cases b' <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

private theorem ln1_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r xm = some (readerQuery s b .ln)) :
    reader s' b' r = reader s b .pb := by
  have hk := raw_key_of_face s s' b b' .ln r xm hf
  cases r <;> cases b' <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

private theorem bi_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r zp = some (readerQuery s b .pb)) :
    reader s' b' r = reader s b .bl := by
  have hk := raw_key_of_face s s' b b' .pb r zp hf
  cases r <;> cases b' <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

private theorem cp_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r xm = some (readerQuery s b .bl)) :
    reader s' b' r = reader s b .en := by
  have hk := raw_key_of_face s s' b b' .bl r xm hf
  cases r <;> cases b' <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

private theorem branch_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r (if b then ym else yp) =
      some (readerQuery s b .en)) :
    reader s' b' r = reader s b .branch := by
  have hk := raw_key_of_face s s' b b' .en r
    (if b then ym else yp) hf
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

private theorem q_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r xp = some (readerQuery s b .branch)) :
    reader s' b' r = reader s b .branchBack := by
  have hk := raw_key_of_face s s' b b' .branch r xp hf
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

private theorem d_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r (if b then ym else yp) =
      some (readerQuery s b .back)) :
    reader s' b' r = reader s b .branchLow := by
  have hk := raw_key_of_face s s' b b' .back r
    (if b then ym else yp) hf
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

private theorem reader_typed_unique
    (s s' : State) (b b' : Bool) (k : Edge) (r : Role)
    (hf : reader s' b' r (out b k).opposite =
      some (readerQuery s b k)) :
    reader s' b' r = reader s b (targetRole k) := by
  cases k with
  | lu => exact ln0_typed_unique s s' b b' r hf
  | ln => exact ln1_typed_unique s s' b b' r hf
  | pb => exact bi_typed_unique s s' b b' r hf
  | bl => exact cp_typed_unique s s' b b' r hf
  | en =>
    cases b <;> exact branch_typed_unique s s' _ b' r hf
  | branch => exact q_typed_unique s s' b b' r hf
  | back =>
    cases b <;> exact d_typed_unique s s' _ b' r hf

/-! No-reader-key preservation on the actual typed nonreader constructors. -/

private theorem tile2_noKey (A B : Direction 3) (l r : Label)
    (hl : readerKey l = none) (hr : readerKey r = none) :
    NoReaderKey (tile2 A l B r) := by
  intro d
  unfold tile2
  split_ifs
  · exact hl
  · exact hr
  · rfl

private theorem wrap_noKey (s : State) (t : PhysicalTile 3 Label)
    (ht : NoReaderKey t) : NoReaderKey (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases h : t d <;> simpa [h, readerKey] using ht d
  · exact ht d

private theorem rawStore_noKey (s : State) (b : Bool) :
    ∀ m ∈ rawStorePiece false s b, NoReaderKey m.2 := by
  intro m hm
  simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte,
    List.append_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with (hstart | hrun) | hterminal
  · rcases hstart with rfl | rfl | rfl
    all_goals exact tile2_noKey _ _ _ _ rfl rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrun
    exact tile2_noKey _ _ _ _ rfl rfl
  · simp only [evenTerminal, List.mem_cons,
      List.not_mem_nil, or_false] at hterminal
    rcases hterminal with rfl | rfl | rfl | rfl | rfl
    all_goals exact tile2_noKey _ _ _ _ rfl rfl

private theorem shiftedStoreTile_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReaderKey t) :
    NoReaderKey (shiftedStoreTile false s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact ht d

private theorem shiftedStore_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ shiftedStorePiece false s b) : NoReaderKey t := by
  unfold shiftedStorePiece at hm
  obtain ⟨⟨q0,t0⟩, hraw, hchoice⟩ := List.mem_flatMap.mp hm
  have ht0 := rawStore_noKey s b (q0,t0) hraw
  dsimp only at hchoice
  split_ifs at hchoice
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchoice
    rcases hchoice with he | he
    · simp only [storeBridge, Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact tile2_noKey _ _ _ _ rfl rfl
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact shiftedStoreTile_noKey s b q0 t0 ht0
  · have he := List.mem_singleton.mp hchoice
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact shiftedStoreTile_noKey s b q0 t0 ht0

private theorem nativeStore_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReaderKey t) :
    NoReaderKey (nativeStoreTile false s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noKey s t ht d

private theorem double_noKey (s : State) (b : Bool) (i : Fin 28) :
    NoReaderKey (Q6StructuralEvenStation.doubleTile s b i) := by
  intro d
  unfold Q6StructuralEvenStation.doubleTile
  split_ifs <;> rfl

private theorem returnTile_noKey (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    NoReaderKey (shiftedReturnTile false s b i) := by
  intro d
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

private theorem shiftedReturn_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ shiftedReturnPiece false s b) : NoReaderKey t := by
  unfold shiftedReturnPiece at hm
  obtain ⟨i, hi, hchoice⟩ := List.mem_flatMap.mp hm
  dsimp only at hchoice
  split_ifs at hchoice
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchoice
    rcases hchoice with he | he
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact returnTile_noKey s b i
    · simp only [returnBridge, Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact tile2_noKey _ _ _ _ rfl rfl
  · have he := List.mem_singleton.mp hchoice
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact returnTile_noKey s b i

private theorem nativeReturn_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReaderKey t) :
    NoReaderKey (nativeReturnTile false s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noKey s t ht d

private theorem shiftedLo_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ shiftedLoTail false s b) : NoReaderKey t := by
  simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals exact tile2_noKey _ _ _ _ rfl rfl

private theorem nativeLo_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReaderKey t) :
    NoReaderKey (nativeLoTile false s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noKey s t ht d

private theorem marker_noKey (next : State) (i : Fin 90) :
    NoReaderKey (Q6StructuralTail.markerTile false next i) := by
  intro d
  unfold Q6StructuralTail.markerTile Q6StructuralTail.markerIncoming
    Q6StructuralTail.markerOutgoing
  split_ifs <;> rfl

private theorem guide_noKey (s : State) (b : Bool)
    (q : Position 3) (i : Fin 63) :
    NoReaderKey (firstGuideTile false s b q
      (guideTile false (step s b).2 i)) := by
  intro d
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

private theorem fork_noKey (s : State) (b : Bool) :
    NoReaderKey (forkTile false s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

/-! String-only detour: boundary APIs plus constant prefixes, not Fin533. -/

private theorem prefix_ne (a c : String) (i : Nat)
    (ha : i < a.toList.length) (hc : i < c.toList.length)
    (hne : a.toList[i]? ≠ c.toList[i]?) (x y : String) :
    a ++ x ≠ c ++ y := by
  intro h
  apply hne
  have hi := congrArg (fun z : String => z.toList[i]?) h
  simpa only [String.toList_append,
    List.getElem?_append_left ha, List.getElem?_append_left hc] using hi

theorem readerQuery_prefix (s : State) (b : Bool) (k : Edge) :
    (∃ suffix, evenSpell (readerQuery s b k) =
      "c43-r1-north[north17[base," ++ suffix) ∨
    (∃ suffix, evenSpell (readerQuery s b k) =
      "z9-down[z9-down[" ++ suffix) := by
  simp only [readerQuery_spell]
  unfold readerQuery
  split_ifs
  · dsimp only [Q6StructuralSpelling.labelSpell]
    right
    refine ⟨Q6StructuralSpelling.northPortSpell (readerPort s b k) ++ "]]", ?_⟩
    simp only [String.append_assoc]
  · cases k <;>
      dsimp only [readerPort, Q6StructuralSpelling.labelSpell,
        Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase]
    all_goals
      left
      simp only [String.append_assoc]
      exact ⟨_,rfl⟩

private theorem readerQuery_ne_detourEdge
    (s : State) (b : Bool) (k : Edge) (j : Nat) :
    evenSpell (readerQuery s b k) ≠ Q6StructuralEvenStation.backwriteEdge j := by
  dsimp only [Q6StructuralEvenStation.backwriteEdge]
  rcases readerQuery_prefix s b k with ⟨suffix,hs⟩ | ⟨suffix,hs⟩
  · rw [hs]
    simpa only [String.append_assoc] using
      (prefix_ne "c43-r1-north[north17[base," "c43-r1-edge[Q6SER,backwrite,e," 7
        (by decide) (by decide) (by decide) suffix (toString j ++ "]"))
  · rw [hs]
    simpa only [String.append_assoc] using
      (prefix_ne "z9-down[z9-down[" "c43-r1-edge[Q6SER,backwrite,e," 0
        (by decide) (by decide) (by decide) suffix (toString j ++ "]"))

private def RejectsQueries (t : PhysicalTile 3 String) : Prop :=
  ∀ (s : State) (b : Bool) (k : Edge) (d : Direction 3),
    t d ≠ some (evenSpell (readerQuery s b k))

private theorem spelled_rejects (t : PhysicalTile 3 Label)
    (ht : NoReaderKey t) : RejectsQueries (spellTile t) := by
  intro s b k d hf
  have htyped := (Q6StructuralEvenRoute.spell_face_iff t d
    (readerQuery s b k)).mp hf
  have hn := ht d
  rw [htyped, Option.bind_some, readerQuery_key] at hn
  cases hn

private theorem detour_rejects (i : Fin Q6StructuralEvenStation.detour.length) :
    RejectsQueries (Q6StructuralEvenStation.detourTile i) := by
  intro s b k d hf
  rcases Q6StructuralEvenRoute.detour_face i d _ hf with
    h | h | ⟨j,h⟩
  · exact Q6StructuralEvenRoute.labelSpell_ne_backwriteIn _
      ((readerQuery_spell s b k).symm.trans h)
  · exact Q6StructuralEvenRoute.labelSpell_ne_backwriteResume _
      ((readerQuery_spell s b k).symm.trans h)
  · exact readerQuery_ne_detourEdge s b k j h

private theorem spellMoves_rejects
    (xs : List (Position 3 × PhysicalTile 3 Label))
    (hx : ∀ m ∈ xs, NoReaderKey m.2) :
    ∀ m ∈ Q6StructuralEvenRoute.spellMoves xs, RejectsQueries m.2 := by
  intro m hm
  unfold Q6StructuralEvenRoute.spellMoves at hm
  obtain ⟨⟨q,t⟩, ht, rfl⟩ := List.mem_map.mp hm
  exact spelled_rejects t (hx (q,t) ht)

/-! All eight nonreader source summands, at their literal original definitions. -/

private theorem nonreader_seg_rejects (s : State) (b : Bool)
    (X : Q6StructuralEvenRoute.Seg) (hX : X ≠ .reader) :
    ∀ m ∈ Q6StructuralEvenRoute.seg s b X, RejectsQueries m.2 := by
  cases X with
  | reader => exact False.elim (hX rfl)
  | store =>
    unfold Q6StructuralEvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := List.mem_map.mp hm
    exact nativeStore_noKey s b q t (shiftedStore_noKey s b q t ht)
  | double =>
    unfold Q6StructuralEvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    split_ifs at hm
    · unfold Q6StructuralEvenStation.doublePiece at hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      exact double_noKey s b i
    · simp at hm
  | ret =>
    unfold Q6StructuralEvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := List.mem_map.mp hm
    exact nativeReturn_noKey s b q t (shiftedReturn_noKey s b q t ht)
  | lo =>
    unfold Q6StructuralEvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := List.mem_map.mp hm
    exact nativeLo_noKey s b q t (shiftedLo_noKey s b q t ht)
  | marker =>
    unfold Q6StructuralEvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    split_ifs at hm
    · unfold Q6StructuralTail.markerPiece at hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      exact marker_noKey (step s b).2 i
    · simp at hm
  | detour =>
    intro m hm
    change m ∈ (if isTrigger s b then Q6StructuralEvenStation.detourPiece else []) at hm
    split_ifs at hm
    · unfold Q6StructuralEvenStation.detourPiece at hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      exact detour_rejects i
    · simp at hm
  | guide =>
    unfold Q6StructuralEvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    unfold patchedGuidePiece at hm
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := List.mem_map.mp hm
    unfold guidePiece at ht
    obtain ⟨i, hi, he⟩ := List.mem_map.mp ht
    cases he
    exact guide_noKey s b _ i
  | fork =>
    unfold Q6StructuralEvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    have he := List.mem_singleton.mp hm
    subst m
    exact fork_noKey s b

private theorem route_reader_or_rejects (s : State) (b : Bool)
    (m : PhysicalMove 3 String) (hm : m ∈ Q6StructuralEvenRoute.route s b) :
    (∃ r : Role, m.2 = spellTile (reader s b r)) ∨ RejectsQueries m.2 := by
  rw [Q6StructuralEvenRoute.route_eq] at hm
  simp only [List.mem_append] at hm
  rcases hm with (((((((hm | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm
  · simp only [Q6StructuralEvenRoute.seg,
      Q6StructuralEvenRoute.spellMoves, List.map_map] at hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact Or.inl ⟨r,rfl⟩
  · exact Or.inr (nonreader_seg_rejects s b .store (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .double (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .ret (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .lo (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .marker (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .detour (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .guide (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .fork (by intro h; cases h) m hm)

/-! Family-local physical receiver theorem; the stock is the WHOLE even family. -/

private theorem family_query_unique (s : State) (b : Bool) (k : Edge)
    (x : PhysicalTile 3 String)
    (hx : x ∈ Q6StructuralEvenStation.family.stock)
    (hf : x (out b k).opposite = some (evenSpell (readerQuery s b k))) :
    x = spellTile (reader s b (targetRole k)) := by
  obtain ⟨s',b',j,hj,he⟩ := (Q6StructuralEvenRoute.mem_family_iff x).mp hx
  have hm : (Q6StructuralEvenRoute.route s' b')[j] ∈
      Q6StructuralEvenRoute.route s' b' := List.getElem_mem hj
  have hf0 : ((Q6StructuralEvenRoute.route s' b')[j]).2 (out b k).opposite =
      some (evenSpell (readerQuery s b k)) := by
    rw [he]
    exact hf
  rcases route_reader_or_rejects s' b' _ hm with ⟨r,hr⟩ | hn
  · have hf1 : spellTile (reader s' b' r) (out b k).opposite =
        some (evenSpell (readerQuery s b k)) := by
      rw [← hr]
      exact hf0
    have htyped := (Q6StructuralEvenRoute.spell_face_iff
      (reader s' b' r) (out b k).opposite (readerQuery s b k)).mp hf1
    have ht := reader_typed_unique s s' b b' k r htyped
    exact he.symm.trans (hr.trans (congrArg spellTile ht))
  · exact False.elim (hn s b k (out b k).opposite hf0)

theorem reader_mem (s : State) (b : Bool) (r : Role) :
    spellTile (reader s b r) ∈ Q6StructuralEvenStation.family.stock := by
  have hr : r ∈ Q6StructuralEvenRoute.readerRoles := by
    cases r <;> simp [Q6StructuralEvenRoute.readerRoles]
  have hseg : (readerPos b r, spellTile (reader s b r)) ∈
      Q6StructuralEvenRoute.seg s b .reader := by
    simp only [Q6StructuralEvenRoute.seg,
      Q6StructuralEvenRoute.spellMoves, List.map_map]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have hroute : (readerPos b r, spellTile (reader s b r)) ∈
      Q6StructuralEvenRoute.route s b := by
    rw [Q6StructuralEvenRoute.route_split s b .reader]
    simp only [Q6StructuralEvenRoute.before, List.nil_append]
    exact List.mem_append_left _ hseg
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hroute
  exact (Q6StructuralEvenRoute.mem_family_iff _).mpr
    ⟨s,b,j,hj,congrArg Prod.snd he⟩

/-- Equivalent explicit-Some form; the query/output identity is reader_output. -/
theorem reader_query_fibre (s : State) (b : Bool) (k : Edge) :
    Q6StructuralEvenStation.family.fibre (out b k).opposite
      (some (evenSpell (readerQuery s b k))) =
      {spellTile (reader s b (targetRole k))} := by
  classical
  ext x
  simp only [Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨hx,hf⟩
    exact family_query_unique s b k x hx hf
  · rintro rfl
    exact ⟨reader_mem s b (targetRole k), reader_input s b k⟩

/-- The user's exact expression: actual source output, whole original even family. -/
theorem reader_forward_fibre (s : State) (b : Bool)
    (k : Q6StructuralReaderSchedule.Edge) :
    Q6StructuralEvenStation.family.fibre
      (Q6StructuralReaderSchedule.out b k).opposite
      ((Q6StructuralEvenStation.spellTile
        (Q6StructuralEvenStation.reader s b
          (Q6StructuralReaderSchedule.sourceRole k)))
        (Q6StructuralReaderSchedule.out b k)) =
      {Q6StructuralEvenStation.spellTile
        (Q6StructuralEvenStation.reader s b
          (Q6StructuralReaderSchedule.targetRole k))} := by
  rw [reader_output]
  exact reader_query_fibre s b k

/-- Nonblankness needed alongside the fibre by the OutFibre consumer. -/
theorem reader_output_ne_none (s : State) (b : Bool) (k : Edge) :
    spellTile (reader s b (sourceRole k)) (out b k) ≠ none := by
  rw [reader_output]
  exact Option.some_ne_none _

end
end Tile.Section4.Round3.Q6StructuralEvenReaderRoute

#check @ Tile.Section4.Round3.Q6StructuralEvenReaderRoute.reader_output
#print axioms Tile.Section4.Round3.Q6StructuralEvenReaderRoute.reader_output
#check @ Tile.Section4.Round3.Q6StructuralEvenReaderRoute.reader_query_fibre
#print axioms Tile.Section4.Round3.Q6StructuralEvenReaderRoute.reader_query_fibre
#check @ Tile.Section4.Round3.Q6StructuralEvenReaderRoute.reader_forward_fibre
#print axioms Tile.Section4.Round3.Q6StructuralEvenReaderRoute.reader_forward_fibre
#check @ Tile.Section4.Round3.Q6StructuralEvenReaderRoute.reader_output_ne_none
#print axioms Tile.Section4.Round3.Q6StructuralEvenReaderRoute.reader_output_ne_none
