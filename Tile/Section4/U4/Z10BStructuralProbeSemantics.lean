/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Z10BStructuralProbe

@[expose] public section


/-! Semantic source-role classification for the PROBE repair. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralProbeSemantics
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3
open Q6StructuralProbeState Q6StructuralProbeReader Q6StructuralProbeStation
open Z10BStructuralProbe

/-- The deleted reset occurrences are precisely the serial bridge phase. -/
theorem keepReset_false_iff (r : Q6StructuralProbeResetLN.Role) :
    keepReset r = false ↔ ∃ p i, r = .serial p .bridge i := by
  cases r with
  | serial p ph i => cases ph <;> simp [keepReset]
  | fork p first => simp [keepReset]
  | guard => simp [keepReset]

/-- Retention keeps all five nonbridge serial phases, both forks, and the guard.
The source grammar therefore has seven retained classes when forks are grouped. -/
theorem keepReset_true_iff (r : Q6StructuralProbeResetLN.Role) :
    keepReset r = true ↔
      (∃ p i, r = .serial p .tail i) ∨
      (∃ p i, r = .serial p .lowerFirst i) ∨
      (∃ p i, r = .serial p .lowerMiddle i) ∨
      (∃ p i, r = .serial p .west i) ∨
      (∃ p i, r = .serial p .head i) ∨
      (∃ p first, r = .fork p first) ∨ r = .guard := by
  cases r with
  | serial p ph i => cases ph <;> simp [keepReset]
  | fork p first => simp [keepReset]
  | guard => simp [keepReset]

/-- Exact retained physical stock, expressed solely through source constructors. -/
theorem mem_reset_stock_roles (t : PhysicalTile 3 String) :
    t ∈ resetFamily.stock ↔
      (∃ p i, Q6StructuralProbeResetLN.faces (.serial p .tail i) = t) ∨
      (∃ p i, Q6StructuralProbeResetLN.faces (.serial p .lowerFirst i) = t) ∨
      (∃ p i, Q6StructuralProbeResetLN.faces (.serial p .lowerMiddle i) = t) ∨
      (∃ p i, Q6StructuralProbeResetLN.faces (.serial p .west i) = t) ∨
      (∃ p i, Q6StructuralProbeResetLN.faces (.serial p .head i) = t) ∨
      (∃ p first, Q6StructuralProbeResetLN.faces (.fork p first) = t) ∨
      Q6StructuralProbeResetLN.faces .guard = t := by
  rw [mem_reset_stock]
  constructor
  · rintro ⟨r, hr, ht⟩
    rcases (keepReset_true_iff r).mp hr with
      ⟨p, i, rfl⟩ | ⟨p, i, rfl⟩ | ⟨p, i, rfl⟩ |
      ⟨p, i, rfl⟩ | ⟨p, i, rfl⟩ | ⟨p, first, rfl⟩ | rfl
    · exact Or.inl ⟨p,i,ht⟩
    · exact Or.inr (Or.inl ⟨p,i,ht⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p,i,ht⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,i,ht⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p,i,ht⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p,first,ht⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht)))))
  · rintro (⟨p,i,ht⟩ | ⟨p,i,ht⟩ | ⟨p,i,ht⟩ | ⟨p,i,ht⟩ |
      ⟨p,i,ht⟩ | ⟨p,first,ht⟩ | ht)
    · exact ⟨.serial p .tail i, rfl, ht⟩
    · exact ⟨.serial p .lowerFirst i, rfl, ht⟩
    · exact ⟨.serial p .lowerMiddle i, rfl, ht⟩
    · exact ⟨.serial p .west i, rfl, ht⟩
    · exact ⟨.serial p .head i, rfl, ht⟩
    · exact ⟨.fork p first, rfl, ht⟩
    · exact ⟨.guard, rfl, ht⟩

/-- The appended station singleton is indexed by the length of its semantic prefix. -/
def stationPrefix (p : Parity) (s : State) (b : Bool) :=
  nativePiece p s b ++ Q6StructuralProbeGuide.guidePiece p (step s b).2

/-- Index of the actual source fork, independent of generated row numbers. -/
def finalForkIndex (p : Parity) (s : State) (b : Bool) :
    Fin (stationPiece p s b).length :=
  ⟨(stationPrefix p s b).length, by simp [stationPrefix, stationPiece]⟩

@[simp] theorem stationTile_finalFork (p : Parity) (s : State) (b : Bool) :
    Q6StructuralProbeFamily.stationTile ⟨(p, s, b), finalForkIndex p s b⟩ =
      forkTile p s b := by
  simp [Q6StructuralProbeFamily.stationTile, finalForkIndex, stationPiece,
    stationPrefix, List.getElem_append_right]

/-- The source reset key records terminal completion exactly. -/
@[simp] theorem resetKey_eq_terminalKey_iff (s : State) :
    resetKey s = .terminalKey ↔ s = .done true := by
  cases s <;> simp [resetKey]
  case done b => cases b <;> simp [resetKey]

/-- The final decision fork's race-facing port carries the source reset key. -/
theorem fork_reset_port (p : Parity) (s : State) (b : Bool) :
    forkTile p s b yp = some (.resetStart p (resetKey (step s b).2)) := by
  simp [forkTile, xm, zp, yp]

private def forkPrefix : Option Label → Bool
  | none => false
  | some l => (labelSpell l).startsWith "c43-r1-guide-fork["

private def terminalPort : Option Label → Bool
  | none => false
  | some l => (labelSpell l).startsWith "c43-r1-reset-start[" &&
      (labelSpell l).endsWith ",terminal]"

/-- Reading a literal prefix never evaluates the symbolic suffix. -/
private theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

/-- A fixed character mismatch refutes `startsWith` without reducing either
suffix. -/
private theorem startsWith_false_of_char_mismatch
    (text pat : String) (k : Nat) (a b : Char)
    (hpat : pat.toList[k]? = some a)
    (htext : text.toList[k]? = some b)
    (hne : a ≠ b) :
    text.startsWith pat = false := by
  cases h : text.startsWith pat with
  | false => rfl
  | true =>
      have hp : pat.toList <+: text.toList :=
        String.startsWith_string_iff.mp h
      obtain ⟨tail, htail⟩ := hp
      have hk : k < pat.toList.length :=
        (List.getElem?_eq_some_iff.mp hpat).1
      have hget : text.toList[k]? = pat.toList[k]? := by
        rw [← htail, List.getElem?_append_left hk]
      have hab : some b = some a :=
        htext.symm.trans (hget.trans hpat)
      exact (hne (Option.some.inj hab).symm).elim

/-- A literal head is a prefix of itself followed by an opaque suffix. -/
private theorem startsWith_append_self (pre tail : String) :
    (pre ++ tail).startsWith pre = true := by
  apply String.startsWith_string_iff.mpr
  rw [String.toList_append]
  exact List.prefix_append _ _

private theorem northBase_char7 (raw : String) :
    (northBase raw).toList[7]? = some 'n' := by
  change
    (("c43-r1-north[north17[base," ++ raw) ++ "]]").toList[7]? =
      some 'n'
  rw [String.append_assoc,
    prefix_char 7 "c43-r1-north[north17[base," _ (by decide)]
  decide

private theorem northBridge_char7
    (tr : Q6StructuralProbeReader.Transition)
    (number : Fin 2) (outgoing : Bool) :
    (northPortSpell (.bridge tr number outgoing)).toList[7]? = some 'n' := by
  change
    ("c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
      toString number.val ++ "," ++ (if outgoing then "out" else "in") ++
      "]]").toList[7]? = some 'n'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-north[north17[bridge," _ (by decide)]
  decide

private theorem northPortSpell_char7 :
    ∀ n : NorthPort, (northPortSpell n).toList[7]? = some 'n'
  | .lo p s level => northBase_char7 _
  | .ln p s edge => northBase_char7 _
  | .bi p s => northBase_char7 _
  | .cp p s => northBase_char7 _
  | .branch p s b => northBase_char7 _
  | .q p s b => northBase_char7 _
  | .d p s b => northBase_char7 _
  | .sa p s b => northBase_char7 _
  | .store tr edge => northBase_char7 _
  | .northPath tr edge => northBase_char7 _
  | .evenJog tr edge => northBase_char7 _
  | .evenDrop tr edge => northBase_char7 _
  | .oddRepair tr edge => northBase_char7 _
  | .returnPath tr edge => northBase_char7 _
  | .bridge tr number outgoing => northBridge_char7 tr number outgoing

private theorem guideEntrance_char13 (p : Parity) (s : State) :
    (guidePortSpell p s .entrance).toList[13]? = some 'i' := by
  change
    ("c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").toList[13]? = some 'i'
  simp only [String.append_assoc]
  rw [prefix_char 13 "c43-r1-guide-in[" _ (by decide)]
  decide

private theorem guideEntrance_char7 (p : Parity) (s : State) :
    (guidePortSpell p s .entrance).toList[7]? = some 'g' := by
  change
    ("c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").toList[7]? = some 'g'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-guide-in[" _ (by decide)]
  decide

private theorem guideEdge_char7
    (p : Parity) (s : State) (i : Fin 62) :
    (guidePortSpell p s (.edge i)).toList[7]? = some 'e' := by
  change
    ("c43-r1-edge[guide," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
      toString i.val ++ "]").toList[7]? = some 'e'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-edge[guide," _ (by decide)]
  decide

private theorem guideFork_char7 (p : Parity) (s : State) :
    (guidePortSpell p s .fork).toList[7]? = some 'g' := by
  change
    ("c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").toList[7]? = some 'g'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-guide-fork[" _ (by decide)]
  decide

private theorem northPortSpell_not_fork (n : NorthPort) :
    (northPortSpell n).startsWith "c43-r1-guide-fork[" = false :=
  startsWith_false_of_char_mismatch
    (northPortSpell n) "c43-r1-guide-fork[" 7 'g' 'n'
    (by decide) (northPortSpell_char7 n) (by decide)

private theorem northPortSpell_not_reset (n : NorthPort) :
    (northPortSpell n).startsWith "c43-r1-reset-start[" = false :=
  startsWith_false_of_char_mismatch
    (northPortSpell n) "c43-r1-reset-start[" 7 'r' 'n'
    (by decide) (northPortSpell_char7 n) (by decide)

private theorem guideEntrance_not_fork (p : Parity) (s : State) :
    (guidePortSpell p s .entrance).startsWith
      "c43-r1-guide-fork[" = false :=
  startsWith_false_of_char_mismatch
    (guidePortSpell p s .entrance) "c43-r1-guide-fork[" 13 'f' 'i'
    (by decide) (guideEntrance_char13 p s) (by decide)

private theorem guideEdge_not_fork
    (p : Parity) (s : State) (i : Fin 62) :
    (guidePortSpell p s (.edge i)).startsWith
      "c43-r1-guide-fork[" = false :=
  startsWith_false_of_char_mismatch
    (guidePortSpell p s (.edge i)) "c43-r1-guide-fork[" 7 'g' 'e'
    (by decide) (guideEdge_char7 p s i) (by decide)

private theorem guideFork_startsWith (p : Parity) (s : State) :
    (guidePortSpell p s .fork).startsWith
      "c43-r1-guide-fork[" = true := by
  change
    ("c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").startsWith "c43-r1-guide-fork[" = true
  simp only [String.append_assoc]
  exact startsWith_append_self _ _

private theorem guidePortSpell_not_reset
    (p : Parity) (s : State) (g : GuidePort) :
    (guidePortSpell p s g).startsWith "c43-r1-reset-start[" = false := by
  cases g with
  | entrance =>
      exact startsWith_false_of_char_mismatch
        (guidePortSpell p s .entrance) "c43-r1-reset-start[" 7 'r' 'g'
        (by decide) (guideEntrance_char7 p s) (by decide)
  | edge i =>
      exact startsWith_false_of_char_mismatch
        (guidePortSpell p s (.edge i)) "c43-r1-reset-start[" 7 'r' 'e'
        (by decide) (guideEdge_char7 p s i) (by decide)
  | fork =>
      exact startsWith_false_of_char_mismatch
        (guidePortSpell p s .fork) "c43-r1-reset-start[" 7 'r' 'g'
        (by decide) (guideFork_char7 p s) (by decide)

private theorem resetStart_char7 (p : Parity) (k : ResetKey) :
    (labelSpell (.resetStart p k)).toList[7]? = some 'r' := by
  change
    ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell k ++ "]").toList[7]? =
      some 'r'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-reset-start[" _ (by decide)]
  decide

private theorem resetStart_not_fork (p : Parity) (k : ResetKey) :
    forkPrefix (some (.resetStart p k)) = false := by
  change (labelSpell (.resetStart p k)).startsWith "c43-r1-guide-fork[" = false
  exact startsWith_false_of_char_mismatch
    (labelSpell (.resetStart p k)) "c43-r1-guide-fork[" 7 'g' 'r'
    (by decide) (resetStart_char7 p k) (by decide)

private theorem forkPrefix_iff (o : Option Label) :
    forkPrefix o = true ↔ ∃ p s, o = some (.guide p s .fork) := by
  cases o with
  | none => simp [forkPrefix]
  | some l =>
    cases l with
    | north n =>
      have hfalse : forkPrefix (some (.north n)) = false := by
        change
          (northPortSpell n).startsWith "c43-r1-guide-fork[" = false
        exact northPortSpell_not_fork n
      rw [hfalse]
      constructor
      · intro h
        cases h
      · rintro ⟨p, s, h⟩
        have h' : (.north n : Label) = .guide p s .fork :=
          Option.some.inj h
        cases h'
    | guide p s g =>
      cases g with
      | entrance =>
          have hfalse :
              forkPrefix (some (.guide p s .entrance)) = false := by
            change
              (guidePortSpell p s .entrance).startsWith
                "c43-r1-guide-fork[" = false
            exact guideEntrance_not_fork p s
          rw [hfalse]
          constructor
          · intro h
            cases h
          · rintro ⟨p', s', h⟩
            have h' : (.guide p s .entrance : Label) =
                .guide p' s' .fork := Option.some.inj h
            injection h' with hp hs hg
            cases hg
      | edge i =>
          have hfalse :
              forkPrefix (some (.guide p s (.edge i))) = false := by
            change
              (guidePortSpell p s (.edge i)).startsWith
                "c43-r1-guide-fork[" = false
            exact guideEdge_not_fork p s i
          rw [hfalse]
          constructor
          · intro h
            cases h
          · rintro ⟨p', s', h⟩
            have h' : (.guide p s (.edge i) : Label) =
                .guide p' s' .fork := Option.some.inj h
            injection h' with hp hs hg
            cases hg
      | fork =>
          constructor
          · intro _
            exact ⟨p, s, rfl⟩
          · intro _
            change
              (guidePortSpell p s .fork).startsWith
                "c43-r1-guide-fork[" = true
            exact guideFork_startsWith p s
    | resetStart p k =>
      rw [resetStart_not_fork p k]
      constructor
      · intro h
        cases h
      · rintro ⟨p', s', h⟩
        have h' : (.resetStart p k : Label) = .guide p' s' .fork :=
          Option.some.inj h
        cases h'

private theorem bitsCode_no_l (w : List Bool) :
    'l' ∉ (Q6StructuralState.bitsCode w).toList := by
  induction w with
  | nil => simp [Q6StructuralState.bitsCode]
  | cons b w ih => cases b <;> simp [Q6StructuralState.bitsCode, String.toList_append, ih]

private theorem sourceName_no_l (s : State) : 'l' ∉ (sourceName s).toList := by
  have append_no_l (a b : String) (ha : 'l' ∉ a.toList) (hb : 'l' ∉ b.toList) :
      'l' ∉ (a ++ b).toList := by
    intro h
    have h' : 'l' ∈ a.toList ++ b.toList := by
      simpa only [String.toList_append] using h
    rcases List.mem_append.mp h' with h' | h'
    · exact ha h'
    · exact hb h'
  cases s with
  | head => decide
  | bad => decide
  | start p =>
      exact append_no_l "PROBE6.S.b1.seen0.p" (Q6StructuralState.bitsCode p.1)
        (by decide) (bitsCode_no_l p.1)
  | digits0 p =>
      exact append_no_l "PROBE6.P.b1.seen0.p" (Q6StructuralState.bitsCode p.1)
        (by decide) (bitsCode_no_l p.1)
  | digits1 borrow p =>
      cases borrow <;>
        exact append_no_l _ (Q6StructuralState.bitsCode p.1)
          (by decide) (bitsCode_no_l p.1)
  | ending borrow p =>
      cases borrow <;>
        exact append_no_l _ (Q6StructuralState.bitsCode p.1)
          (by decide) (bitsCode_no_l p.1)
  | done borrow => cases borrow <;> decide

private theorem string_endsWith_iff (s q : String) :
    s.endsWith q = true ↔ q.toList <:+ s.toList := by
  rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_iff]
  simp

private theorem endsWith_append_self (pre tail : String) :
    (pre ++ tail).endsWith tail = true := by
  apply (string_endsWith_iff _ _).mpr
  rw [String.toList_append]
  exact List.suffix_append _ _

private theorem endsWith_false_of_no_l (text : String)
    (hn : 'l' ∉ text.toList) :
    text.endsWith ",terminal]" = false := by
  cases h : text.endsWith ",terminal]" with
  | false => rfl
  | true =>
      have hs := (string_endsWith_iff text ",terminal]").mp h
      have hm : 'l' ∈ ",terminal]".toList := by decide
      exact (hn (hs.subset hm)).elim

private theorem resetStart_continue_no_l (p : Parity) :
    'l' ∉ (labelSpell (.resetStart p .continueKey)).toList := by
  change 'l' ∉
    ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ "continue" ++ "]").toList
  simp only [String.toList_append, List.mem_append, not_or]
  refine ⟨⟨⟨⟨(by decide), ?_⟩, (by decide)⟩, (by decide)⟩, (by decide)⟩
  cases p <;> decide

private theorem resetStart_terminal_true (p : Parity) :
    terminalPort (some (.resetStart p .terminalKey)) = true := by
  have hpre :
      (labelSpell (.resetStart p .terminalKey)).startsWith
        "c43-r1-reset-start[" = true := by
    change
      ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ "terminal" ++ "]").startsWith
        "c43-r1-reset-start[" = true
    simp only [String.append_assoc]
    exact startsWith_append_self _ _
  have hsuff :
      (labelSpell (.resetStart p .terminalKey)).endsWith ",terminal]" = true := by
    change
      ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ "terminal" ++ "]").endsWith
        ",terminal]" = true
    have hlit : "," ++ ("terminal" ++ "]") = ",terminal]" := by decide
    calc
      _ = (("c43-r1-reset-start[" ++ paritySpell p) ++ ",terminal]").endsWith
          ",terminal]" := by
        simp only [String.append_assoc, hlit]
      _ = true := endsWith_append_self _ _
  change
    ((labelSpell (.resetStart p .terminalKey)).startsWith
        "c43-r1-reset-start[" &&
      (labelSpell (.resetStart p .terminalKey)).endsWith ",terminal]") = true
  rw [hpre, hsuff]
  rfl

private theorem resetStart_continue_false (p : Parity) :
    terminalPort (some (.resetStart p .continueKey)) = false := by
  change
    ((labelSpell (.resetStart p .continueKey)).startsWith
        "c43-r1-reset-start[" &&
      (labelSpell (.resetStart p .continueKey)).endsWith ",terminal]") = false
  rw [endsWith_false_of_no_l _ (resetStart_continue_no_l p)]
  exact Bool.and_false _

private theorem append_no_l (a b : String)
    (ha : 'l' ∉ a.toList) (hb : 'l' ∉ b.toList) :
    'l' ∉ (a ++ b).toList := by
  intro h
  have h' : 'l' ∈ a.toList ++ b.toList := by
    simpa only [String.toList_append] using h
  rcases List.mem_append.mp h' with h' | h'
  · exact ha h'
  · exact hb h'

private theorem resetStart_dormant_no_l (p : Parity) (s : State) :
    'l' ∉ (labelSpell (.resetStart p (.dormant s))).toList := by
  have hp : 'l' ∉ (paritySpell p).toList := by
    cases p <;> decide
  have hhead : 'l' ∉ ("c43-r1-reset-start[" ++ paritySpell p).toList :=
    append_no_l _ _ (by decide) hp
  have hcomma : 'l' ∉
      (("c43-r1-reset-start[" ++ paritySpell p) ++ ",").toList :=
    append_no_l _ _ hhead (by decide)
  have hkey : 'l' ∉ ("dormant-" ++ sourceName s).toList :=
    append_no_l _ _ (by decide) (sourceName_no_l s)
  change 'l' ∉
    (((("c43-r1-reset-start[" ++ paritySpell p) ++ ",") ++
      ("dormant-" ++ sourceName s)) ++ "]").toList
  exact append_no_l _ _ (append_no_l _ _ hcomma hkey) (by decide)

private theorem resetStart_dormant_false (p : Parity) (s : State) :
    terminalPort (some (.resetStart p (.dormant s))) = false := by
  change
    ((labelSpell (.resetStart p (.dormant s))).startsWith
        "c43-r1-reset-start[" &&
      (labelSpell (.resetStart p (.dormant s))).endsWith ",terminal]") = false
  rw [endsWith_false_of_no_l _ (resetStart_dormant_no_l p s)]
  exact Bool.and_false _

private theorem terminalPort_iff (o : Option Label) :
    terminalPort o = true ↔ ∃ p, o = some (.resetStart p .terminalKey) := by
  cases o with
  | none => simp [terminalPort]
  | some l =>
    cases l with
    | north n =>
      have hfalse : terminalPort (some (.north n)) = false := by
        change
          ((northPortSpell n).startsWith "c43-r1-reset-start[" &&
            (northPortSpell n).endsWith ",terminal]") = false
        rw [northPortSpell_not_reset n]
        rfl
      rw [hfalse]
      constructor
      · intro h
        cases h
      · rintro ⟨p, h⟩
        have h' : (.north n : Label) =
            .resetStart p .terminalKey := Option.some.inj h
        cases h'
    | guide p s g =>
      have hfalse : terminalPort (some (.guide p s g)) = false := by
        change
          ((guidePortSpell p s g).startsWith "c43-r1-reset-start[" &&
            (guidePortSpell p s g).endsWith ",terminal]") = false
        rw [guidePortSpell_not_reset p s g]
        rfl
      rw [hfalse]
      constructor
      · intro h
        cases h
      · rintro ⟨p', h⟩
        have h' : (.guide p s g : Label) =
            .resetStart p' .terminalKey := Option.some.inj h
        cases h'
    | resetStart p k =>
      cases k with
      | terminalKey =>
        rw [resetStart_terminal_true p]
        constructor
        · intro _
          exact ⟨p, rfl⟩
        · intro _
          rfl
      | continueKey =>
        rw [resetStart_continue_false p]
        constructor
        · intro h
          cases h
        · rintro ⟨p', h⟩
          have h' : (.resetStart p .continueKey : Label) =
              .resetStart p' .terminalKey := Option.some.inj h
          cases h'
      | dormant s =>
        rw [resetStart_dormant_false p s]
        constructor
        · intro h
          cases h
        · rintro ⟨p', h⟩
          have h' : (.resetStart p (.dormant s) : Label) =
              .resetStart p' .terminalKey := Option.some.inj h
          cases h'

/-- On typed PROBE labels the String detector recognizes exactly guide-fork and
terminal-reset faces. This is a label grammar theorem, with no stock enumeration. -/
theorem terminalFork_physicalSpell_iff (t : PhysicalTile 3 Label) :
    Q6InventoryRepair.terminalFork (physicalSpell t) = true ↔
      (∃ p s, t xm = some (.guide p s .fork)) ∧
      (∃ p, t yp = some (.resetStart p .terminalKey)) := by
  have heq : Q6InventoryRepair.terminalFork (physicalSpell t) =
      (forkPrefix (t xm) && terminalPort (t yp)) := by
    cases hx : t xm <;> cases hy : t yp <;>
      simp only [Q6InventoryRepair.terminalFork, physicalSpell, hx, hy, Option.map_none,
        Option.map_some, forkPrefix, terminalPort] <;> rfl
  rw [heq, Bool.and_eq_true, forkPrefix_iff, terminalPort_iff]

/-- A decision fork is selected precisely when its transition completes with borrow. -/
theorem terminalFork_finalFork_iff (p : Parity) (s : State) (b : Bool) :
    Q6InventoryRepair.terminalFork (physicalSpell (forkTile p s b)) = true ↔
      (step s b).2 = .done true := by
  rw [terminalFork_physicalSpell_iff]
  simp [fork_guide_bond, fork_reset_port]

open Q6StructuralProbeStore Q6StructuralProbeNativeReturn Q6StructuralProbeStationShift

private def NoReset (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (p : Parity) (k : ResetKey), t e ≠ some (.resetStart p k)

private theorem noReset_tile2 (d₁ d₂ : Direction 3) (n₁ n₂ : NorthPort) :
    NoReset (tile2 d₁ (.north n₁) d₂ (.north n₂)) := by
  intro e p k
  simp only [tile2]
  split_ifs <;> simp

private theorem noReset_reader (p : Parity) (s : State) (b : Bool)
    (r : ReaderRole) : NoReset (rawTile p s b r) := by
  intro e p' k
  cases r <;> simp only [rawTile] <;> split_ifs <;> simp

private theorem noReset_return (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (step s b).1).length) : NoReset (returnTile p s b i) := by
  intro e p' k
  simp only [returnTile]
  split_ifs <;> simp

private theorem noReset_shiftedReturn (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (step s b).1).length) : NoReset (shiftedReturnTile p s b i) := by
  intro e p' k
  simp only [shiftedReturnTile]
  split_ifs <;> simp [noReset_return p s b i e p' k]

private theorem noReset_shiftedStore (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReset t) :
    NoReset (shiftedStoreTile p s b q t) := by
  intro e p' k
  simp only [shiftedStoreTile]
  split_ifs <;> simp [ht e p' k]

private theorem noReset_nativeLo (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReset t) :
    NoReset (nativeLoTile p s b q t) := by
  intro e p' k
  simp only [nativeLoTile]
  split_ifs <;> simp [ht e p' k]

private theorem noReset_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoReset x.2 := by
  cases p <;>
    simp [rawStorePiece, startTile, startSecondTile, bridgeStartTile,
      northCornerTile, northRunTile, evenTerminal, oddTerminal, noReset_tile2] <;>
    aesop (add safe apply noReset_tile2)

private theorem noReset_shiftedStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ shiftedStorePiece p s b, NoReset x.2 := by
  intro x hx
  simp only [shiftedStorePiece, List.mem_flatMap] at hx
  obtain ⟨⟨q,t⟩, ht, hx⟩ := hx
  have hclean := noReset_shiftedStore p s b q t (noReset_rawStorePiece p s b _ ht)
  split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl
    · exact noReset_tile2 _ _ _ _
    · exact hclean
  · subst x; exact hclean

private theorem noReset_shiftedReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ shiftedReturnPiece p s b, NoReset x.2 := by
  intro x hx
  simp only [shiftedReturnPiece, List.mem_flatMap] at hx
  obtain ⟨i, _, hx⟩ := hx
  split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl
    · exact noReset_shiftedReturn p s b i
    · exact noReset_tile2 _ _ _ _
  · subst x; exact noReset_shiftedReturn p s b i

private theorem noReset_shiftedLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ shiftedLoTail p s b, NoReset x.2 := by
  cases p <;> simp [shiftedLoTail, evenLoTail, oddLoTail, noReset_tile2]

/-- Before the final singleton, source roles expose only north/guide labels;
in particular, they cannot carry any typed reset port on the race face. -/
theorem stationPrefix_yp_ne_resetStart (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ stationPrefix p s b)
    (p' : Parity) (k : ResetKey) : x.2 yp ≠ some (.resetStart p' k) := by
  simp only [stationPrefix, nativePiece, List.mem_append] at hx
  rcases hx with (((hr | hs) | hret) | hlo) | hg
  · simp only [readerPiece, List.mem_map] at hr
    obtain ⟨r, _, rfl⟩ := hr
    exact noReset_reader p s b r yp p' k
  · exact noReset_shiftedStorePiece p s b x hs yp p' k
  · exact noReset_shiftedReturnPiece p s b x hret yp p' k
  · simp only [List.mem_map] at hlo
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := hlo
    exact noReset_nativeLo p s b q t (noReset_shiftedLoTail p s b _ ht) yp p' k
  · simp only [Q6StructuralProbeGuide.guidePiece, List.mem_map] at hg
    obtain ⟨i, _, rfl⟩ := hg
    simp only [Q6StructuralProbeGuide.guideTile]
    split_ifs <;> simp

/-- Terminal selection is an occurrence property: final source singleton and
semantic successor `.done true`. It does not claim uniqueness in physical stock. -/
def IsTerminalStationRole (i : Q6StructuralProbeFamily.StationIndex) : Prop :=
  i.2 = finalForkIndex i.1.1 i.1.2.1 i.1.2.2 ∧
    (step i.1.2.1 i.1.2.2).2 = .done true

/-- Exact semantic meaning of the physical detector on each source occurrence. -/
theorem terminalFork_stringFamily_gen_iff (i : Q6StructuralProbeFamily.StationIndex) :
    Q6InventoryRepair.terminalFork (Q6StructuralProbeFamily.stringFamily.gen i) = true ↔
      IsTerminalStationRole i := by
  rcases i with ⟨⟨p, s, b⟩, j⟩
  change Q6InventoryRepair.terminalFork
    (physicalSpell (Q6StructuralProbeFamily.stationTile ⟨(p,s,b),j⟩)) = true ↔ _
  by_cases hj : j = finalForkIndex p s b
  · subst j
    simp [IsTerminalStationRole, stationTile_finalFork, terminalFork_finalFork_iff]
  · have hval : j.val ≠ (stationPrefix p s b).length := by
      intro h
      apply hj
      apply Fin.ext
      exact h
    have hlt : j.val < (stationPrefix p s b).length := by
      have hjlt := j.isLt
      change j.val < (stationPrefix p s b ++ [(pos 31 1 0, forkTile p s b)]).length at hjlt
      simp only [List.length_append, List.length_singleton] at hjlt
      omega
    have heq : (stationPiece p s b)[j.val]'j.isLt =
        (stationPrefix p s b)[j.val]'hlt := by
      exact List.getElem_append_left (as := stationPrefix p s b)
        (bs := [(pos 31 1 0, forkTile p s b)]) hlt
    have hno := stationPrefix_yp_ne_resetStart p s b
      ((stationPrefix p s b)[j.val]'hlt) (List.getElem_mem hlt)
    simp only [IsTerminalStationRole, hj, false_and, iff_false]
    intro h
    obtain ⟨p', hp'⟩ := (terminalFork_physicalSpell_iff _).mp h |>.2
    change ((stationPiece p s b)[j.val]'j.isLt).2 yp = _ at hp'
    rw [heq] at hp'
    exact hno p' .terminalKey hp'

/-- Unselected semantic occurrences preserve all six original faces. -/
theorem repair_identity_of_nonterminal (i : Q6StructuralProbeFamily.StationIndex)
    (hi : ¬ IsTerminalStationRole i) :
    repair (Q6StructuralProbeFamily.stringFamily.gen i) =
      Q6StructuralProbeFamily.stringFamily.gen i := by
  simp [repair, show Q6InventoryRepair.terminalFork
    (Q6StructuralProbeFamily.stringFamily.gen i) = false from
      Bool.eq_false_iff.mpr (fun h => hi ((terminalFork_stringFamily_gen_iff i).mp h))]

/-- Selected semantic occurrences receive exactly the side-zero face repair. -/
theorem repair_terminal (i : Q6StructuralProbeFamily.StationIndex)
    (hi : IsTerminalStationRole i) :
    repair (Q6StructuralProbeFamily.stringFamily.gen i) =
      Q6InventoryRepair.sideZeroFork (Q6StructuralProbeFamily.stringFamily.gen i) := by
  simp [repair, (terminalFork_stringFamily_gen_iff i).mpr hi]

private theorem sideZeroFork_ne_of_some (t : PhysicalTile 3 String) (g : String)
    (hg : t yp = some g) : Q6InventoryRepair.sideZeroFork t ≠ t := by
  intro h
  have hf : g ++ "#side0" = g := by
    simpa [Q6InventoryRepair.sideZeroFork, hg] using congrFun h yp
  have hl := congrArg String.length hf
  simp only [String.length_append] at hl
  have : "#side0".length = 6 := rfl
  omega

/-- The repair changes a source occurrence's physical tile iff that occurrence
is the terminal decision singleton; the side tag cannot equal the old port. -/
theorem repair_ne_iff (i : Q6StructuralProbeFamily.StationIndex) :
    repair (Q6StructuralProbeFamily.stringFamily.gen i) ≠
      Q6StructuralProbeFamily.stringFamily.gen i ↔ IsTerminalStationRole i := by
  constructor
  · intro h
    by_contra hi
    exact h (repair_identity_of_nonterminal i hi)
  · intro hi
    rw [repair_terminal i hi]
    have ht := (terminalFork_stringFamily_gen_iff i).mpr hi
    change Q6InventoryRepair.terminalFork
      (physicalSpell (Q6StructuralProbeFamily.stationTile i)) = true at ht
    obtain ⟨p, hp⟩ := (terminalFork_physicalSpell_iff _).mp ht |>.2
    apply sideZeroFork_ne_of_some _ (labelSpell (.resetStart p .terminalKey))
    change (Q6StructuralProbeFamily.stationTile i yp).map labelSpell = _
    rw [hp]
    rfl

#print axioms repair_ne_iff
#print axioms Z10BStructuralProbe.mem_reset_stock
#print axioms Q6StructuralProbeResetLN.faces
#print axioms terminalFork_physicalSpell_iff
#print axioms terminalFork_finalFork_iff
#print axioms stationPrefix_yp_ne_resetStart
#print axioms terminalFork_stringFamily_gen_iff
#print axioms repair_identity_of_nonterminal
#print axioms repair_terminal
#print axioms keepReset_false_iff
#print axioms keepReset_true_iff
#print axioms mem_reset_stock_roles
end Tile.Section4.U4.Z10BStructuralProbeSemantics
