/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.LocatedTree

@[expose] public section


/-!
# Q6E role descriptors

Every ordinary label has a fixed semantic role head and a mandatory closing
bracket. The north/lo head also fixes the source state family, excluding the
TDN and odd serial-head interfaces. Reset-start roles are separated so an
ordinary payload cannot produce a continue label. Four exact constructors
are indexed by their original dictionary positions. In particular, the two
continue constructors make lookup inversion a consequence of LocatedTree's
uniform lookup law.

Payloads occupy only the interior after a fixed role head. There is no
constructor accepting a whole unclassified label and no stored predicate or
lookup proof. Unrepresentable spellings are rejected by the Python emitter.
-/

set_option autoImplicit false

namespace Tile.Checker.Q6LabelDescriptor

def prefixes16 : List (List Char) :=
  [['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'R', 'E', 'T', '-', 'e', 'v', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'e', 'v'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'i', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'w', 'o', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '[', 'b', 'a', 'c'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'b', 'r', 'i', 'd'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'h', 'e', 'a', 'd'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'l', 'o', 'w', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'w', 'e', 's', 't'],
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '['],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', '2', '-', 'p', 'o', 'r', 't', '[', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'a', 'r', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'l', 'o', 'w'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 't', 'a', 'i'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'u', 'p', 'p'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'w', 'e', 's'],
    ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['],
    ['Q', '6', 'S', 'E', 'R', '-', 'i', 'n', 's', 't', 'a', 'n', 'c', 'e', ':', 's']]

def premiseStems : List (List Char) :=
  [['S', 'E', 'E', 'D', ':'],
    ['c', '4', '3', '-', 'r', '1', '-', 'D', 'R', 'P', ':'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
        '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'T', 'D', 'N',
        '.', '1', '2', ',', '3', ']', ']', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
        '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'Q', '6', 'S',
        'E', 'R', '.', 'H', 'E', 'A', 'D', ',', '3', ']', ']', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 't', '[', 'D', ',', 'g', 'a', 't', 'e', ']', '#',
        's', 'i', 'd', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'w', 'i', 'n', '-', 'c', 'l', 'i', 'm', 'b', '[', 'i', 'n',
        ']', '#', 's', 'i', 'd', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'],
    ['c', '4', '3', '-', 'r', '1', '-', 'R', '5', '-', 'c', 'e', 'n', 't', 'r', 'e', '-', 'p', 'o',
        'r', 't', '['],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'R', '5', '-', 'a', 'p', 'e', 'x',
        '3', '9', ',']]

def Shape (s : String) : Prop :=
  (∃ p ∈ prefixes16, ∃ rest, s.toList = p ++ rest) ∧
    (s.toList.getLast? = some ']' ∨ s.toList.getLast? = some 'k') ∧
    (∀ q ∈ premiseStems, ¬ q <+: s.toList ∧ ¬ s.toList <+: q)

/-- The finite role grammar; each constructor fixes a separating head. -/
inductive Head where
  | retEven
  | sealEven
  | sealMark
  | directReturn
  | double
  | workingReset
  | backwrite
  | edgeQ6
  | edgeBridge
  | edgeGuide
  | edgeHead
  | edgeLower
  | edgeTail
  | edgeWest
  | guideFork
  | guideIn
  | resetArrive
  | resetLower
  | resetTailFork
  | resetUpper
  | resetWestIn
  | down
  | northBi
  | northBranch
  | northCp
  | northD
  | northEvenDrop
  | northEvenJog
  | northLn
  | northNp
  | northOddRepair
  | northQ
  | northReturn
  | northSa
  | northStore
  | northBridge
  | loEvenProbe
  | loEvenSerial
  | loOddProbe
  | resetDormantEven
  | resetDormantOdd
  | resetTerminalEven
  | resetTerminalOdd
  | resetComplete
  deriving DecidableEq

/-- The source spelling of a role head, before its interior payload. -/
def Head.text : Head → String
  | .retEven => "c43-r1-Q6RET-even["
  | .sealEven => "c43-r1-Q6SEAL-even["
  | .sealMark => "c43-r1-Q6SEAL-mark["
  | .directReturn => "c43-r1-Q6SER-direct-return-even["
  | .double => "c43-r1-Q6SER-double-"
  | .workingReset => "c43-r1-Q6SER-working-reset-even["
  | .backwrite => "c43-r1-Q6SER[backwrite,"
  | .edgeQ6 => "c43-r1-edge[Q6SE"
  | .edgeBridge => "c43-r1-edge[bridge,"
  | .edgeGuide => "c43-r1-edge[guide,"
  | .edgeHead => "c43-r1-edge[head,"
  | .edgeLower => "c43-r1-edge[lower,"
  | .edgeTail => "c43-r1-edge[tail,"
  | .edgeWest => "c43-r1-edge[west,"
  | .guideFork => "c43-r1-guide-fork["
  | .guideIn => "c43-r1-guide-in["
  | .resetArrive => "c43-r1-reset-arrive["
  | .resetLower => "c43-r1-reset-lower["
  | .resetTailFork => "c43-r1-reset-tail-fork["
  | .resetUpper => "c43-r1-reset-upper["
  | .resetWestIn => "c43-r1-reset-west-in["
  | .down => "z9-down[z9-down["
  | .northBi => "c43-r1-north[north17[base,bi["
  | .northBranch => "c43-r1-north[north17[base,branch["
  | .northCp => "c43-r1-north[north17[base,cp["
  | .northD => "c43-r1-north[north17[base,d["
  | .northEvenDrop => "c43-r1-north[north17[base,even-drop["
  | .northEvenJog => "c43-r1-north[north17[base,even-jog["
  | .northLn => "c43-r1-north[north17[base,ln["
  | .northNp => "c43-r1-north[north17[base,np["
  | .northOddRepair => "c43-r1-north[north17[base,odd-repair["
  | .northQ => "c43-r1-north[north17[base,q["
  | .northReturn => "c43-r1-north[north17[base,return["
  | .northSa => "c43-r1-north[north17[base,sa["
  | .northStore => "c43-r1-north[north17[base,store["
  | .northBridge => "c43-r1-north[north17[bridge,"
  | .loEvenProbe => "c43-r1-north[north17[base,lo[e,e:kPROBE6."
  | .loEvenSerial => "c43-r1-north[north17[base,lo[e,e:kQ6SER."
  | .loOddProbe => "c43-r1-north[north17[base,lo[o,o:kPROBE6."
  | .resetDormantEven => "c43-r1-reset-start[e,dormant-"
  | .resetDormantOdd => "c43-r1-reset-start[o,dormant-"
  | .resetTerminalEven => "c43-r1-reset-start[e,terminal"
  | .resetTerminalOdd => "c43-r1-reset-start[o,terminal"
  | .resetComplete => "c43-r1-reset-start[e,Q6SER-complete"

/-- The four ordinary intervals between the exact dictionary entries.
Their finite offsets are primitive position data; no leaf carries a proof
that a spelling differs from one of the distinguished labels. -/
inductive OrdinaryIndex where
  | before (offset : Fin 99706)
  | beforeContinue (offset : Fin 7)
  | betweenContinue (offset : Fin 490)
  | afterContinue (offset : Fin 2198)

/-- Absolute zero-based position of an ordinary interval offset. -/
def OrdinaryIndex.val : OrdinaryIndex → Nat
  | .before k => k.val
  | .beforeContinue k => 99707 + k.val
  | .betweenContinue k => 99715 + k.val
  | .afterContinue k => 100206 + k.val

/-- Ordinary positions exclude both reserved continue entries by interval
arithmetic. The theorem does not inspect any dictionary descriptor. -/
theorem OrdinaryIndex.ne_continue (i : OrdinaryIndex) (odd : Bool) :
    i.val ≠ (if odd then 100205 else 99714) := by
  cases i with
  | before k => have hk := k.isLt; cases odd <;> simp [val] <;> omega
  | beforeContinue k => have hk := k.isLt; cases odd <;> simp [val] <;> omega
  | betweenContinue k => have hk := k.isLt; cases odd <;> simp [val] <;> omega
  | afterContinue k => have hk := k.isLt; cases odd <;> simp [val] <;> omega

/-- Distinguished labels are the only constructors available at their
original positions; ordinary roles occupy the four disjoint intervals. -/
inductive Descriptor : Nat → Type where
  | ordinary (i : OrdinaryIndex) (head : Head) (payload : String) : Descriptor i.val
  | r2Port : Descriptor 99706
  | continueEven : Descriptor 99714
  | continueOdd : Descriptor 100205
  | seed : Descriptor 102404

/-- Render by constructors, retaining the original source spellings. -/
def render : (i : Nat) → Descriptor i → String
  | _, .ordinary _ h body => h.text ++ body ++ "]"
  | _, .r2Port => "c43-r1-r2-port[]"
  | _, .continueEven => "c43-r1-reset-start[e,continue]"
  | _, .continueOdd => "c43-r1-reset-start[o,continue]"
  | _, .seed => "Q6SER-instance:seed-link"

/-- Prefix separation survives arbitrary text after the fixed head. -/
theorem separated_append {q h : List Char}
    (hq : ¬ q <+: h ∧ ¬ h <+: q) (tail : List Char) :
    ¬ q <+: h ++ tail ∧ ¬ h ++ tail <+: q := by
  constructor
  · intro hp
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append h tail) with h1 | h2
    · exact hq.1 h1
    · exact hq.2 h2
  · intro hp
    exact hq.2 ((List.prefix_append h tail).trans hp)

/-- These checks concern only the fixed grammar heads, never dictionary
entries or generated payloads. Each head extends a permitted 16-char stem. -/
theorem Head.prefix (h : Head) : ∃ p ∈ prefixes16, p <+: h.text.toList := by
  cases h <;> decide

/-- Fixed role heads separate from the nine external namespace/interface
heads. The lo role's state-family split supplies its stronger separation. -/
theorem Head.separated (h : Head) :
    ∀ q ∈ premiseStems, ¬ q <+: h.text.toList ∧ ¬ h.text.toList <+: q := by
  cases h <;> decide

/-- A role's fixed head and closing bracket imply all eight old Shape
consequences, for an arbitrary interior payload. -/
theorem ordinary_shape (h : Head) (body : String) :
    Shape (h.text ++ body ++ "]") := by
  obtain ⟨p, hp, rest, hr⟩ := h.prefix
  refine ⟨⟨p, hp, rest ++ body.toList ++ [']'], ?_⟩, ?_, ?_⟩
  · simp only [String.toList_append]
    rw [← hr]
    simp only [List.append_assoc]
    rfl
  · left
    simp [String.toList_append]
  · intro q hq
    simpa only [String.toList_append, List.append_assoc] using
      separated_append (h.separated q hq) (body.toList ++ ("]" : String).toList)

/-- Exact unparameterized spellings have the same grammar properties. -/
theorem descriptor_shape {i : Nat} (d : Descriptor i) : Shape (render i d) := by
  cases d with
  | ordinary _ h body => exact ordinary_shape h body
  | r2Port =>
      refine ⟨⟨"c43-r1-r2-port[]".toList, by decide, "".toList, by decide⟩,
        by decide, by decide⟩
  | continueEven =>
      refine ⟨⟨"c43-r1-reset-sta".toList, by decide, "rt[e,continue]".toList, by decide⟩,
        by decide, by decide⟩
  | continueOdd =>
      refine ⟨⟨"c43-r1-reset-sta".toList, by decide, "rt[o,continue]".toList, by decide⟩,
        by decide, by decide⟩
  | seed =>
      refine ⟨⟨"Q6SER-instance:s".toList, by decide, "eed-link".toList, by decide⟩,
        by decide, by decide⟩

/-- Original parity convention for the two continue ports. -/
def continueLabel (odd : Bool) : String :=
  if odd then "c43-r1-reset-start[o,continue]"
  else "c43-r1-reset-start[e,continue]"

/-- The original zero-based codebook positions, not physical row codes. -/
def continueIndex (odd : Bool) : Nat := if odd then 100205 else 99714

/-- Every ordinary role is separated from both complete continue spellings;
in particular, arbitrary text inside a dormant or terminal role cannot escape
its role to create a continue port. -/
theorem Head.not_continue (h : Head) (odd : Bool) :
    ¬ h.text.toList <+: (continueLabel odd).toList := by
  cases h <;> cases odd <;> decide

/-- Descriptor-level exact inversion. The index restriction is carried by
data constructors, not by an assumed injectivity fact about the dictionary. -/
theorem render_continue_index {i : Nat} (d : Descriptor i) (odd : Bool)
    (he : render i d = continueLabel odd) : i = continueIndex odd := by
  cases d with
  | ordinary _ h body =>
      exfalso
      apply h.not_continue odd
      rw [← he]
      change h.text.toList <+: (h.text ++ body ++ "]").toList
      simp only [String.toList_append, List.append_assoc]
      exact List.prefix_append _ _
  | r2Port => cases odd <;> simp [render, continueLabel] at he
  | seed => cases odd <;> simp [render, continueLabel] at he
  | continueEven =>
      cases odd
      · rfl
      · simp [render, continueLabel] at he
  | continueOdd =>
      cases odd
      · simp [render, continueLabel] at he
      · rfl

/-- At a reserved continue position only its exact constructor is available.
Together with lookup existence this proves the reverse implication without
checking either generated dictionary path. -/
theorem render_at_continue {i : Nat} (d : Descriptor i) (odd : Bool)
    (hi : i = continueIndex odd) : render i d = continueLabel odd := by
  cases d with
  | ordinary j _ _ => exact False.elim (j.ne_continue odd hi)
  | r2Port => cases odd <;> simp [continueIndex] at hi
  | seed => cases odd <;> simp [continueIndex] at hi
  | continueEven =>
      cases odd
      · rfl
      · simp [continueIndex] at hi
  | continueOdd =>
      cases odd
      · simp [continueIndex] at hi
      · rfl

/-- Transfer exact inversion through an arbitrary positioned descriptor tree.
This theorem never inspects a generated state, label list, or dictionary block. -/
theorem lookup_continue_index {n : Nat}
    (t : LocatedTree Descriptor 0 n) (k : Nat) (odd : Bool)
    (he : (t.render render).get? k = some (continueLabel odd)) :
    k = continueIndex odd := by
  have h := LocatedTree.lookup_property render
    (fun i s => s = continueLabel odd → i = continueIndex odd)
    (fun _ d => render_continue_index d odd) t he
  simpa only [Nat.zero_add] using h rfl

/-- Every actual descriptor-tree lookup satisfies the same shape predicate;
the tree theorem is instantiated with the proved constructor theorem. -/
theorem lookup_shape {n : Nat} (t : LocatedTree Descriptor 0 n)
    {k : Nat} {s : String} (he : (t.render render).get? k = some s) : Shape s := by
  exact LocatedTree.lookup_property render (fun _ s => Shape s)
    (fun _ d => descriptor_shape d) t he

/-- The existing out-of-range convention is kept explicitly. -/
theorem lookup_default_shape {n : Nat} (t : LocatedTree Descriptor 0 n) (k : Nat) :
    ((t.render render).get? k).getD "" = "" ∨
      Shape (((t.render render).get? k).getD "") := by
  cases he : (t.render render).get? k with
  | none => exact Or.inl rfl
  | some s => exact Or.inr (lookup_shape t he)

/-- Exact continue inversion also holds for the public defaulting lookup. -/
theorem lookup_default_continue_index {n : Nat} (t : LocatedTree Descriptor 0 n)
    (k : Nat) (odd : Bool)
    (he : ((t.render render).get? k).getD "" = continueLabel odd) :
    k = continueIndex odd := by
  cases hx : (t.render render).get? k with
  | none =>
      rw [hx] at he
      cases odd <;> simp [continueLabel] at he
  | some s =>
      rw [hx] at he
      exact lookup_continue_index t k odd (hx.trans (congrArg some he))

/-- Complete exact preimage theorem for the actual defaulting lookup. Both
directions follow from constructor and tree laws, without closed path checks. -/
theorem lookup_default_continue_iff {n : Nat} (t : LocatedTree Descriptor 0 n)
    (k : Nat) (odd : Bool) (hn : continueIndex odd < n) :
    ((t.render render).get? k).getD "" = continueLabel odd ↔ k = continueIndex odd := by
  constructor
  · exact lookup_default_continue_index t k odd
  · intro hk
    obtain ⟨s, hs⟩ := t.lookup_exists render k (by omega)
    have hp := LocatedTree.lookup_property render
      (fun i s => i = continueIndex odd → s = continueLabel odd)
      (fun _ d => render_at_continue d odd) t hs
    rw [hs]
    exact hp (by simpa only [Nat.zero_add] using hk)

/-- A target ending in a character other than `]` or `k` cannot be a
dictionary value. In particular this excludes each nonzero frame suffix;
only its final digit needs a short literal fact in the downstream adapter. -/
theorem lookup_default_ne_of_last {n : Nat} (t : LocatedTree Descriptor 0 n)
    (k : Nat) (s : String) (c : Char) (hc : s.toList.getLast? = some c)
    (hclose : c ≠ ']') (hseed : c ≠ 'k') :
    ((t.render render).get? k).getD "" ≠ s := by
  intro he
  rcases lookup_default_shape t k with hempty | hshape
  · rw [he] at hempty
    rw [hempty] at hc
    cases hc
  · rw [he] at hshape
    rcases hshape.2.1 with hlast | hlast
    · exact hclose (Option.some.inj (hc.symm.trans hlast))
    · exact hseed (Option.some.inj (hc.symm.trans hlast))

end Tile.Checker.Q6LabelDescriptor
