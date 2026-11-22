/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedCore
import Lean.Elab.Tactic

/-!
# Separation of literal stems from literal heads, from the first differing character

`Tile.Construction.Family.OwnedCore.Sep p H` says that the stem `p` is prefix-incomparable with
every head of `H`. For character lists this is the same as `Clash`: the two lists differ at a
position below both lengths. A clash is inherited by all extensions of both sides (`clash_ext`), so
a stem with a literal tag `t` (`p = t ++ r`) separates from `H` as soon as `t` clashes with every
head (`sep_of_tag`), and the rest `r` is never spelled.

`sep_all_of_lists` takes the stems and heads decoded once to character lists; the remaining
check compares character literals only, up to the first difference. The tactic `stem_sep`
closes `∀ p ∈ P, Sep p H` for literal lists `P` and `H`: it reads the string literals, the
kernel checks the two decodings by `Eq.refl` and the clash table by `decide`. This is a witness
checker over constant lists (one differing character per stem-head pair), for stem tables that
are written out by hand; stems produced by a spelling function get form lemmas instead.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StemClash

open Tile.Construction.Family.OwnedCore

/-- `a` and `b` differ at some position below both lengths. -/
def Clash : List Char → List Char → Bool
  | x :: xs, y :: ys => x != y || Clash xs ys
  | _, _ => false

/-- A clash survives any extension of both sides. -/
theorem clash_ext :
    ∀ {a b a' b' : List Char}, Clash a b = true → a <+: a' → b <+: b' → ¬ a' <+: b'
  | [], _, _, _, h, _, _ => by simp [Clash] at h
  | _ :: _, [], _, _, h, _, _ => by simp [Clash] at h
  | x :: xs, y :: ys, a', b', h, ⟨ra, ha⟩, ⟨rb, hb⟩ => by
    subst ha; subst hb
    rintro ⟨r, hr⟩
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hr
    obtain ⟨hxy, hr⟩ := hr
    simp only [Clash, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · exact h hxy
    · exact clash_ext h (List.prefix_append xs ra) (List.prefix_append ys rb)
        ⟨r, by rw [List.append_assoc]; exact hr⟩

theorem clash_comm : ∀ a b : List Char, Clash a b = Clash b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [Clash, clash_comm xs ys]
    cases h : (x == y) <;> simp_all [bne, BEq.comm]

/-- Separation of a stem list from a head list, from the clash of their character lists. -/
theorem sep_all_of_lists {P H : List String} {PL HL : List (List Char)}
    (hP : P.map String.toList = PL) (hH : H.map String.toList = HL)
    (h : PL.all (fun a => HL.all (fun b => Clash a b)) = true) : ∀ p ∈ P, Sep p H := by
  intro p hp q hq
  have ha : p.toList ∈ PL := hP ▸ List.mem_map_of_mem hp
  have hb : q.toList ∈ HL := hH ▸ List.mem_map_of_mem hq
  have hc : Clash p.toList q.toList = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h _ ha) _ hb
  refine ⟨clash_ext hc (List.prefix_refl _) (List.prefix_refl _), ?_⟩
  rw [clash_comm] at hc
  exact clash_ext hc (List.prefix_refl _) (List.prefix_refl _)

/-- A common prefix does not change a clash. -/
theorem clash_append_left : ∀ (x a b : List Char), Clash (x ++ a) (x ++ b) = Clash a b
  | [], _, _ => rfl
  | c :: x, a, b => by
    simp only [List.cons_append, Clash, bne_self_eq_false, Bool.false_or]
    exact clash_append_left x a b

/-- A clash survives extending both sides, as a `Clash` fact. -/
theorem clash_mono : ∀ {a b : List Char} (c d : List Char), Clash a b = true →
    Clash (a ++ c) (b ++ d) = true
  | [], _, _, _, h => by simp [Clash] at h
  | _ :: _, [], _, _, h => by simp [Clash] at h
  | x :: xs, y :: ys, c, d, h => by
    simp only [List.cons_append, Clash, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (clash_mono c d h)

/-- Separation from a clash with every head. -/
theorem sep_of_clash {p : String} {H : List String}
    (h : ∀ q ∈ H, Clash p.toList q.toList = true) : Sep p H := by
  intro q hq
  have hc := h q hq
  refine ⟨clash_ext hc (List.prefix_refl _) (List.prefix_refl _), ?_⟩
  rw [clash_comm] at hc
  exact clash_ext hc (List.prefix_refl _) (List.prefix_refl _)

/-! ### Heads of the north17 base stations, by their form

A base station label is `northBase ++ port ++ "[" ++ …` with `port` one of `northPorts`. A head
list `H` is covered (`NorthCover Q HO H`) when every head is such a label whose continuation
after `port[` begins with some `q ∈ Q`, or a head of the literal list `HO` that clashes with
`northBase`. A base stem then separates from `H` by its port word or, at the same port, by its
continuation (`sep_cover_north`); any other stem by one clash with `northBase` and its clashes
with `HO` (`sep_cover_other`). -/

/-- The common prefix of the north17 base station labels. -/
def northBase : String := "c43-r1-north[north17[base,"

/-- The port words of the north17 base stations. -/
def northPorts : List String :=
  ["lo", "ln", "bi", "cp", "branch", "q", "d", "sa", "store", "np", "even-jog", "even-drop",
   "odd-repair", "return"]

/-- The port words are prefix-free once closed by `[` (a fact about 14 short words). -/
theorem northPorts_clash :
    ∀ w ∈ northPorts.map String.toList, ∀ w' ∈ northPorts.map String.toList, w ≠ w' →
    Clash (w ++ ['[']) (w' ++ ['[']) = true := by decide +kernel

/-- Two base continuations: different ports clash in the port word, the same port in what
follows `[`. -/
theorem port_clash {w w' t q : List Char} (u : List Char)
    (hw : w ∈ northPorts.map String.toList) (hw' : w' ∈ northPorts.map String.toList)
    (htq : Clash t q = true) : Clash (w ++ '[' :: t) (w' ++ '[' :: (q ++ u)) = true := by
  by_cases e : w = w'
  · subst e
    rw [clash_append_left]
    simp only [Clash, bne_self_eq_false, Bool.false_or]
    have h := clash_mono [] u htq
    rwa [List.append_nil] at h
  · have h := clash_mono t (q ++ u) (northPorts_clash w hw w' hw' e)
    simpa only [List.append_assoc, List.singleton_append] using h

/-- Every head of `H` is a base label continuing with some `q ∈ Q` after its port, or a head of
`HO` that clashes with `northBase`. -/
def NorthCover (Q : List (List Char)) (HO H : List String) : Prop :=
  ∀ h ∈ H, (∃ w ∈ northPorts.map String.toList, ∃ q ∈ Q, ∃ u,
      h.toList = northBase.toList ++ (w ++ '[' :: (q ++ u))) ∨
    (h ∈ HO ∧ Clash northBase.toList h.toList = true)

/-- A base stem `northBase ++ port ++ "[" ++ t` separates from a covered `H` when `t` clashes
with every continuation of `Q`. -/
theorem sep_cover_north {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    {w : List Char} (hw : w ∈ northPorts.map String.toList) (p : String) {t : List Char}
    (hp : p.toList = northBase.toList ++ (w ++ '[' :: t)) (hq : ∀ q ∈ Q, Clash t q = true) :
    Sep p H := by
  apply sep_of_clash
  intro h hh
  rw [hp]
  rcases c h hh with ⟨w', hw', q, hq', u, hu⟩ | ⟨_, hc⟩
  · rw [hu, clash_append_left]
    exact port_clash u hw hw' (hq q hq')
  · have h' := clash_mono (w ++ '[' :: t) [] hc
    rwa [List.append_nil] at h'

/-- Any other stem separates from a covered `H` by one clash with `northBase` and its clashes
with the literal heads `HO`. -/
theorem sep_cover_other {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    (p : String) (hb : Clash p.toList northBase.toList = true)
    (ho : ∀ h ∈ HO, Clash p.toList h.toList = true) : Sep p H := by
  apply sep_of_clash
  intro h hh
  rcases c h hh with ⟨w', _, q, _, u, hu⟩ | ⟨hmem, _⟩
  · rw [hu]
    have h' := clash_mono [] (w' ++ '[' :: (q ++ u)) hb
    rwa [List.append_nil] at h'
  · exact ho h hmem

/-- One stem of a cover check: `some (w, t)` for a base stem `northBase ++ w ++ "[" ++ t` (its port
`w` and tail `t` clash with every continuation of `Q`), `none` for another stem (clashes with
`northBase` and with every head of `HO`). All arguments are character lists. -/
def entryOK (Q : List (List Char)) (NB : List Char) (PL HOL : List (List Char)) :
    Option (List Char × List Char) × List Char → Bool
  | (some (w, t), s) =>
    decide (s = NB ++ (w ++ '[' :: t)) && decide (w ∈ PL) && Q.all (fun q => Clash t q)
  | (none, s) => Clash s NB && HOL.all (fun b => Clash s b)

/-- **Cover check for a stem list.** The stems `P`, decoded once, are classified by `E`; one
Boolean check over `E` separates every stem from a covered `H`. -/
theorem sep_cover_entries {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    {P : List String} {E : List (Option (List Char × List Char) × List Char)}
    {NB : List Char} {PL HOL : List (List Char)}
    (hNB : northBase.toList = NB) (hPL : northPorts.map String.toList = PL)
    (hHO : HO.map String.toList = HOL) (hP : P.map String.toList = E.map Prod.snd)
    (hE : E.all (entryOK Q NB PL HOL) = true) : ∀ p ∈ P, Sep p H := by
  intro p hp
  have hm : p.toList ∈ E.map Prod.snd := hP ▸ List.mem_map_of_mem hp
  obtain ⟨⟨o, s⟩, he, hs⟩ := List.mem_map.mp hm
  have hx : entryOK Q NB PL HOL (o, s) = true := List.all_eq_true.mp hE (o, s) he
  dsimp only at hs
  subst hs
  rcases o with _ | ⟨w, t⟩
  · simp only [entryOK, Bool.and_eq_true, List.all_eq_true] at hx
    obtain ⟨hb, ho⟩ := hx
    exact sep_cover_other c p (by rw [hNB]; exact hb)
      (fun h hh => ho _ (hHO ▸ List.mem_map_of_mem hh))
  · simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx
    obtain ⟨⟨hst, hw⟩, hq⟩ := hx
    exact sep_cover_north c (hPL ▸ hw) p (by rw [hNB]; exact hst) hq

/-- One head of a cover check (character lists): a base label `NB ++ w ++ "[" ++ q ++ …` with
`w ∈ PL` and `q ∈ Q`, or a head of `HOL` that clashes with `NB`. -/
def headOK (Q : List (List Char)) (NB : List Char) (PL HOL : List (List Char)) (h : List Char) :
    Bool :=
  PL.any (fun w => Q.any (fun q => (NB ++ (w ++ '[' :: q)).isPrefixOf h)) ||
    (decide (h ∈ HOL) && Clash NB h)

/-- **Cover check for a head list.** The heads `H`, decoded once, are checked by one Boolean
pass (`headOK`), instead of one certificate per head. -/
theorem cover_of_check {Q : List (List Char)} {HO H : List String} {NB : List Char}
    {PL HOL HL : List (List Char)}
    (hNB : northBase.toList = NB) (hPL : northPorts.map String.toList = PL)
    (hHO : HO.map String.toList = HOL) (hH : H.map String.toList = HL)
    (hc : HL.all (headOK Q NB PL HOL) = true) : NorthCover Q HO H := by
  intro h hh
  have hm : h.toList ∈ HL := hH ▸ List.mem_map_of_mem hh
  have hx := List.all_eq_true.mp hc h.toList hm
  simp only [headOK, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hx
  rcases hx with ⟨w, hw, q, hq, hpre⟩ | ⟨hmem, hcl⟩
  · obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.mp hpre
    refine Or.inl ⟨w, hPL ▸ hw, q, hq, u, ?_⟩
    rw [hNB, ← hu]
    simp only [List.append_assoc, List.cons_append]
  · refine Or.inr ⟨?_, by rw [hNB]; exact hcl⟩
    rw [← hHO] at hmem
    obtain ⟨h', hh', he⟩ := List.mem_map.mp hmem
    have e : h' = h := by
      calc h' = String.ofList h'.toList := (String.ofList_toList).symm
        _ = String.ofList h.toList := by rw [he]
        _ = h := String.ofList_toList
    exact e ▸ hh'

open Lean Meta in
/-- The string literals of a literal list (read through definitions and `::`). -/
partial def literalStrings (xs : Expr) : MetaM (List String) := do
  -- Definitions are unfolded at default transparency whatever the caller's setting: the tactics
  -- built on this run inside `with_reducible` blocks of their consumers.
  let xs ← withDefault <| whnf xs
  if xs.isAppOf ``List.nil then return []
  unless xs.isAppOfArity ``List.cons 3 do throwError "stem_sep: expected a literal list, got {xs}"
  let args := xs.getAppArgs
  let lit ← withDefault <| whnf args[1]!
  let some value := getStringValue? lit
    | throwError "stem_sep: expected a string literal, got {lit}"
  return value :: (← literalStrings args[2]!)

open Lean Meta in
/-- `xs.map String.toList = cs` by `Eq.refl`, the kernel decoding the literals of `xs`. For a
closed `xs` the fact is an auxiliary lemma, shared by every use with the same list in the
module, so each list is decoded once. -/
private def decoded (xs cs : Expr) : MetaM Expr := do
  let lhs ← mkAppM ``List.map #[mkConst ``String.toList, xs]
  let ty ← mkEq lhs cs
  let pf ← mkEqRefl cs
  if ty.hasFVar || ty.hasMVar then return pf
  return mkConst (← mkAuxLemma [] ty pf)

open Lean Meta Elab Tactic in
/-- Close `∀ p ∈ P, Sep p H` for literal lists `P`, `H` by `sep_all_of_lists`. -/
elab "stem_sep" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let lstr := mkApp (mkConst ``List [0]) (mkConst ``String)
  let P ← mkFreshExprMVar lstr
  let H ← mkFreshExprMVar lstr
  let pat ← withLocalDeclD `p (mkConst ``String) fun p => do
    let mem ← mkAppM ``Membership.mem #[P, p]
    let body ← withLocalDeclD `hp mem fun hp =>
      mkForallFVars #[hp] (mkApp2 (mkConst ``Tile.Construction.Family.OwnedCore.Sep) p H)
    mkForallFVars #[p] body
  unless (← isDefEq pat ty) do throwError "stem_sep: goal is not `∀ p ∈ P, Sep p H`: {ty}"
  let P ← instantiateMVars P
  let H ← instantiateMVars H
  let pc := toExpr ((← literalStrings P).map String.toList)
  let hc := toExpr ((← literalStrings H).map String.toList)
  let lchar := mkApp (mkConst ``List [0]) (mkConst ``Char)
  let clash ← mkAppM ``List.all #[pc, ← withLocalDeclD `a lchar fun a => do
    mkLambdaFVars #[a] (← mkAppM ``List.all #[hc, ← withLocalDeclD `b lchar fun b => do
      mkLambdaFVars #[b] (mkApp2 (mkConst ``Clash) a b)])]
  let hcl ← mkDecideProof (← mkEq clash (mkConst ``Bool.true))
  let proof := mkAppN (mkConst ``sep_all_of_lists) #[P, H, pc, hc,
    ← decoded P pc, ← decoded H hc, hcl]
  goal.assign proof
  replaceMainGoal []


open Lean Meta Elab Tactic in
/-- Close `∀ p ∈ P, Sep p H` for a literal list `P` from a cover `c : NorthCover Q HO H` by
`sep_cover_entries`: the elaborator classifies each stem (a base stem by its port, any other
stem), the literal lists are decoded once (`decoded`), and one Boolean check over the
classified stems is left to the kernel. -/
elab "stem_sep_cover " c:term : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let lstr := mkApp (mkConst ``List [0]) (mkConst ``String)
  let P ← mkFreshExprMVar lstr
  let H ← mkFreshExprMVar lstr
  let pat ← withLocalDeclD `p (mkConst ``String) fun p => do
    let mem ← mkAppM ``Membership.mem #[P, p]
    let body ← withLocalDeclD `hp mem fun hp =>
      mkForallFVars #[hp] (mkApp2 (mkConst ``Tile.Construction.Family.OwnedCore.Sep) p H)
    mkForallFVars #[p] body
  unless (← isDefEq pat ty) do
    throwError "stem_sep_cover: goal is not `∀ p ∈ P, Sep p H`: {ty}"
  let P ← instantiateMVars P
  let cE ← Tactic.elabTerm c none
  let cTy ← instantiateMVars (← inferType cE)
  unless cTy.isAppOfArity ``NorthCover 3 do
    throwError "stem_sep_cover: expected a proof of `NorthCover Q HO H`, got {cTy}"
  let cArgs := cTy.getAppArgs
  let Q := cArgs[0]!
  let HO := cArgs[1]!
  let ps ← literalStrings P
  let some b := getStringValue? (← withDefault <| whnf (mkConst ``northBase))
    | throwError "northBase"
  let ports ← literalStrings (mkConst ``northPorts)
  let hos ← literalStrings HO
  let entries : List (Option (List Char × List Char) × List Char) := ps.map fun p =>
    let pc := p.toList
    let base : Option (List Char × List Char) :=
      if b.toList.isPrefixOf pc then
        let r := pc.drop b.length
        match ports.find? (fun w => (w.toList ++ ['[']).isPrefixOf r) with
        | some w => some (w.toList, r.drop (w.length + 1))
        | none => none
      else none
    (base, pc)
  let eE := toExpr entries
  let nbE := toExpr b.toList
  let plE := toExpr (ports.map String.toList)
  let holE := toExpr (hos.map String.toList)
  let elemTy := (← inferType eE).appArg!
  let pairArgs := elemTy.getAppArgs
  let sndE := mkApp2 (mkConst ``Prod.snd [levelZero, levelZero]) pairArgs[0]! pairArgs[1]!
  let rhs ← mkAppM ``List.map #[sndE, eE]
  let hP ← decoded P rhs
  let hPL ← decoded (mkConst ``northPorts) plE
  let hHO ← decoded HO holE
  let nbTy ← mkEq (mkApp (mkConst ``String.toList) (mkConst ``northBase)) nbE
  let hNB := mkConst (← mkAuxLemma [] nbTy (← mkEqRefl nbE))
  let okE := mkAppN (mkConst ``entryOK) #[Q, nbE, plE, holE]
  let hE ← mkDecideProof (← mkEq (← mkAppM ``List.all #[eE, okE]) (mkConst ``Bool.true))
  let H ← instantiateMVars H
  let proof := mkAppN (mkConst ``sep_cover_entries)
    #[Q, HO, H, cE, P, eE, nbE, plE, holE, hNB, hPL, hHO, hP, hE]
  goal.assign proof
  replaceMainGoal []

open Lean Meta Elab Tactic in
/-- Close `NorthCover Q HO H` for literal lists `HO`, `H` by `cover_of_check`: the literal lists
are decoded once (`decoded`) and one Boolean check over the heads is left to the kernel. -/
elab "north_cover" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOfArity ``NorthCover 3 do
    throwError "north_cover: goal is not `NorthCover Q HO H`: {ty}"
  let args := ty.getAppArgs
  let Q := args[0]!
  let HO := args[1]!
  let H := args[2]!
  let some b := getStringValue? (← withDefault <| whnf (mkConst ``northBase))
    | throwError "northBase"
  let ports ← literalStrings (mkConst ``northPorts)
  let hos ← literalStrings HO
  let hs ← literalStrings H
  let nbE := toExpr b.toList
  let plE := toExpr (ports.map String.toList)
  let holE := toExpr (hos.map String.toList)
  let hlE := toExpr (hs.map String.toList)
  let nbTy ← mkEq (mkApp (mkConst ``String.toList) (mkConst ``northBase)) nbE
  let hNB := mkConst (← mkAuxLemma [] nbTy (← mkEqRefl nbE))
  let hPL ← decoded (mkConst ``northPorts) plE
  let hHO ← decoded HO holE
  let hH ← decoded H hlE
  let okE := mkAppN (mkConst ``headOK) #[Q, nbE, plE, holE]
  let hc ← mkDecideProof (← mkEq (← mkAppM ``List.all #[hlE, okE]) (mkConst ``Bool.true))
  goal.assign (mkAppN (mkConst ``cover_of_check)
    #[Q, HO, H, nbE, plE, holE, hlE, hNB, hPL, hHO, hH, hc])
  replaceMainGoal []

end Tile.Construction.Passes.Delay.StemClash
