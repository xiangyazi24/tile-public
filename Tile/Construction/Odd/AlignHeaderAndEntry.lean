/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.Select
import Tile.Construction.Select.StockSpell
import Tile.Construction.Select.GateKinds
import Tile.Construction.Return.KeyedReturnLinks
import Tile.Construction.Select.SeamReification
import Tile.Construction.Native.SelectClassifierInverse
import Tile.Construction.Tower.StarTransfer
import Tile.Construction.Family.CodebookPremisesProved
import Tile.Construction.Transport.TrunkTraces

/-!
# Odd ALIGN whole-U* inverse and initial dispatch reification

Repair01 source 615e10ed6e538971c775924f4c80357b53271f352b215da43e544a3d05cdafcc
failed with 2 diagnostics after the initial 17. These revised bytes are unchecked.
Source pin: fc9390b0be4f4fbbb41b9566916c7014f0fade19.
Feedback: fda6c982afe688e54b6cdb260e59cbdf56aabbe6.
Task: TILE_RELATIVE_EXTENSION_LEAN_20261017, checkpoint 49, repair 02.
Public claims and original source objects are preserved. No caller premise,
resource increase, stock/state/row census, table or shard is introduced.
This candidate addresses the complete arbitrary-U* odd ALIGN tile inverse
and an exact source Dispatch.Occurrence construction. Checkpoint50 remains
frozen and awaits this dependency's designated CHECK.
-/

/- Consolidated source component: EvenAlignExclusion.lean -/
/-!
# Even native SELECT stock cannot receive the odd ALIGN launch


The installed `stock_valid` contract already excludes all route-private codes
from an even station-stock face. The remaining argument is at the original
descriptor constructors. Every non-`northl` head is immediately disjoint from
`lo[o`; the actual even descriptor tree's `northl` bodies start with `n` or
`o[e`. Store constructors have their fixed `store` head.

The tree invariant below folds the actual source constructors. It does not
construct a replacement dictionary, enumerate labels, rows, states or stock,
call a Boolean table checker, or assume a new forward-face classifier.
Private route aliases are deliberately left unrestricted. The theorem is
stronger than the requested `-z` specialization: it excludes the label on
every face of the retained even station stock.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker
open Tile.Checker.CBPDescriptor
open Tile.Construction.Select.Select
open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

/-- The first parity-discriminating literal of the requested odd launch. -/
def oddLaunchHead : String := ":north[north17[base,lo[o"

/-- Only the `northl` constructor needs an additional source-body fact.
All other head constructors, and all store roles, already separate. -/
def DescriptorGood {i : Nat} : Template false i → Prop
  | .nonStore _ _ .northl body =>
      body.toList.head? = some 'n' ∨ body.toList.take 3 = ['o', '[', 'e']
  | _ => True

/-- A structural invariant over the original positioned descriptor tree. -/
def AllGood : {lo n : Nat} → LocatedTree (Template false) lo n → Prop
  | _, _, .leaf _ => True
  | _, _, .node left value right =>
      AllGood left ∧ DescriptorGood value ∧ AllGood right

/-- Lookup transports an invariant of source constructors. This generic
induction does not inspect an array, a stock, or any station-state values. -/
theorem allGood_lookup {lo n : Nat}
    (tree : LocatedTree (Template false) lo n) :
    AllGood tree → ∀ {j : Nat} {value : Nat × Bool × String},
    (tree.render Template.render).get? j = some value →
    ∃ (i : Nat) (descriptor : Template false i),
      DescriptorGood descriptor ∧ value = Template.render i descriptor := by
  induction tree with
  | leaf =>
      intro _ j value h
      simp [LocatedTree.render, IndexTree.T.get?] at h
  | node left descriptor right ihl ihr =>
      intro hall j value h
      obtain ⟨hleft, hdescriptor, hright⟩ := hall
      simp only [LocatedTree.render, IndexTree.T.get?, LocatedTree.render_size] at h
      split_ifs at h with hlt heq
      · exact ihl hleft h
      · exact ⟨_, descriptor, hdescriptor, (Option.some.inj h).symm⟩
      · exact ihr hright h

/-- The original even descriptor constructors expose the required `n` or
`o[e` prefix. The eight constants are the existing source tree's subtrees,
not new certificate shards or a newly generated table. Only the `northl`
branches leave nontrivial goals, each discharged by its literal prefix. -/
theorem even_descriptors_good : AllGood evenTemplatesDescTree := by
  simp only [evenTemplatesDescTree,
    evenTemplatesDescBlock0, evenTemplatesDescBlock1,
    evenTemplatesDescBlock2, evenTemplatesDescBlock3,
    evenTemplatesDescBlock4, evenTemplatesDescBlock5,
    evenTemplatesDescBlock6, evenTemplatesDescBlock7,
    AllGood, DescriptorGood, true_and, and_true]
  repeat' apply And.intro
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

private theorem body_of_head_n (body : String)
    (h : body.toList.head? = some 'n') : ∃ rest, body = "n" ++ rest := by
  cases hbody : body.toList with
  | nil => simp [hbody] at h
  | cons c cs =>
      have hc : c = 'n' := Option.some.inj (by simpa [hbody] using h)
      subst c
      refine ⟨String.ofList cs, ?_⟩
      apply String.toList_injective
      simpa [String.toList_append] using hbody

private theorem body_of_take_oe (body : String)
    (h : body.toList.take 3 = ['o', '[', 'e']) :
    ∃ rest, body = "o[e" ++ rest := by
  refine ⟨String.ofList (body.toList.drop 3), ?_⟩
  apply String.toList_injective
  simp only [String.toList_append, String.toList_ofList]
  change body.toList = ['o', '[', 'e'] ++ body.toList.drop 3
  rw [← h, List.take_append_drop]

/-- The finite alternatives here are the original semantic head constructors,
not class ordinals, template entries, source states, or physical tiles. -/
private theorem nonNorthl_safe (head : Head) (hne : head ≠ .northl) :
    NoB head.text ∧
      ¬ head.text.toList <+: oddLaunchHead.toList ∧
      ¬ oddLaunchHead.toList <+: head.text.toList := by
  cases head <;> first | exact False.elim (hne rfl) | decide

/-- Reassociate symbolic strings before comparing their fixed literal heads.
The arbitrary payload is never reduced by definitional equality. -/
private theorem append_head_merge (front head lead rest : String) :
    front ++ head ++ (lead ++ rest) = front ++ (head ++ lead) ++ rest := by
  simp only [String.append_assoc]

/-- Reuse the original grammar's byte theorem at its northl head. -/
private theorem northl_noB : NoB (Head.text .northl) := by
  exact qHeads_noByte (Head.text .northl).toList (by decide)

/-- Factor the original store renderer uniformly in parity and all four
fields. Generalizing the field tuple keeps the role's indexed match out of
the string calculation; only append associativity remains. -/
private theorem store_text_head {odd : Bool} (role : StoreRole odd) :
    ∃ rest, role.text = "c43-r1-BF0" ++ ":north[north17[base,store[" ++ rest := by
  unfold StoreRole.text StoreRole.body
  generalize role.fields = fields
  rcases fields with ⟨parity, readBit, writeBit, tail⟩
  dsimp only
  let rest : String :=
    parity ++ "," ++ parity ++ ":k{0}," ++
      (if readBit then "1" else "0") ++ "," ++
      (if writeBit then "1" else "0") ++ "," ++
      parity ++ ":k{1}," ++ tail ++ "]]]"
  refine ⟨rest, ?_⟩
  have hprefix : "c43-r1-BF0:" ++ "north[north17[base,store[" =
      "c43-r1-BF0" ++ ":north[north17[base,store[" := by rfl
  simpa only [rest, String.append_assoc] using
    congrArg (fun Q : String => Q ++ rest) hprefix

/-- Every good original descriptor has a literal separating head before
any placeholder, even when its arbitrary remainder is unrestricted. -/
theorem descriptor_separating_head {i : Nat}
    (descriptor : Template false i) (hgood : DescriptorGood descriptor) :
    ∃ Q R, NoB Q ∧
      (¬ Q.toList <+: oddLaunchHead.toList ∧
        ¬ oddLaunchHead.toList <+: Q.toList) ∧
      (Template.render i descriptor).2.2 = "c43-r1-BF0" ++ Q ++ R := by
  cases descriptor with
  | nonStore ar km head body =>
      by_cases hhead : head = .northl
      · subst head
        rcases hgood with hn | he
        · obtain ⟨rest, rfl⟩ := body_of_head_n body hn
          refine ⟨":north[north17[base,ln", rest,
            NoB.append (y := "n") northl_noB (by decide), by decide, ?_⟩
          exact (append_head_merge "c43-r1-BF0" (Head.text .northl) "n" rest).trans
            (congrArg (fun Q : String => "c43-r1-BF0" ++ Q ++ rest)
              (show Head.text .northl ++ "n" = ":north[north17[base,ln" from rfl))
        · obtain ⟨rest, rfl⟩ := body_of_take_oe body he
          refine ⟨":north[north17[base,lo[e", rest,
            NoB.append (y := "o[e") northl_noB (by decide), by decide, ?_⟩
          exact (append_head_merge "c43-r1-BF0" (Head.text .northl) "o[e" rest).trans
            (congrArg (fun Q : String => "c43-r1-BF0" ++ Q ++ rest)
              (show Head.text .northl ++ "o[e" = ":north[north17[base,lo[e" from rfl))
      · obtain ⟨hNoB, hsep⟩ := nonNorthl_safe head hhead
        exact ⟨head.text, body, hNoB, hsep, rfl⟩
  | store role =>
      obtain ⟨rest, htext⟩ := store_text_head role
      exact ⟨":north[north17[base,store[", rest, noB_store, by decide, htext⟩

/-- The actual array lookup is the erasure of the original good tree.
No private-label lookup is admitted here. -/
theorem even_template_separating_head (c ar : Nat) (km : Bool) (template : String)
    (h : evenTemplates[c]? = some (ar, km, template)) :
    ∃ Q R, NoB Q ∧
      (¬ Q.toList <+: oddLaunchHead.toList ∧
        ¬ oddLaunchHead.toList <+: Q.toList) ∧
      template = "c43-r1-BF0" ++ Q ++ R := by
  change (evenTemplatesDescTree.render Template.render).toList.toArray[c]? = _ at h
  rw [LocatedTree.array_lookup_eq] at h
  obtain ⟨i, descriptor, hgood, hvalue⟩ :=
    allGood_lookup evenTemplatesDescTree even_descriptors_good h
  obtain ⟨Q, R, hQ, hsep, htext⟩ := descriptor_separating_head descriptor hgood
  rw [← hvalue] at htext
  exact ⟨Q, R, hQ, hsep, htext⟩

/-- Direct spelling of the existing keyed-return launch, with its true target
parity. The side split is only the four namespace prefixes. -/
theorem odd_align_launch_exact (side : Fin 4) :
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .align =
      "c43-r1-" ++ ("BF" ++ toString side.val) ++ oddLaunchHead ++
        ",o:kH.al,3]]]" := by
  fin_cases side <;> rfl

/-- Any valid even template spelling separates from the odd ALIGN launch.
The existing placeholder/side-substitution theorem retains the proved head. -/
theorem valid_even_spell_ne_odd_align (side : Fin 4) (l : Label)
    (ht : ∃ value, evenTemplates[l.1]? = some value)
    (hv : ∃ value, nativeSpell? false l = some value) :
    spell side (false, l) ≠
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .align := by
  intro heq
  obtain ⟨⟨ar, km, template⟩, htemplate⟩ := ht
  obtain ⟨value, hvalue⟩ := hv
  obtain ⟨Q, R, hQ, hsep, htext⟩ :=
    even_template_separating_head l.1 ar km template htemplate
  subst template
  obtain ⟨R', hspell⟩ := spell_head_some false side l Q R ar km
    (by simpa only [Bool.false_eq_true, if_false] using htemplate) hQ value hvalue
  have hchars := congrArg String.toList
    (hspell.symm.trans (heq.trans (odd_align_launch_exact side)))
  simp only [String.toList_append, List.append_assoc] at hchars
  have htail : Q.toList ++ R'.toList =
      oddLaunchHead.toList ++ (",o:kH.al,3]]]" : String).toList :=
    List.append_cancel_left
      (List.append_cancel_left (List.append_cancel_left hchars))
  exact prefix_contra htail hsep.1 hsep.2

/-- Reuse the installed stock-validity contract; no new stock check. -/
theorem even_stock_valid (side : Fin 4) :
    stockCheck (Tile.Construction.Family.Select.evenData side) = true := by
  fin_cases side
  · exact stockCheck_BF
  · exact stockCheck_BF1e
  · exact stockCheck_BF2e
  · exact stockCheck_BF3e

/-- Strong source statement: every face of an even station/extras stock tile
is excluded, while route-private spellings remain outside this theorem. -/
theorem even_stock_face_ne_odd_align (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.evenData side).stock)
    (e : Direction 3) (l : Label) (hface : t e = some l) :
    spell side (false, l) ≠
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .align := by
  obtain ⟨htemplate, hspell⟩ := stock_valid (Tile.Construction.Family.Select.evenData side)
    (even_stock_valid side) l ⟨t, ht, e, hface⟩
  exact valid_even_spell_ne_odd_align side l htemplate hspell

/-- Requested native `-z` exclusion, stated on the literal spelled face. -/
theorem even_stock_zm_ne_odd_align (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.evenData side).stock) :
    (t Tile.Construction.Family.SelectKeyedRoute.zm).map (fun l => spell side (false, l)) ≠
      some (Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .align) := by
  intro h
  obtain ⟨l, hface, hspell⟩ := Option.map_eq_some_iff.mp h
  exact even_stock_face_ne_odd_align side t ht _ l hface hspell

end Tile.Construction.Passes.Out.EvenAlignExclusion

#check @Tile.Construction.Passes.Out.EvenAlignExclusion.valid_even_spell_ne_odd_align
#check @Tile.Construction.Passes.Out.EvenAlignExclusion.even_stock_face_ne_odd_align
#check @Tile.Construction.Passes.Out.EvenAlignExclusion.even_stock_zm_ne_odd_align
#print axioms Tile.Construction.Passes.Out.EvenAlignExclusion.even_descriptors_good
#print axioms Tile.Construction.Passes.Out.EvenAlignExclusion.valid_even_spell_ne_odd_align
#print axioms Tile.Construction.Passes.Out.EvenAlignExclusion.even_stock_face_ne_odd_align
#print axioms Tile.Construction.Passes.Out.EvenAlignExclusion.even_stock_zm_ne_odd_align


/- Consolidated source component: OddAlignSourceInverse.lean -/
/-!
# Odd ALIGN receiver: source-kind and spelling inverse

STATUS: LEAN_UNCOMPILED repair of the failed first native CHECK. These revised
bytes have not been parsed, elaborated, built, or kernel-checked.
Source pin: fc9390b0be4f4fbbb41b9566916c7014f0fade19.

The only local finite structural reduction is over the original four symbolic
slot shapes and the original five extras. Slot tails are handled one list
constructor at a time; a face lookup follows the existing balanced descriptor
tree instead of reducing the whole rendered array. It never traverses a state table,
transition-row list, generated stock, physical family, or inventory. No new
spelling table, descriptor tree, certificate shard, or resource override is
introduced. The source shape filter is analogous to the existing
Tile.Construction.Native.SelectClassifier.store_slots and extras_store_filter inverses.

In particular, class 101 is NOT treated as globally absent. It spells the
other odd launch shape with suffix 0, but the original source uses that class
on x faces. The -z filter preserves the whole original LU constructor.
-/

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignSourceInverse

open Tile.ATAM Tile.Geometry
open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Select.StoreSpelling
open Tile.Construction.Select.Select

/-! ## Exact original source facts -/

/-- The odd leaves have the same symbolic shapes, despite having different
machine tables. This statement does not identify their machines or rows. -/
theorem odd_slots_same (side : Fin 4) (b bp : Bool) :
    (Tile.Construction.Family.Select.oddData side).elbow.slots b bp =
        BF0o.data.elbow.slots b bp := by
  fin_cases side <;> rfl

theorem odd_luKind_same (side : Fin 4) :
    (Tile.Construction.Family.Select.oddData side).luKind = BF0o.data.luKind := by
  fin_cases side <;> rfl

theorem odd_wf (side : Fin 4) : (Tile.Construction.Family.Select.oddData side).WF := by
  fin_cases side
  · exact BF0o.data_wf
  · exact BF1o.data_wf
  · exact BF2o.data_wf
  · exact BF3o.data_wf

/-- Existing validity certificates are consumed at their proved strength. -/
theorem odd_stock_spell_valid (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock) (l : Label)
    (hl : t zm = some l) : ∃ v, nativeSpell? true l = some v := by
  have hc : stockCheckP true (Tile.Construction.Family.Select.oddData side).elbow = true := by
    fin_cases side
    · exact stockCheckP_BF0o
    · exact stockCheckP_BF1o
    · exact stockCheckP_BF2o
    · exact stockCheckP_BF3o
  exact (stock_validP true _ hc l ⟨t, ht, zm, hl⟩).2

/-- The five original extras have no -z face. -/
theorem odd_extras_zm_filter (side : Fin 4) :
    (Tile.Construction.Family.Select.oddData side).elbow.extras.filter (fun t => (t zm).isSome) =
        [] := by
  fin_cases side <;> rfl

/-- The original launch kind depends only on the source state. -/
theorem odd_lu_zm (side : Fin 4) (r : Row) :
    (Tile.Construction.Family.Select.oddData side).elbow.tile
        (Tile.Construction.Family.Select.oddData side).luKind r zm =
      some (5, [r.s]) := by
  fin_cases side <;> rfl

/-! ## The five separated source-face grammar heads -/

def oddLaunchHead : String := ":north[north17[base,lo[o,o:k"

/-- The only non-LU -z source roles are guide edges, bit input, odd repair,
return, and store. These are grammar heads, not a class/state/stock table. -/
def oddZmHeads : List (List Char) :=
  [[':', 'e'], nbChars ++ ['b'], nbChars ++ ['o'], nbChars ++ ['r'], storeChars]

theorem oddZmHeads_noB : ∀ Q ∈ oddZmHeads, NoB (String.ofList Q) := by
  decide

theorem oddZmHeads_sep : ∀ Q ∈ oddZmHeads,
    ¬ Q <+: oddLaunchHead.toList ∧ ¬ oddLaunchHead.toList <+: Q := by
  decide

/-- Read only this original symbolic kind's -z template. Blank faces are
separated automatically. A successful case retains a literal grammar head. -/
def separatedZmB (κ : Kind) : Bool :=
  match κ.face zm with
  | none => true
  | some (c, _) =>
      match oddTemplates[c]? with
      | none => false
      | some (_, _, T) => headListOK oddZmHeads T.toList

/-- Preserve the original descriptor and its lookup, avoiding normalization
of its full rendered list/array for every symbolic source face. -/
private theorem odd_template_lookup (c : Nat) :
    oddTemplates[c]? =
      (oddTemplatesDescTree.render Tile.Checker.CBPDescriptor.Template.render).get? c := by
  exact Tile.Checker.LocatedTree.array_lookup_eq
    Tile.Checker.CBPDescriptor.Template.render oddTemplatesDescTree c

/-- An exact internal reduction equation for the unchanged public predicate. -/
private theorem separatedZmB_eq_tree (κ : Kind) :
    separatedZmB κ =
      match κ.face zm with
      | none => true
      | some (c, _) =>
          match (oddTemplatesDescTree.render
              Tile.Checker.CBPDescriptor.Template.render).get? c with
          | none => false
          | some (_, _, T) => headListOK oddZmHeads T.toList := by
  unfold separatedZmB
  simp only [odd_template_lookup]

/-- A generic list-constructor invariant, with no replacement slot list or
cached lookup results. Each head obligation is independent of the tail. -/
private def AllSeparated : List Slot → Prop
  | [] => True
  | x :: xs => separatedZmB x.2.1 = true ∧ AllSeparated xs

private theorem filter_nil_of_allSeparated (xs : List Slot) (h : AllSeparated xs) :
    xs.filter (fun x => !separatedZmB x.2.1) = [] := by
  revert h
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
      intro h
      obtain ⟨hx, hxs⟩ := h
      simpa only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, if_false]
        using ih hxs

/-- Only the original symbolic shape tails are traversed. `And.intro`
exposes one source slot at a time; each remaining equality reduces one face
and one logarithmic lookup in the unchanged original descriptor tree. -/
private theorem odd_tail_separated (b bp : Bool) :
    AllSeparated (BF0o.data.elbow.slots b bp).tail := by
  cases b <;> cases bp
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (rw [separatedZmB_eq_tree] <;> rfl)

/-- Source-kind inverse over the ORIGINAL four slot shapes. No rows or
states are instantiated. Exactly the original whole LU survives. -/
theorem odd_launch_source_filter (side : Fin 4) (b bp : Bool) :
    ((Tile.Construction.Family.Select.oddData side).elbow.slots b bp).filter
        (fun x => !separatedZmB x.2.1) =
      [(pos (-1) 1 1, (Tile.Construction.Family.Select.oddData side).luKind, Mode.plain)] := by
  rw [odd_slots_same, odd_luKind_same]
  have hshape : BF0o.data.elbow.slots b bp =
      (pos (-1) 1 1, BF0o.data.luKind, Mode.plain) ::
        (BF0o.data.elbow.slots b bp).tail := by
    cases b <;> cases bp <;> rfl
  have hkeep : separatedZmB BF0o.data.luKind = false := by
    rw [separatedZmB_eq_tree] <;> rfl
  rw [hshape, List.filter_cons, hkeep,
    filter_nil_of_allSeparated _ (odd_tail_separated b bp)] <;> rfl

/-! ## Class 5 spelled at the actual ALIGN state -/

theorem odd_template_five :
    oddTemplates[5]? = some (1, false,
      ("c43-r1-BF0" ++ oddLaunchHead) ++ ("{0}" ++ ",3]]]")) := by
  exact Tile.Construction.Return.KeyedReturnLinks.template_of_list _ _ _ rfl

theorem odd_launch_exact (side : Fin 4) (s : Nat) (hs : s < stationNames.size) :
    spell side (true, (5, [s])) =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++
        (oddLaunchHead ++ (stationNames[s] ++ ",3]]]"))) := by
  unfold spell
  rw [nativeSpell_one_station true 5 s _ (by simpa using odd_template_five) hs,
    Option.getD_some]
  exact spell_one_exact side oddLaunchHead ",3]]]" _ (by decide) (by decide)
    (stationName_noB s hs) (by decide) (by decide)

theorem odd_align_exact (side : Fin 4) :
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .align =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++
        (oddLaunchHead ++ ("H.al" ++ ",3]]]"))) := by
  have hs : 0 < stationNames.size := by rw [stationNames_size]; omega
  have hn : stationNames[0]'hs = "H.al" := by
    have h := Tile.Construction.Return.KeyedReturnLinks.stationNames_al
    rw [Array.getElem?_eq_getElem hs] at h
    exact Option.some.inj h
  have hlaunch : spell side (true, (5, [0])) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .align :=
    (Tile.Construction.Return.KeyedReturnLinks.spell_launch side true).1
  rw [← hlaunch, odd_launch_exact side 0 hs, hn]

/-- Inversion at the actual odd class-5 template uses station-name grammar,
not any enumeration of station indices. -/
theorem odd_class5_align_inv (side : Fin 4) (l : Label) (v : String)
    (hc : l.1 = 5) (hv : nativeSpell? true l = some v)
    (h : spell side (true, l) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .align) : l = (5, [0]) := by
  have ht : (if true then oddTemplates else evenTemplates)[l.1]? =
      some (1, false, ("c43-r1-BF0" ++ oddLaunchHead) ++ ("{0}" ++ ",3]]]")) := by
    change oddTemplates[l.1]? = _
    simpa only [hc] using odd_template_five
  obtain ⟨a, ha, hl, rfl⟩ := nativeSpell_one_inv_station true l _ v ht hv
  have hs : spell side (true, l) =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++
        (oddLaunchHead ++ (stationNames[a] ++ ",3]]]"))) := by
    unfold spell
    rw [hv, Option.getD_some]
    exact spell_one_exact side oddLaunchHead ",3]]]" _ (by decide) (by decide)
      (stationName_noB a ha) (by decide) (by decide)
  rw [hs, odd_align_exact] at h
  simp only [String.append_right_inj, String.append_left_inj] at h
  have ha0 : a = 0 := Tile.Construction.Select.StoreSpelling.stationNames_al a (by
    rw [Array.getElem?_eq_getElem ha, h])
  exact Prod.ext hc (by simpa only [ha0] using hl)

/-! ## Source membership supplies its own classifier -/

/-- A separated original source head cannot become an ALIGN launch under
placeholder substitution or side substitution. -/
theorem head_ne_odd_align (side : Fin 4) (Q : List Char) (hQ : Q ∈ oddZmHeads)
    (R : String) :
    "c43-r1-" ++ ("BF" ++ toString side.val) ++ String.ofList Q ++ R ≠
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .align := by
  intro h
  rw [odd_align_exact] at h
  have hl := congrArg String.toList h
  simp only [String.toList_append, String.toList_ofList, List.append_assoc] at hl
  obtain ⟨h1, h2⟩ := oddZmHeads_sep Q hQ
  exact prefix_contra (List.append_cancel_left (List.append_cancel_left
    (List.append_cancel_left hl))) h1 h2

/-- The source constructor is recovered from its -z face and spelling.
The caller supplies no class equality or whole-tile classifier. -/
theorem odd_slot_of_align_spell (side : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)
    (l : Label) (hl : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r zm = some l)
    (v : String) (hv : nativeSpell? true l = some v)
    (hspell : spell side (true, l) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .align) :
    x.2.1 = (Tile.Construction.Family.Select.oddData side).luKind := by
  cases hs : separatedZmB x.2.1 with
  | false =>
      have hm : x ∈ ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp).filter
          (fun y => !separatedZmB y.2.1) :=
        List.mem_filter.mpr ⟨hx, by rw [hs]; rfl⟩
      rw [odd_launch_source_filter] at hm
      exact congrArg (fun y : Slot => y.2.1) (List.mem_singleton.mp hm)
  | true =>
      exfalso
      change (x.2.1.face zm).map
        (fun f => (f.1, f.2.map (evalSel (Tile.Construction.Family.Select.oddData side).elbow.keyOf
            r))) =
          some l at hl
      obtain ⟨⟨c, A⟩, hf, he⟩ := Option.map_eq_some_iff.mp hl
      have hc : c = l.1 := congrArg Prod.fst he
      unfold separatedZmB at hs
      rw [hf] at hs
      change (match oddTemplates[c]? with
        | none => false
        | some (_, _, T) => headListOK oddZmHeads T.toList) = true at hs
      cases ht : oddTemplates[c]? with
      | none => rw [ht] at hs; cases hs
      | some entry =>
          obtain ⟨ar, km, T⟩ := entry
          rw [ht] at hs
          obtain ⟨Q, hQ, R, hR⟩ := headListOK_spec (s := T) rfl hs
          have hlookup : (if true then oddTemplates else evenTemplates)[l.1]? =
              some (ar, km, "c43-r1-BF0" ++ String.ofList Q ++ R) := by
            change oddTemplates[l.1]? = _
            rw [← hc]
            rw [hR] at ht
            exact ht
          obtain ⟨R', hR'⟩ := spell_head_some true side l (String.ofList Q) R ar km
            hlookup (oddZmHeads_noB Q hQ) v hv
          exact head_ne_odd_align side Q hQ R' (hR'.symm.trans hspell)

/-- The actual odd station stock and matching ALIGN face determine the
entire original LU at source state zero. No row/state census is used. -/
theorem odd_align_source_inv (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock) (l : Label)
    (hl : t zm = some l)
    (hspell : spell side (true, l) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .align) :
    t = (Tile.Construction.Family.Select.oddData side).luTile 0 := by
  obtain ⟨v, hv⟩ := odd_stock_spell_valid side t ht l hl
  rcases ((Tile.Construction.Family.Select.oddData side).elbow.mem_stock t).mp ht with
      ⟨r, _hr, x, hx, rfl⟩ | he
  · have hk := odd_slot_of_align_spell side r x hx l hl v hv hspell
    have hl5 : l = (5, [r.s]) := by
      rw [hk] at hl
      exact Option.some.inj (hl.symm.trans (odd_lu_zm side r))
    have hl0 := odd_class5_align_inv side l v (congrArg Prod.fst hl5) hv hspell
    have hs : r.s = 0 := by
      have heq := congrArg (fun L : Label => L.2) (hl5.symm.trans hl0)
      simpa only [List.cons.injEq, and_true] using heq
    rw [hk]
    change (Tile.Construction.Family.Select.oddData side).tile
        (Tile.Construction.Family.Select.oddData side).luKind r = _
    rw [(odd_wf side).tile_lu r, hs]
  · have hm : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.extras.filter
        (fun u => (u zm).isSome) :=
      List.mem_filter.mpr ⟨he, by rw [hl]; rfl⟩
    rw [odd_extras_zm_filter] at hm
    exact False.elim (List.not_mem_nil hm)

/-! ## Fixed-frame whole-tile consequence -/

theorem odd_align_rendered_inv (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (hf : Tile.Construction.Native.SelectClassifier.renderSelect side true t zm =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)
        (Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .align))) :
    Tile.Construction.Native.SelectClassifier.renderSelect side true t =
      Tile.Construction.Select.SeamReification.cbpHeader side true 0 := by
  have hz : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      side).val)).symm zm = zm := by
    fin_cases side <;> rfl
  unfold Tile.Construction.Native.SelectClassifier.renderSelect at hf
  rw [Tile.Construction.Frames.Frozen.tile_apply, hz, GlueLift.liftTile_apply] at hf
  simp only [Option.map_map] at hf
  obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp hf
  have hs := Tile.Construction.Frames.Frozen.label_injective
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) he
  rw [odd_align_source_inv side t ht l hl hs] <;> rfl

end Tile.Construction.Odd.AlignSourceInverse

#check @Tile.Construction.Odd.AlignSourceInverse.odd_align_source_inv
#check @Tile.Construction.Odd.AlignSourceInverse.odd_align_rendered_inv
#print axioms Tile.Construction.Odd.AlignSourceInverse.odd_launch_source_filter
#print axioms Tile.Construction.Odd.AlignSourceInverse.odd_class5_align_inv
#print axioms Tile.Construction.Odd.AlignSourceInverse.odd_slot_of_align_spell
#print axioms Tile.Construction.Odd.AlignSourceInverse.odd_align_source_inv
#print axioms Tile.Construction.Odd.AlignSourceInverse.odd_align_rendered_inv


/- Consolidated source component: OddAlignInventory.lean -/
/-!
Source-only candidate, LEAN_UNCOMPILED.
Pin: fc9390b0be4f4fbbb41b9566916c7014f0fade19.
No Lean invocation or axiom-print request has been executed.
This file derives owning-family and keyed-source exclusions from existing
inventory transfer and the original source port/namespace grammar.
-/

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry
open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

def alignLabel (side : Fin 4) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (launchSpell side false .align)

/-- The query face is unchanged by the actual fixed CBP frame. -/
theorem frame_zm (side : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side).val)).symm zm = zm := by
  fin_cases side <;> rfl

private theorem char_append (s t : String) (i : Nat) (c : Char)
    (h : s.toList[i]? = some c) : (s ++ t).toList[i]? = some c := by
  have hi : i < s.toList.length := (List.getElem?_eq_some_iff.mp h).1
  rw [String.toList_append, List.getElem?_append_left hi]
  exact h

theorem align_digit (side : Fin 4) : Tile.Construction.Labels.SelExhaustion.DigitBF side
    (alignLabel side) := by
  refine ⟨":north[north17[base,lo[o,o:kH.al,3]]]" ++
    Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side),
        ?_⟩
  fin_cases side <;> rfl

theorem align_not_foreign (side : Fin 4) (e : Direction 3) :
    ¬ Tile.Construction.Labels.BFNamespaceCensus.ForeignBF e (alignLabel side) := by
  rintro ⟨d, frame, tail, htail, heq, -⟩
  have ha : (alignLabel side).toList[40]? = some 'a' := by
    fin_cases side <;> rfl
  have hother : (("c43-r1-BF" ++ toString d.val ++ tail) ++
      Tile.Construction.Frames.Frozen.suffix frame).toList[40]? = some 's' ∨
      (("c43-r1-BF" ++ toString d.val ++ tail) ++
      Tile.Construction.Frames.Frozen.suffix frame).toList[40]? = some 'o' := by
    simp only [Tile.Construction.Labels.BFNamespaceCensus.bfTails, List.mem_cons,
      List.not_mem_nil, or_false] at htail
    rcases htail with rfl | rfl | rfl | rfl | rfl | rfl
    · left; apply char_append; fin_cases d <;> rfl
    · left; apply char_append; fin_cases d <;> rfl
    · right; apply char_append; fin_cases d <;> rfl
    · right; apply char_append; fin_cases d <;> rfl
    · right; apply char_append; fin_cases d <;> rfl
    · right; apply char_append; fin_cases d <;> rfl
  simp only [String.append_assoc] at heq hother
  rw [← heq] at hother
  rcases hother with h | h <;> rw [ha] at h <;> cases h

/-- Any U* tile carrying the original odd ALIGN label belongs to its owning
CBP family. Existing structural namespace theorems are consumed unchanged. -/
theorem star_align_owning (side : Fin 4) (t : TileType 3 (GluePort String))
    (stock : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : t zm = some (alignLabel side)) :
    t ∈ (Tile.Construction.Family.Select.physicalFamily side).stock := by
  have hbf : Tile.Construction.Labels.BFNamespaceCensus.BFNs (alignLabel side) :=
      (align_digit side).BFNs
  have member := Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock, face⟩
  have old := Tile.Construction.Tower.StarTransfer.bfns_star_fibre_subset_seam zm (alignLabel side)
      hbf member
  have fibre := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq zm
      (some (alignLabel side))
    (fun j p _ h => Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF j p zm
        (alignLabel side) h hbf)
    (fun j p _ h => Tile.Construction.FrameZero.ApexSeamRepair.seamFork_face_not_BF j p zm
        (alignLabel side) h hbf)
  rw [fibre] at old
  obtain ⟨hstock, hface⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp old
  obtain ⟨f, hf⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hstock
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hf
  by_cases hcbp : ∃ k : Fin 4, f = .cbp k
  · obtain ⟨k, rfl⟩ := hcbp
    have hclass := Tile.Construction.Labels.SelExhaustion.cbp_face_class
      Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced k i zm (alignLabel side)
      (by simpa only [hi] using hface)
    rcases hclass with hd | hs
    · have hk : k = side := Tile.Construction.Labels.SelExhaustion.DigitBF.inj hd (align_digit side)
      subst k
      simpa only [Tile.Construction.Labels.Inventory.r5Inventory,
          Tile.Construction.Labels.Inventory.PartialCatalog.finalInventory,
        Tile.Construction.Labels.Inventory.PartialCatalog.family,
            Tile.Construction.Labels.Inventory.partialCatalog, Option.get] using hf
    · exact (hs.not_BFNs (align_digit side).BFNs).elim
  · have hn : ∀ k : Fin 4, f ≠ .cbp k := fun k hk => hcbp ⟨k, hk⟩
    have foreign := Tile.Construction.Labels.BFNamespaceCensus.bf_census
      Tile.Construction.Family.CodebookPremisesProved.q6eCodebookBF
          Tile.Construction.Family.CodebookPremisesProved.retCodebookBF
      f hn i zm (alignLabel side) (by simpa only [hi] using hface) hbf
    exact (align_not_foreign side zm foreign).elim

private theorem nonlaunch_prefix (side : Fin 4) (parity : Bool) (key : Key)
    (p : Port) (h : p ≠ .launch) :
    (∃ rest, spell side parity key p = ("c43-r1-BF" ++ toString side.val ++ ":e") ++ rest) ∨
    (∃ rest, spell side parity key p = ("c43-r1-BF" ++ toString side.val ++ ":r") ++ rest) := by
  cases p with
  | launch => exact (h rfl).elim
  | tailEdge i =>
    left
    refine ⟨s!"dge[tail,{parityName parity},{i.val}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[tail,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[tail,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[tail," = ":edge[tail," by decide,
      show (":e" : String) ++ "dge[tail," = ":edge[tail," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | lowerEdge phase i =>
    left
    refine ⟨s!"dge[lower,{parityName parity},{phaseName phase},{i.val}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[lower,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[lower,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[lower," = ":edge[lower," by decide,
      show (":e" : String) ++ "dge[lower," = ":edge[lower," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | westEdge i =>
    left
    refine ⟨s!"dge[west,{parityName parity},{i.val}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[west,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[west,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[west," = ":edge[west," by decide,
      show (":e" : String) ++ "dge[west," = ":edge[west," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | headEdge i =>
    left
    refine ⟨s!"dge[head,{parityName parity},{i.val}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "edge[head,"),
      ← String.append_assoc (s₁ := ":e") (s₂ := "dge[head,"),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "edge[head," = ":edge[head," by decide,
      show (":e" : String) ++ "dge[head," = ":edge[head," by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | tailFork =>
    right
    refine ⟨s!"eset-tail-fork[{parityName parity}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-tail-fork["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-tail-fork["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-tail-fork[" = ":reset-tail-fork[" by decide,
      show (":r" : String) ++ "eset-tail-fork[" = ":reset-tail-fork[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetLower phase =>
    right
    refine ⟨s!"eset-lower[{parityName parity},{phaseName phase}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-lower["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-lower["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-lower[" = ":reset-lower[" by decide,
      show (":r" : String) ++ "eset-lower[" = ":reset-lower[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetWestIn =>
    right
    refine ⟨s!"eset-west-in[{parityName parity}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-west-in["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-west-in["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-west-in[" = ":reset-west-in[" by decide,
      show (":r" : String) ++ "eset-west-in[" = ":reset-west-in[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetArrive =>
    right
    refine ⟨s!"eset-arrive[{parityName parity}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-arrive["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-arrive["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-arrive[" = ":reset-arrive[" by decide,
      show (":r" : String) ++ "eset-arrive[" = ":reset-arrive[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl
  | resetUpper =>
    right
    refine ⟨s!"eset-upper[{parityName parity}]#{keyName key}", ?_⟩
    simp only [spell, stem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc] <;>
    simp only [← String.append_assoc (s₁ := ":") (s₂ := "reset-upper["),
      ← String.append_assoc (s₁ := ":r") (s₂ := "eset-upper["),
      ← String.append_assoc (s₁ := "]") (s₂ := "#"),
      show (":" : String) ++ "reset-upper[" = ":reset-upper[" by decide,
      show (":r" : String) ++ "eset-upper[" = ":reset-upper[" by decide,
      show ("]" : String) ++ "#" = "]#" by decide] <;> rfl

/-- A nonlaunch source port has an edge/reset stem, not the launch stem. -/
theorem spell_eq_align_port (side : Fin 4) (parity : Bool) (key : Key) (p : Port)
    (h : spell side parity key p = launchSpell side false .align) : p = .launch := by
  by_contra hn
  have ha : (launchSpell side false .align).toList[11]? = some 'n' := by
    fin_cases side <;> rfl
  rcases nonlaunch_prefix side parity key p hn with ⟨rest, hp⟩ | ⟨rest, hp⟩
  · have he : (spell side parity key p).toList[11]? = some 'e' := by
      rw [hp]
      apply char_append
      fin_cases side <;> rfl
    rw [h, ha] at he
    cases he
  · have hr : (spell side parity key p).toList[11]? = some 'r' := by
      rw [hp]
      apply char_append
      fin_cases side <;> rfl
    rw [h, ha] at hr
    cases hr

/-- The original keyed source's launch occurs only on +z, so no keyed tile
can receive this launch on -z. This uses PortFace, not a path or stock scan. -/
theorem keyed_align_impossible (side : Fin 4) (i : Index) :
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (sourceTile side i) zm ≠
      some (alignLabel side) := by
  intro h
  rw [Tile.Construction.Frames.Frozen.tile_apply, frame_zm] at h
  change ((sourceTile side i) zm).map (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) =
    (some (launchSpell side false .align)).map
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)) at h
  have hsource := Option.map_injective
    (Tile.Construction.Frames.Frozen.label_injective
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) h
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hsource
  have hport := spell_eq_align_port side i.parity i.key p he
  subst p
  have hdir := sourceFaces_portFace i.role zm .launch hp
  exact (show zm ≠ zp from by decide) hdir

end Tile.Construction.Odd.AlignInventory

#check @Tile.Construction.Odd.AlignInventory.star_align_owning
#print axioms Tile.Construction.Odd.AlignInventory.star_align_owning
#check @Tile.Construction.Odd.AlignInventory.keyed_align_impossible
#print axioms Tile.Construction.Odd.AlignInventory.keyed_align_impossible


/- Consolidated source component: OddAlignHeader.lean -/
/- Source-only assembly fragment. Consolidate after the three source producers.
LEAN_UNCOMPILED; no new caller premise. -/

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry
open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The original arbitrary U* receiver is exactly the complete odd ALIGN
LU. Source family, parity, whole kind and state are all derived internally. -/
theorem star_odd_align_header (side : Fin 4) (t : TileType 3 (GluePort String))
    (stock : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : t zm = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (launchSpell side false .align))) :
    t = Tile.Construction.Select.SeamReification.cbpHeader side true 0 := by
  have own := star_align_owning side t stock face
  rcases Tile.Construction.Native.SelectClassifier.physical_source_inv side t own with
    ⟨odd, source, hsource, rfl⟩ | ⟨i, rfl⟩
  · cases odd with
    | false =>
      exfalso
      change source ∈ (Tile.Construction.Family.Select.evenData side).stock at hsource
      unfold Tile.Construction.Native.SelectClassifier.renderSelect at face
      rw [Tile.Construction.Frames.Frozen.tile_apply, frame_zm, GlueLift.liftTile_apply] at face
      change ((source zm).map (fun l => Tile.Construction.Family.SelectSpelling.spell side
          (false, l))).map
          (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)) =
        (some (launchSpell side false .align)).map
          (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)) at face
      have h := Option.map_injective
        (Tile.Construction.Frames.Frozen.label_injective
            (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) face
      exact Tile.Construction.Passes.Out.EvenAlignExclusion.even_stock_zm_ne_odd_align side source
          hsource h
    | true =>
      exact Tile.Construction.Odd.AlignSourceInverse.odd_align_rendered_inv side source hsource face
  · exact (keyed_align_impossible side i face).elim

end Tile.Construction.Odd.AlignInventory

#check @Tile.Construction.Odd.AlignInventory.star_odd_align_header
#print axioms Tile.Construction.Odd.AlignInventory.star_odd_align_header


/- Consolidated source component: InitialDispatchReification.lean -/
/-!
# Initial dispatch occurrence from the retained root

STATUS: LEAN_UNCOMPILED.
Source pin: fc9390b0be4f4fbbb41b9566916c7014f0fade19.
This is a source-only draft. It has not been parsed, elaborated, built,
or kernel-checked.

The witness is an actual Dispatch.Occurrence, with the supplied references,
on the original root's phase zero and original phaseTrace at column zero.
The first slot is the existing source LU, and the existing WF tile_lu
equation identifies its whole tile with cbpHeader.

No physical child, history binding, registration, Born, or current-node
equality is assumed or concluded. In particular the arbitrary ref and
parent arguments acquire no history interpretation from this construction.
-/

set_option autoImplicit false

namespace Tile.Construction.Odd.InitialDispatchReification

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.OutgoingSource
  (EntryRef cbpData cbpStationOrigin CbpColumn)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch
  (Root SourcePiece Occurrence)
open Tile.Construction.Transport.TrunkTraces
  (phaseWord_pos phaseTrace scanColumn)
open Tile.Construction.Select.SeamReification (cbpHeader)

/-- Consume the original table WF certificate. The elbow changes only
slots and sites, so its LU kind, tile evaluator, and luTile are unchanged.
The finite split only exposes the side/parity selectors; it does not
traverse states, rows, stock, or station shapes. -/
theorem cbp_tile_lu (side : Fin 4) (odd : Bool) (row : Row) :
    (cbpData side odd).tile (cbpData side odd).luKind row =
      (cbpData side odd).luTile row.s := by
  have h := (Tile.Construction.Align.Chain.sideTable side odd).wf.tile_lu row
  fin_cases side <;> cases odd <;> exact h

/-- The retained root itself supplies a source occurrence at the first
post-SELECT station. The phaseTrace remains the original installed scan
trace, with no new path or source-word assumption.

This is the dispatch analogue of SeamReification.s1EntryReification.
The ref/parent arguments can later be the actual child/parent birth
references, but this theorem does not establish those bindings. -/
theorem initialDispatchReification (root : Root) (ref parent : EntryRef) :
    ∃ (phase : Fin (root.content.n + 1))
      (column : Fin (root.phaseWord phase.val).bits.length)
      (a : Occurrence),
      phase.val = 0 ∧ column.val = 0 ∧
      a.ref = ref ∧ a.parent = parent ∧
      a.source = SourcePiece.cbpStation root phase column (phaseTrace root phase column) ∧
      a.index.val = 0 ∧ a.choice = none ∧
      (a.position, a.tile) =
        ((root.phaseFrame 0).place (Tile.Checker.TreeStock.pos (-1) 1 1),
          cbpHeader root.side (root.phaseParity 0) (root.phaseStart 0)) := by
  let phase : Fin (root.content.n + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let column : Fin (root.phaseWord phase.val).bits.length :=
    ⟨0, phaseWord_pos root 0⟩
  let trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column := phaseTrace root phase column
  obtain ⟨rest, hslots⟩ := List.head?_eq_some_iff.mp
    (Tile.Construction.Return.KeyedReturnLinks.slots_head root.side (root.phaseParity phase.val)
      trace.row.b trace.row.bp)
  have hlen : 0 < (SourcePiece.cbpStation root phase column trace).moves.length := by
    simp only [SourcePiece.moves, List.length_map]
    rw [hslots]
    exact Nat.zero_lt_succ _
  let a : Occurrence :=
    { ref := ref
      parent := parent
      source := SourcePiece.cbpStation root phase column trace
      index := ⟨0, hlen⟩
      choice := none
      choice_eq := by
        show false = (((cbpData root.side (root.phaseParity phase.val)).slots
          trace.row.b trace.row.bp).take (0 + 1)).any
            (fun slot => decide (slot.2.2 = Tile.Construction.Select.Select.Mode.choice))
        rw [hslots]
        rfl }
  have hs : trace.row.s = root.phaseStart 0 := by
    rw [trace.source_eq]
    simp only [trace, phaseTrace, scanColumn, column, List.take_zero] <;> rfl
  have hmove : a.localMove =
      (Position.translate
        (cbpStationOrigin root.side (root.phaseParity phase.val)
          (root.phaseWord phase.val).bits.length column.val) (Tile.Checker.TreeStock.pos (-1) 1 1),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            root.side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell root.side
            (root.phaseParity phase.val, l))
            ((cbpData root.side (root.phaseParity phase.val)).tile
              (cbpData root.side (root.phaseParity phase.val)).luKind trace.row))) := by
    show (SourcePiece.cbpStation root phase column trace).moves[0]'hlen = _
    rw [List.getElem_eq_iff]
    simp only [SourcePiece.moves]
    rw [hslots]
    rfl
  refine ⟨phase, column, a, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change ((root.phaseFrame 0).place a.localMove.1, a.localMove.2) = _
  rw [hmove, Tile.Construction.Tower.PredCell.cbpStationOrigin_zero, cbp_tile_lu, hs]
  show ((root.phaseFrame 0).place (0 + Tile.Checker.TreeStock.pos (-1) 1 1), _) = _
  rw [zero_add]
  rfl

end Tile.Construction.Odd.InitialDispatchReification

#check @Tile.Construction.Odd.InitialDispatchReification.cbp_tile_lu
#print axioms Tile.Construction.Odd.InitialDispatchReification.cbp_tile_lu
#check @Tile.Construction.Odd.InitialDispatchReification.initialDispatchReification
#print axioms Tile.Construction.Odd.InitialDispatchReification.initialDispatchReification


/-!
# Bounded PACE extension of accepted OddAlignHeaderAndEntry

STATUS OF THIS APPEND: native CHECK58865 verified; root accepted all32 standard-axiom lists.
Source pin: b96a434bd41b9be016ccd5c869687cefb4d48431.
Dispatch: 57c4f4f3fa63dfba8b16c94846cda4a31813edef.
The preceding 49,865 bytes are the exact accepted canonical module at this
pin (SHA-256 2bca66f8e168dcdd7215d83b9047e21c0e1cc8b381cdcc4520ee90f4be485cb2).
Its earlier uncompiled-status comments are preserved historical text; native
acceptance of that prefix was reported at 1c9531e26a5395d53802fa6328fd566e28de88ba.
This append adds the requested arbitrary-U* odd PACE/header-two inverse.
All preceding ALIGN/header-zero/initial-entry statements and proofs remain
byte-for-byte unchanged. There is no new dispatch consumer.
-/

/-!
# Even original SELECT stock excludes the odd PACE launch

an earlier draft: delivered this source-only append; native CHECK58865 subsequently verified it
against the accepted `Tile.Construction.Odd.AlignHeaderAndEntry.lean` at source pin
`b96a434bd41b9be016ccd5c869687cefb4d48431`.

Reuse the accepted descriptor separating head and stock-validity theorem.
PACE has the same literal odd prefix as ALIGN; only its fixed suffix is
different. No descriptor tree, stock, state, row, or spelling table is
reconstructed or checked here. The accepted ALIGN proofs are unchanged.
-/

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker
open Tile.Construction.Select.Select
open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

/-- The original PACE launch retains the same odd separating head. The four
side cases unfold only its literal namespace, with the actual `H.pa` state. -/
theorem odd_pace_launch_exact (side : Fin 4) :
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace =
      "c43-r1-" ++ ("BF" ++ toString side.val) ++ oddLaunchHead ++
        ",o:kH.pa,3]]]" := by
  fin_cases side <;> rfl

/-- The accepted even descriptor separation applies before the PACE suffix.
Successful native spelling preserves the descriptor's separating head. -/
theorem valid_even_spell_ne_odd_pace (side : Fin 4) (l : Label)
    (ht : ∃ value, evenTemplates[l.1]? = some value)
    (hv : ∃ value, nativeSpell? false l = some value) :
    spell side (false, l) ≠
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace := by
  intro heq
  obtain ⟨⟨ar, km, template⟩, htemplate⟩ := ht
  obtain ⟨value, hvalue⟩ := hv
  obtain ⟨Q, R, hQ, hsep, htext⟩ :=
    even_template_separating_head l.1 ar km template htemplate
  subst template
  obtain ⟨R', hspell⟩ := spell_head_some false side l Q R ar km
    (by simpa only [Bool.false_eq_true, if_false] using htemplate) hQ value hvalue
  have hchars := congrArg String.toList
    (hspell.symm.trans (heq.trans (odd_pace_launch_exact side)))
  simp only [String.toList_append, List.append_assoc] at hchars
  have htail : Q.toList ++ R'.toList =
      oddLaunchHead.toList ++ (",o:kH.pa,3]]]" : String).toList :=
    List.append_cancel_left
      (List.append_cancel_left (List.append_cancel_left hchars))
  exact prefix_contra htail hsep.1 hsep.2

/-- Every original even station/extras face is excluded by the already
accepted stock-validity theorem, without another stock check. -/
theorem even_stock_face_ne_odd_pace (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.evenData side).stock)
    (e : Direction 3) (l : Label) (hface : t e = some l) :
    spell side (false, l) ≠
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace := by
  obtain ⟨htemplate, hspell⟩ := stock_valid (Tile.Construction.Family.Select.evenData side)
    (even_stock_valid side) l ⟨t, ht, e, hface⟩
  exact valid_even_spell_ne_odd_pace side l htemplate hspell

/-- The requested native `-z` exclusion on its original spelled face. -/
theorem even_stock_zm_ne_odd_pace (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.evenData side).stock) :
    (t Tile.Construction.Family.SelectKeyedRoute.zm).map (fun l => spell side (false, l)) ≠
      some (Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace) := by
  intro h
  obtain ⟨l, hface, hspell⟩ := Option.map_eq_some_iff.mp h
  exact even_stock_face_ne_odd_pace side t ht _ l hface hspell

end Tile.Construction.Passes.Out.EvenAlignExclusion

/- These native inspection requests passed CHECK58865 with complete standard axiom inventories. -/
#check @Tile.Construction.Passes.Out.EvenAlignExclusion.odd_pace_launch_exact
#check @Tile.Construction.Passes.Out.EvenAlignExclusion.valid_even_spell_ne_odd_pace
#check @Tile.Construction.Passes.Out.EvenAlignExclusion.even_stock_face_ne_odd_pace
#check @Tile.Construction.Passes.Out.EvenAlignExclusion.even_stock_zm_ne_odd_pace
#print axioms Tile.Construction.Passes.Out.EvenAlignExclusion.odd_pace_launch_exact
#print axioms Tile.Construction.Passes.Out.EvenAlignExclusion.valid_even_spell_ne_odd_pace
#print axioms Tile.Construction.Passes.Out.EvenAlignExclusion.even_stock_face_ne_odd_pace
#print axioms Tile.Construction.Passes.Out.EvenAlignExclusion.even_stock_zm_ne_odd_pace


/-!
# Odd PACE receiver: original source/state-two inverse

STATUS: native CHECK58865 verified. Append-only source section for
Tile.Construction.Odd.AlignHeaderAndEntry at source pin
b96a434bd41b9be016ccd5c869687cefb4d48431.

This section follows the unchanged accepted module (SHA-256
2bca66f8e168dcdd7215d83b9047e21c0e1cc8b381cdcc4520ee90f4be485cb2).
It reopens the original inverse namespace and consumes its accepted class-5
spelling, symbolic source filter, stock validity, extras exclusion, and LU
well-formedness APIs. The only station-name change is the already proved
H.pa/index-two inverse. No source object, caller premise, lookup table,
state/row/stock census, resource setting, or consumer is added.

Source evidence: the GitHub compare from fc9390b0be4f4fbbb41b9566916c7014f0fade19
to the pin above reports no modification to Tile.Construction.Select.LaunchHeadSep,
Tile.Construction.Family.SelectSpelling, Tile.Construction.Return.KeyedReturnLinks, or the original
source data. an earlier draft: delivered these statements and audit commands without native
compilation. Native CHECK58865 later elaborated them successfully under the designated toolchain.
-/

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignSourceInverse

open Tile.ATAM Tile.Geometry
open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Select.StoreSpelling
open Tile.Construction.Select.Select

theorem odd_pace_exact (side : Fin 4) :
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++
        (oddLaunchHead ++ ("H.pa" ++ ",3]]]"))) := by
  have hs : 2 < stationNames.size := by rw [stationNames_size]; omega
  have hn : stationNames[2]'hs = "H.pa" := by
    have h := Tile.Construction.Return.KeyedReturnLinks.stationNames_pa
    rw [Array.getElem?_eq_getElem hs] at h
    exact Option.some.inj h
  have hlaunch : spell side (true, (5, [2])) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace :=
    (Tile.Construction.Return.KeyedReturnLinks.spell_launch side true).2
  rw [← hlaunch, odd_launch_exact side 2 hs, hn]

/-- Inversion at the actual odd class-5 template uses station-name grammar,
not any enumeration of station indices. -/
theorem odd_class5_pace_inv (side : Fin 4) (l : Label) (v : String)
    (hc : l.1 = 5) (hv : nativeSpell? true l = some v)
    (h : spell side (true, l) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace) : l = (5, [2]) := by
  have ht : (if true then oddTemplates else evenTemplates)[l.1]? =
      some (1, false, ("c43-r1-BF0" ++ oddLaunchHead) ++ ("{0}" ++ ",3]]]")) := by
    change oddTemplates[l.1]? = _
    simpa only [hc] using odd_template_five
  obtain ⟨a, ha, hl, rfl⟩ := nativeSpell_one_inv_station true l _ v ht hv
  have hs : spell side (true, l) =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++
        (oddLaunchHead ++ (stationNames[a] ++ ",3]]]"))) := by
    unfold spell
    rw [hv, Option.getD_some]
    exact spell_one_exact side oddLaunchHead ",3]]]" _ (by decide) (by decide)
      (stationName_noB a ha) (by decide) (by decide)
  rw [hs, odd_pace_exact] at h
  simp only [String.append_right_inj, String.append_left_inj] at h
  have ha2 : a = 2 := Tile.Construction.Select.StoreSpelling.stationNames_pa a (by
    rw [Array.getElem?_eq_getElem ha, h])
  exact Prod.ext hc (by simpa only [ha2] using hl)

/-! ## Source membership supplies its own classifier -/

/-- A separated original source head cannot become a PACE launch under
placeholder substitution or side substitution. -/
theorem head_ne_odd_pace (side : Fin 4) (Q : List Char) (hQ : Q ∈ oddZmHeads)
    (R : String) :
    "c43-r1-" ++ ("BF" ++ toString side.val) ++ String.ofList Q ++ R ≠
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace := by
  intro h
  rw [odd_pace_exact] at h
  have hl := congrArg String.toList h
  simp only [String.toList_append, String.toList_ofList, List.append_assoc] at hl
  obtain ⟨h1, h2⟩ := oddZmHeads_sep Q hQ
  exact prefix_contra (List.append_cancel_left (List.append_cancel_left
    (List.append_cancel_left hl))) h1 h2

/-- The source constructor is recovered from its -z face and spelling.
The caller supplies no class equality or whole-tile classifier. -/
theorem odd_slot_of_pace_spell (side : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)
    (l : Label) (hl : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r zm = some l)
    (v : String) (hv : nativeSpell? true l = some v)
    (hspell : spell side (true, l) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace) :
    x.2.1 = (Tile.Construction.Family.Select.oddData side).luKind := by
  cases hs : separatedZmB x.2.1 with
  | false =>
      have hm : x ∈ ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp).filter
          (fun y => !separatedZmB y.2.1) :=
        List.mem_filter.mpr ⟨hx, by rw [hs]; rfl⟩
      rw [odd_launch_source_filter] at hm
      exact congrArg (fun y : Slot => y.2.1) (List.mem_singleton.mp hm)
  | true =>
      exfalso
      change (x.2.1.face zm).map
        (fun f => (f.1, f.2.map (evalSel (Tile.Construction.Family.Select.oddData side).elbow.keyOf
            r))) =
          some l at hl
      obtain ⟨⟨c, A⟩, hf, he⟩ := Option.map_eq_some_iff.mp hl
      have hc : c = l.1 := congrArg Prod.fst he
      unfold separatedZmB at hs
      rw [hf] at hs
      change (match oddTemplates[c]? with
        | none => false
        | some (_, _, T) => headListOK oddZmHeads T.toList) = true at hs
      cases ht : oddTemplates[c]? with
      | none => rw [ht] at hs; cases hs
      | some entry =>
          obtain ⟨ar, km, T⟩ := entry
          rw [ht] at hs
          obtain ⟨Q, hQ, R, hR⟩ := headListOK_spec (s := T) rfl hs
          have hlookup : (if true then oddTemplates else evenTemplates)[l.1]? =
              some (ar, km, "c43-r1-BF0" ++ String.ofList Q ++ R) := by
            change oddTemplates[l.1]? = _
            rw [← hc]
            rw [hR] at ht
            exact ht
          obtain ⟨R', hR'⟩ := spell_head_some true side l (String.ofList Q) R ar km
            hlookup (oddZmHeads_noB Q hQ) v hv
          exact head_ne_odd_pace side Q hQ R' (hR'.symm.trans hspell)

/-- The actual odd station stock and matching PACE face determine the
entire original LU at source state two. No row/state census is used. -/
theorem odd_pace_source_inv (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock) (l : Label)
    (hl : t zm = some l)
    (hspell : spell side (true, l) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace) :
    t = (Tile.Construction.Family.Select.oddData side).luTile 2 := by
  obtain ⟨v, hv⟩ := odd_stock_spell_valid side t ht l hl
  rcases ((Tile.Construction.Family.Select.oddData side).elbow.mem_stock t).mp ht with
      ⟨r, _hr, x, hx, rfl⟩ | he
  · have hk := odd_slot_of_pace_spell side r x hx l hl v hv hspell
    have hl5 : l = (5, [r.s]) := by
      rw [hk] at hl
      exact Option.some.inj (hl.symm.trans (odd_lu_zm side r))
    have hl2 := odd_class5_pace_inv side l v (congrArg Prod.fst hl5) hv hspell
    have hs : r.s = 2 := by
      have heq := congrArg (fun L : Label => L.2) (hl5.symm.trans hl2)
      simpa only [List.cons.injEq, and_true] using heq
    rw [hk]
    change (Tile.Construction.Family.Select.oddData side).tile
        (Tile.Construction.Family.Select.oddData side).luKind r = _
    rw [(odd_wf side).tile_lu r, hs]
  · have hm : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.extras.filter
        (fun u => (u zm).isSome) :=
      List.mem_filter.mpr ⟨he, by rw [hl]; rfl⟩
    rw [odd_extras_zm_filter] at hm
    exact False.elim (List.not_mem_nil hm)

/-! ## Fixed-frame whole-tile consequence -/

theorem odd_pace_rendered_inv (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (hf : Tile.Construction.Native.SelectClassifier.renderSelect side true t zm =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)
        (Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace))) :
    Tile.Construction.Native.SelectClassifier.renderSelect side true t =
      Tile.Construction.Select.SeamReification.cbpHeader side true 2 := by
  have hz : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      side).val)).symm zm = zm := by
    fin_cases side <;> rfl
  unfold Tile.Construction.Native.SelectClassifier.renderSelect at hf
  rw [Tile.Construction.Frames.Frozen.tile_apply, hz, GlueLift.liftTile_apply] at hf
  simp only [Option.map_map] at hf
  obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp hf
  have hs := Tile.Construction.Frames.Frozen.label_injective
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) he
  rw [odd_pace_source_inv side t ht l hl hs] <;> rfl

end Tile.Construction.Odd.AlignSourceInverse

#check @Tile.Construction.Odd.AlignSourceInverse.odd_pace_exact
#print axioms Tile.Construction.Odd.AlignSourceInverse.odd_pace_exact
#check @Tile.Construction.Odd.AlignSourceInverse.odd_class5_pace_inv
#print axioms Tile.Construction.Odd.AlignSourceInverse.odd_class5_pace_inv
#check @Tile.Construction.Odd.AlignSourceInverse.head_ne_odd_pace
#print axioms Tile.Construction.Odd.AlignSourceInverse.head_ne_odd_pace
#check @Tile.Construction.Odd.AlignSourceInverse.odd_slot_of_pace_spell
#print axioms Tile.Construction.Odd.AlignSourceInverse.odd_slot_of_pace_spell
#check @Tile.Construction.Odd.AlignSourceInverse.odd_pace_source_inv
#print axioms Tile.Construction.Odd.AlignSourceInverse.odd_pace_source_inv
#check @Tile.Construction.Odd.AlignSourceInverse.odd_pace_rendered_inv
#print axioms Tile.Construction.Odd.AlignSourceInverse.odd_pace_rendered_inv


/-!
# Odd PACE owning inventory and original full-header inverse

Native CHECK58865 verified this append after the accepted module and the two PACE source
components. Source pin b96a434bd41b9be016ccd5c869687cefb4d48431.
The existing U*-fibre/namespace contracts and original PortFace are reused.
The original six foreign BF tails are consumed unchanged as semantic label
alternatives; no new stock/state/row census, table or certificate is built.
The accepted ALIGN/header0/entry declarations above are unchanged.
-/

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry
open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

def paceLabel (side : Fin 4) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (launchSpell side false .pace)

theorem pace_digit (side : Fin 4) : Tile.Construction.Labels.SelExhaustion.DigitBF side
    (paceLabel side) := by
  refine ⟨":north[north17[base,lo[o,o:kH.pa,3]]]" ++
    Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side),
        ?_⟩
  fin_cases side <;> rfl

theorem pace_not_foreign (side : Fin 4) (e : Direction 3) :
    ¬ Tile.Construction.Labels.BFNamespaceCensus.ForeignBF e (paceLabel side) := by
  rintro ⟨d, frame, tail, htail, heq, -⟩
  have ha : (paceLabel side).toList[40]? = some 'p' := by
    fin_cases side <;> rfl
  have hother : (("c43-r1-BF" ++ toString d.val ++ tail) ++
      Tile.Construction.Frames.Frozen.suffix frame).toList[40]? = some 's' ∨
      (("c43-r1-BF" ++ toString d.val ++ tail) ++
      Tile.Construction.Frames.Frozen.suffix frame).toList[40]? = some 'o' := by
    simp only [Tile.Construction.Labels.BFNamespaceCensus.bfTails, List.mem_cons,
      List.not_mem_nil, or_false] at htail
    rcases htail with rfl | rfl | rfl | rfl | rfl | rfl
    · left; apply char_append; fin_cases d <;> rfl
    · left; apply char_append; fin_cases d <;> rfl
    · right; apply char_append; fin_cases d <;> rfl
    · right; apply char_append; fin_cases d <;> rfl
    · right; apply char_append; fin_cases d <;> rfl
    · right; apply char_append; fin_cases d <;> rfl
  simp only [String.append_assoc] at heq hother
  rw [← heq] at hother
  rcases hother with h | h <;> rw [ha] at h <;> cases h

/-- Any U* tile carrying the original odd PACE label belongs to its owning
CBP family. Existing structural namespace theorems are consumed unchanged. -/
theorem star_pace_owning (side : Fin 4) (t : TileType 3 (GluePort String))
    (stock : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : t zm = some (paceLabel side)) :
    t ∈ (Tile.Construction.Family.Select.physicalFamily side).stock := by
  have hbf : Tile.Construction.Labels.BFNamespaceCensus.BFNs (paceLabel side) :=
      (pace_digit side).BFNs
  have member := Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock, face⟩
  have old := Tile.Construction.Tower.StarTransfer.bfns_star_fibre_subset_seam zm (paceLabel side)
      hbf member
  have fibre := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq zm
      (some (paceLabel side))
    (fun j p _ h => Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF j p zm
        (paceLabel side) h hbf)
    (fun j p _ h => Tile.Construction.FrameZero.ApexSeamRepair.seamFork_face_not_BF j p zm
        (paceLabel side) h hbf)
  rw [fibre] at old
  obtain ⟨hstock, hface⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp old
  obtain ⟨f, hf⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hstock
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hf
  by_cases hcbp : ∃ k : Fin 4, f = .cbp k
  · obtain ⟨k, rfl⟩ := hcbp
    have hclass := Tile.Construction.Labels.SelExhaustion.cbp_face_class
      Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced k i zm (paceLabel side)
      (by simpa only [hi] using hface)
    rcases hclass with hd | hs
    · have hk : k = side := Tile.Construction.Labels.SelExhaustion.DigitBF.inj hd (pace_digit side)
      subst k
      simpa only [Tile.Construction.Labels.Inventory.r5Inventory,
          Tile.Construction.Labels.Inventory.PartialCatalog.finalInventory,
        Tile.Construction.Labels.Inventory.PartialCatalog.family,
            Tile.Construction.Labels.Inventory.partialCatalog, Option.get] using hf
    · exact (hs.not_BFNs (pace_digit side).BFNs).elim
  · have hn : ∀ k : Fin 4, f ≠ .cbp k := fun k hk => hcbp ⟨k, hk⟩
    have foreign := Tile.Construction.Labels.BFNamespaceCensus.bf_census
      Tile.Construction.Family.CodebookPremisesProved.q6eCodebookBF
          Tile.Construction.Family.CodebookPremisesProved.retCodebookBF
      f hn i zm (paceLabel side) (by simpa only [hi] using hface) hbf
    exact (pace_not_foreign side zm foreign).elim

/-- A nonlaunch source port has an edge/reset stem, not the launch stem. -/
theorem spell_eq_pace_port (side : Fin 4) (parity : Bool) (key : Key) (p : Port)
    (h : spell side parity key p = launchSpell side false .pace) : p = .launch := by
  by_contra hn
  have ha : (launchSpell side false .pace).toList[11]? = some 'n' := by
    fin_cases side <;> rfl
  rcases nonlaunch_prefix side parity key p hn with ⟨rest, hp⟩ | ⟨rest, hp⟩
  · have he : (spell side parity key p).toList[11]? = some 'e' := by
      rw [hp]
      apply char_append
      fin_cases side <;> rfl
    rw [h, ha] at he
    cases he
  · have hr : (spell side parity key p).toList[11]? = some 'r' := by
      rw [hp]
      apply char_append
      fin_cases side <;> rfl
    rw [h, ha] at hr
    cases hr

/-- The original keyed source's launch occurs only on +z, so no keyed tile
can receive this launch on -z. This uses PortFace, not a path or stock scan. -/
theorem keyed_pace_impossible (side : Fin 4) (i : Index) :
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (sourceTile side i) zm ≠
      some (paceLabel side) := by
  intro h
  rw [Tile.Construction.Frames.Frozen.tile_apply, frame_zm] at h
  change ((sourceTile side i) zm).map (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) =
    (some (launchSpell side false .pace)).map
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)) at h
  have hsource := Option.map_injective
    (Tile.Construction.Frames.Frozen.label_injective
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) h
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hsource
  have hport := spell_eq_pace_port side i.parity i.key p he
  subst p
  have hdir := sourceFaces_portFace i.role zm .launch hp
  exact (show zm ≠ zp from by decide) hdir

/-- The original arbitrary U* receiver is exactly the complete odd PACE
LU. Source family, parity, whole kind and state are all derived internally. -/
theorem star_odd_pace_header (side : Fin 4) (t : TileType 3 (GluePort String))
    (stock : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : t zm = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (launchSpell side false .pace))) :
    t = Tile.Construction.Select.SeamReification.cbpHeader side true 2 := by
  have own := star_pace_owning side t stock face
  rcases Tile.Construction.Native.SelectClassifier.physical_source_inv side t own with
    ⟨odd, source, hsource, rfl⟩ | ⟨i, rfl⟩
  · cases odd with
    | false =>
      exfalso
      change source ∈ (Tile.Construction.Family.Select.evenData side).stock at hsource
      unfold Tile.Construction.Native.SelectClassifier.renderSelect at face
      rw [Tile.Construction.Frames.Frozen.tile_apply, frame_zm, GlueLift.liftTile_apply] at face
      change ((source zm).map (fun l => Tile.Construction.Family.SelectSpelling.spell side
          (false, l))).map
          (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)) =
        (some (launchSpell side false .pace)).map
          (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)) at face
      have h := Option.map_injective
        (Tile.Construction.Frames.Frozen.label_injective
            (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)) face
      exact Tile.Construction.Passes.Out.EvenAlignExclusion.even_stock_zm_ne_odd_pace side source
          hsource h
    | true =>
      exact Tile.Construction.Odd.AlignSourceInverse.odd_pace_rendered_inv side source hsource face
  · exact (keyed_pace_impossible side i face).elim

end Tile.Construction.Odd.AlignInventory

-- Native CHECK58865 executed these actual-type and complete axiom requests.
#check @Tile.Construction.Odd.AlignInventory.pace_digit
#print axioms Tile.Construction.Odd.AlignInventory.pace_digit
#check @Tile.Construction.Odd.AlignInventory.pace_not_foreign
#print axioms Tile.Construction.Odd.AlignInventory.pace_not_foreign
#check @Tile.Construction.Odd.AlignInventory.star_pace_owning
#print axioms Tile.Construction.Odd.AlignInventory.star_pace_owning
#check @Tile.Construction.Odd.AlignInventory.spell_eq_pace_port
#print axioms Tile.Construction.Odd.AlignInventory.spell_eq_pace_port
#check @Tile.Construction.Odd.AlignInventory.keyed_pace_impossible
#print axioms Tile.Construction.Odd.AlignInventory.keyed_pace_impossible
#check @Tile.Construction.Odd.AlignInventory.star_odd_pace_header
#print axioms Tile.Construction.Odd.AlignInventory.star_odd_pace_header
