/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5SelectOddElbowSource
public import Tile.Section4.U4.FamilySelectKeyedRouteStructural
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Init.Prelude
import all Init.Core

@[expose] public section


/-!
# Same-direction provenance for every actual odd SELECT elbow face

The first rewritten triple has two moved store labels. Every other nonblank
face has an original same-direction witness evaluated at the same actual
row. This does not identify the original witness with the installed tile.

The generic proof inducts only on SkipsStore and checks the six direction
constructors of the three rewrite kinds. Source specialization projects
the actual first triple after drop 8; the remaining suffix is opaque.
Store spellings use descriptor_store_text and four direct tree lookups.
No build, evaluator, stock scan or path-index enumeration was run.
-/
set_option autoImplicit false

namespace Tile.Section4.U4.R5SelectOddElbowFaces

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriverSelect
open Tile.Checker.CBPDescriptor
open R5SelectStructuralDecoder R5SelectOddElbowSemantic

attribute [local irreducible] Data.stock Data.rows

/-- SA preserves its other directions and moves only its west label. -/
theorem sa_face_source (a : Kind) (e : Direction 3) (f : Nat × List Sel)
    (hf : (CBPElbow.saKind a).face e = some f) :
    a.face e = some f ∨ a.fxm = some f := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [CBPElbow.saKind, Kind.face, xm, xp, ym, yp, zm, zp]

/-- Every nonblank elbow face uses one of the two supplied store labels. -/
theorem elbow_face_source (a b : Kind) (e : Direction 3) (f : Nat × List Sel)
    (hf : (CBPElbow.elbowKind a b).face e = some f) :
    a.fxm = some f ∨ b.fzp = some f := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [CBPElbow.elbowKind, Kind.face, xm, xp, ym, yp, zm, zp]

/-- SB preserves its other directions and receives the second moved label. -/
theorem sb_face_source (b c : Kind) (e : Direction 3) (f : Nat × List Sel)
    (hf : (CBPElbow.sbKind b c).face e = some f) :
    c.face e = some f ∨ b.fzp = some f := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [CBPElbow.sbKind, Kind.face, xm, xp, ym, yp, zm, zp]

/-- An arbitrary direction of the first rewrite is old in that direction,
or is one of the two store labels of the actual matching triple. -/
theorem elbow_face_of_skips {n : Nat} {slots : List Slot}
    (hskip : SkipsStore n slots) (a b c : Slot) (rest : List Slot)
    (hmatch : CBPElbow.storeMatch a b c = true) :
    ∀ (_ : slots.drop n = a :: b :: c :: rest)
      (x : Slot) (_ : x ∈ CBPElbow.elbowSlots slots)
      (e : Direction 3) (f : Nat × List Sel), x.2.1.face e = some f →
        (∃ y ∈ slots, y.2.1.face e = some f) ∨
          a.2.1.fxm = some f ∨ b.2.1.fzp = some f := by
  induction hskip with
  | zero slots =>
      intro hdrop x hx e f hf
      change slots = a :: b :: c :: rest at hdrop
      subst slots
      rw [CBPElbow.elbowSlots, if_pos hmatch] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · rcases sa_face_source a.2.1 e f hf with hold | hnew
        · exact Or.inl ⟨a, List.mem_cons.mpr (Or.inl rfl), hold⟩
        · exact Or.inr (Or.inl hnew)
      · exact Or.inr (elbow_face_source a.2.1 b.2.1 e f hf)
      · rcases sb_face_source b.2.1 c.2.1 e f hf with hold | hnew
        · exact Or.inl ⟨c, List.mem_cons_of_mem a
            (List.mem_cons_of_mem b (List.mem_cons.mpr (Or.inl rfl))), hold⟩
        · exact Or.inr (Or.inr hnew)
      · exact Or.inl ⟨x, List.mem_cons_of_mem a
          (List.mem_cons_of_mem b (List.mem_cons_of_mem c hx)), hf⟩
  | step p q u tail n noMatch skips ih =>
      intro hdrop x hx e f hf
      rw [CBPElbow.elbowSlots, noMatch] at hx
      simp only [Bool.false_eq_true, if_false, List.mem_cons] at hx
      rcases hx with hhead | hx
      · exact Or.inl ⟨x, List.mem_cons.mpr (Or.inl hhead), hf⟩
      · have hdrop' : (q :: u :: tail).drop n = a :: b :: c :: rest := by
          simpa only [List.drop_succ_cons] using hdrop
        rcases ih hdrop' x hx e f hf with ⟨y, hy, hfy⟩ | hnew
        · exact Or.inl ⟨y, List.mem_cons_of_mem p hy, hfy⟩
        · exact Or.inr hnew

/-- The source names the second bond SA-to-SB, with both row bits retained. -/
def secondStoreRole : Bool → Bool → StoreRole true
  | false, false => .o_r0_w0_sa_sb
  | false, true => .o_r0_w1_sa_sb
  | true, false => .o_r1_w0_sa_sb
  | true, true => .o_r1_w1_sa_sb

/-- Both exceptional labels belong to the very same actual first triple.
This projects precisely the accepted first-store boundary, not its tail. -/
theorem odd_first_store_sources (k : Fin 4) (read write : Bool) :
    ∃ a b c : Slot, ∃ rest : List Slot,
      ((FamilySelect.oddData k).slots read write).drop 8 = a :: b :: c :: rest ∧
      CBPElbow.storeMatch a b c = true ∧
      a.2.1.fxm = some ((firstStoreRole read write).classIndex, [Sel.s, Sel.t]) ∧
      b.2.1.fzp = some ((secondStoreRole read write).classIndex, [Sel.s, Sel.t]) := by
  fin_cases k <;> cases read <;> cases write
  all_goals exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩

/-- Same-direction source provenance specialized to the actual odd slots. -/
theorem odd_elbow_face_source (k : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ CBPElbow.elbowSlots ((FamilySelect.oddData k).slots read write))
    (e : Direction 3) (f : Nat × List Sel) (hf : x.2.1.face e = some f) :
    (∃ y ∈ (FamilySelect.oddData k).slots read write, y.2.1.face e = some f) ∨
      f = ((firstStoreRole read write).classIndex, [Sel.s, Sel.t]) ∨
      f = ((secondStoreRole read write).classIndex, [Sel.s, Sel.t]) := by
  obtain ⟨a, b, c, rest, hdrop, hmatch, hfirst, hsecond⟩ :=
    odd_first_store_sources k read write
  rcases elbow_face_of_skips (odd_source_skips_first_store k read write)
      a b c rest hmatch hdrop x hx e f hf with hold | hnew | hnew
  · exact Or.inl hold
  · exact Or.inr (Or.inl (Option.some.inj (hnew.symm.trans hfirst)))
  · exact Or.inr (Or.inr (Option.some.inj (hnew.symm.trans hsecond)))

/-- Evaluation uses the same actual row for the installed and witness
tiles. Only their one face is identified; the tiles need not be equal. -/
theorem odd_elbow_label_source (k : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ CBPElbow.elbowSlots ((FamilySelect.oddData k).slots r.b r.bp))
    (e : Direction 3) (l : Label) (selectors : List Sel)
    (hsymbol : x.2.1.face e = some (l.1, selectors))
    (hvalues : l.2 = selectors.map (evalSel (FamilySelect.oddData k).keyOf r)) :
    (∃ y ∈ (FamilySelect.oddData k).slots r.b r.bp,
      ((FamilySelect.oddData k).tile y.2.1 r) e = some l) ∨
      l = ((firstStoreRole r.b r.bp).classIndex, [r.s, r.t]) ∨
      l = ((secondStoreRole r.b r.bp).classIndex, [r.s, r.t]) := by
  rcases odd_elbow_face_source k r.b r.bp x hx e (l.1, selectors) hsymbol with
    ⟨y, hy, hfy⟩ | hnew | hnew
  · left
    refine ⟨y, hy, ?_⟩
    change (y.2.1.face e).map
      (fun f => (f.1, f.2.map (evalSel (FamilySelect.oddData k).keyOf r))) = some l
    rw [hfy, Option.map_some, ← hvalues]
  · right; left
    apply Prod.ext
    · exact congrArg (fun f : Nat × List Sel => f.1) hnew
    · have hA : selectors = [Sel.s, Sel.t] :=
        congrArg (fun f : Nat × List Sel => f.2) hnew
      simpa only [hA, List.map_cons, List.map_nil, evalSel] using hvalues
  · right; right
    apply Prod.ext
    · exact congrArg (fun f : Nat × List Sel => f.1) hnew
    · have hA : selectors = [Sel.s, Sel.t] :=
        congrArg (fun f : Nat × List Sel => f.2) hnew
      simpa only [hA, List.map_cons, List.map_nil, evalSel] using hvalues

/-- Four exact tree projections at the second store-role classes. -/
theorem second_store_template (read write : Bool) :
    FamilySelectSpelling.oddTemplates[(secondStoreRole read write).classIndex]? =
      some (2, false, (secondStoreRole read write).text) := by
  change (FamilySelectSpelling.oddTemplatesDescTree.render Template.render).toList.toArray[(secondStoreRole read write).classIndex]? = _
  rw [Tile.Checker.LocatedTree.array_lookup_eq]
  cases read <;> cases write <;> rfl

/-- The descriptor renderer fixes the store head for every semantic role. -/
theorem store_role_text_head (role : StoreRole true) :
    ∃ R, role.text = "c43-r1-BF0" ++
      String.ofList SelectStoreSpelling.storeChars ++ R := by
  let sh := SelectStoreSpelling.descriptorStoreShape role
  let P := String.ofList sh.2.1
  let R := "{0}" ++ (SelectStoreSpelling.midS P
    (String.ofList sh.2.2.1) (String.ofList sh.2.2.2.1) ++
      ("{1}" ++ SelectStoreSpelling.endS (String.ofList sh.2.2.2.2)))
  refine ⟨(P ++ ("," ++ (P ++ ":k"))) ++ R, ?_⟩
  have ht : role.text = ("c43-r1-BF0" ++ SelectStoreSpelling.headS P) ++ R := by
    exact SelectStoreSpelling.shape_split
      sh.2.1 sh.2.2.1 sh.2.2.2.1 sh.2.2.2.2 role.text
      (SelectStoreSpelling.descriptor_store_text role)
  simpa only [SelectStoreSpelling.headS, String.append_assoc] using ht

/-- The second actual store label has the same fixed store prefix after
successful parameter substitution and transport to its actual side. -/
theorem second_store_spell_head (k : Fin 4) (r : Row) (s : String)
    (hs : FamilySelectSpelling.nativeSpell? true
      ((secondStoreRole r.b r.bp).classIndex, [r.s, r.t]) = some s) :
    ∃ R, FamilySelectSpelling.spell k
      (true, ((secondStoreRole r.b r.bp).classIndex, [r.s, r.t])) =
      "c43-r1-" ++ ("BF" ++ toString k.val) ++
        String.ofList SelectStoreSpelling.storeChars ++ R := by
  obtain ⟨R, hR⟩ := store_role_text_head (secondStoreRole r.b r.bp)
  have ht := second_store_template r.b r.bp
  rw [hR] at ht
  exact SelectStoreSpelling.spell_head_some true k _ _ R 2 false ht
    SelectStoreSpelling.noB_store s hs

/-- Existing accepted stock validity applies at every direction. -/
theorem odd_stock_spelling_valid_face (k : Fin 4) (v : PTile)
    (hv : v ∈ (FamilySelect.oddData k).elbow.stock)
    (e : Direction 3) (l : Label) (hface : v e = some l) :
    ∃ s, FamilySelectSpelling.nativeSpell? true l = some s := by
  have hc : SelectStoreSpelling.stockCheckP true
      (FamilySelect.oddData k).elbow = true := by
    fin_cases k
    · exact SelectStoreSpelling.stockCheckP_BF0o
    · exact SelectStoreSpelling.stockCheckP_BF1o
    · exact SelectStoreSpelling.stockCheckP_BF2o
    · exact SelectStoreSpelling.stockCheckP_BF3o
  exact (SelectStoreSpelling.stock_validP true _ hc l ⟨v, hv, e, hface⟩).2

private theorem string_toString (s : String) : toString s = s := rfl

/-- The same exact character equation as the accepted keyed Port inverse
and OddExtras repair. The side text stays symbolic and cancels separately. -/
private theorem nonlaunch_chars (k : Fin 4) (parity : Bool)
    (key : FamilySelectKeyedRouteStructural.Key)
    (p : FamilySelectKeyedRouteStructural.Port) (hp : p ≠ .launch) :
    (FamilySelectKeyedRouteStructural.spell k parity key p).toList =
      "c43-r1-BF".toList ++ (toString k.val).toList ++ ':' ::
        ((FamilySelectKeyedRouteStructural.stem parity p).toList ++ '#' ::
          (FamilySelectKeyedRouteStructural.keyName key).toList) := by
  cases p <;>
    simp_all [FamilySelectKeyedRouteStructural.spell, string_toString,
      String.toList_append, List.append_assoc]

/-- A nonlaunch keyed label begins with edge or reset. The store label
begins with north. All path indices and every variable field stay symbolic. -/
theorem nonlaunch_ne_store_head (k : Fin 4) (parity : Bool)
    (key : FamilySelectKeyedRouteStructural.Key)
    (p : FamilySelectKeyedRouteStructural.Port) (hp : p ≠ .launch) (R : String) :
    FamilySelectKeyedRouteStructural.spell k parity key p ≠
      "c43-r1-" ++ ("BF" ++ toString k.val) ++
        String.ofList SelectStoreSpelling.storeChars ++ R := by
  intro h
  have hprefix : "c43-r1-" ++ "BF" = "c43-r1-BF" := rfl
  have hnormal : FamilySelectKeyedRouteStructural.spell k parity key p =
      "c43-r1-BF" ++ toString k.val ++
        String.ofList SelectStoreSpelling.storeChars ++ R := by
    simpa only [← String.append_assoc, hprefix] using h
  have hchars := congrArg String.toList hnormal
  rw [nonlaunch_chars k parity key p hp] at hchars
  simp only [String.toList_append, String.toList_ofList, List.append_assoc] at hchars
  have htail := List.append_cancel_left (List.append_cancel_left hchars)
  cases p with
  | launch => exact hp rfl
  | tailEdge i | lowerEdge phase i | westEdge i | headEdge i =>
      simp only [FamilySelectKeyedRouteStructural.stem, string_toString,
        String.toList_append, List.append_assoc] at htail
      have hc := congrArg (fun xs : List Char => xs[1]?) htail
      change some 'e' = some 'n' at hc
      cases hc
  | tailFork | resetLower phase | resetWestIn | resetArrive | resetUpper =>
      simp only [FamilySelectKeyedRouteStructural.stem, string_toString,
        String.toList_append, List.append_assoc] at htail
      have hc := congrArg (fun xs : List Char => xs[1]?) htail
      change some 'r' = some 'n' at hc
      cases hc

/-- A matching nonlaunch keyed label has an original same-direction face
at the same row as the queried transformed slot. -/
theorem odd_elbow_nonlaunch_face_source (k : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ CBPElbow.elbowSlots ((FamilySelect.oddData k).slots r.b r.bp))
    (e : Direction 3) (l : Label) (selectors : List Sel)
    (hsymbol : x.2.1.face e = some (l.1, selectors))
    (hvalues : l.2 = selectors.map (evalSel (FamilySelect.oddData k).keyOf r))
    (hvalid : ∃ s, FamilySelectSpelling.nativeSpell? true l = some s)
    (parity : Bool) (key : FamilySelectKeyedRouteStructural.Key)
    (p : FamilySelectKeyedRouteStructural.Port) (hp : p ≠ .launch)
    (hspell : FamilySelectKeyedRouteStructural.spell k parity key p =
      FamilySelectSpelling.spell k (true, l)) :
    ∃ y ∈ (FamilySelect.oddData k).slots r.b r.bp,
      ((FamilySelect.oddData k).tile y.2.1 r) e = some l := by
  rcases odd_elbow_label_source k r x hx e l selectors hsymbol hvalues with
    hold | hnew | hnew
  · exact hold
  · obtain ⟨s, hs⟩ := hvalid
    rw [hnew] at hs hspell
    obtain ⟨R, hhead⟩ := first_store_spell_head k r s hs
    exact False.elim (nonlaunch_ne_store_head k parity key p hp R (hspell.trans hhead))
  · obtain ⟨s, hs⟩ := hvalid
    rw [hnew] at hs hspell
    obtain ⟨R, hhead⟩ := second_store_spell_head k r s hs
    exact False.elim (nonlaunch_ne_store_head k parity key p hp R (hspell.trans hhead))

/-- Installed stock coverage keeps the complete physical source tile and
its actual row. The witness y has only a matching face, not tile equality. -/
theorem odd_stock_nonlaunch_face_source (k : Fin 4) (v : PTile)
    (hv : v ∈ (FamilySelect.oddData k).elbow.stock)
    (e : Direction 3) (l : Label) (hface : v e = some l)
    (parity : Bool) (key : FamilySelectKeyedRouteStructural.Key)
    (p : FamilySelectKeyedRouteStructural.Port) (hp : p ≠ .launch)
    (hspell : FamilySelectKeyedRouteStructural.spell k parity key p =
      FamilySelectSpelling.spell k (true, l)) :
    v ∈ (FamilySelect.oddData k).extras ∨
      ∃ r ∈ (FamilySelect.oddData k).rows,
        ∃ x ∈ CBPElbow.elbowSlots ((FamilySelect.oddData k).slots r.b r.bp),
          v = (FamilySelect.oddData k).tile x.2.1 r ∧
          ∃ y ∈ (FamilySelect.oddData k).slots r.b r.bp,
            ((FamilySelect.oddData k).tile y.2.1 r) e = some l := by
  rcases R5SelectOddElbowSource.odd_stock_face_source k v hv e l hface with
    hextra | ⟨r, hr, x, hx, heq, selectors, hsymbol, hvalues⟩
  · exact Or.inl hextra
  · refine Or.inr ⟨r, hr, x, hx, heq, ?_⟩
    exact odd_elbow_nonlaunch_face_source k r x hx e l selectors hsymbol hvalues
      (odd_stock_spelling_valid_face k v hv e l hface) parity key p hp hspell

end Tile.Section4.U4.R5SelectOddElbowFaces

#print axioms Tile.Section4.U4.R5SelectOddElbowFaces.elbow_face_of_skips
#print axioms Tile.Section4.U4.R5SelectOddElbowFaces.odd_first_store_sources
#print axioms Tile.Section4.U4.R5SelectOddElbowFaces.odd_elbow_nonlaunch_face_source
#print axioms Tile.Section4.U4.R5SelectOddElbowFaces.odd_stock_nonlaunch_face_source
