/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Odd.AlignHeaderAndEntry
import Tile.Construction.Select.OddElbowSource
import Tile.Construction.Select.SpellInj
import Tile.Construction.Orientation.CertSelNativeProved
import Tile.Construction.Passes.Fan.Receivers
import Tile.Construction.Orientation.SelectHeader
import Tile.Construction.Select.OddElbowFaces

/-! The original odd all-slot receiving fibre.  Source rows, original
positioned descriptors and actual whole stock tiles are retained throughout.
The spelling aliases are handled on their actual stock provenance, rather
than by imposing injectivity on all successful template labels. -/
set_option autoImplicit false

namespace Tile.Construction.Odd.SlotReceiver

open Tile.ATAM Tile.Geometry Tile.Checker
open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Select.StoreSpelling
open Tile.Construction.Select.Select

attribute [local irreducible] Data.stock Data.rows Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Rows depend only on the original number of states and option list.
No symbolic shapes, keys, slots or stocks are identified by this lemma. -/
private theorem rows_of_machine (D E : Data) (hn : D.n = E.n)
    (ho : D.optTable = E.optTable) : D.rows = E.rows := by
  unfold Data.rows Data.opts
  rw [hn,ho]

/-- Same-side original machine fields are identical; the odd elbow only
changes the source geometry.  Different sides are never identified. -/
theorem rows_eq_even (side : Fin 4) :
    (Tile.Construction.Family.Select.oddData side).elbow.rows =
        (Tile.Construction.Family.Select.evenData side).rows := by
  rw [Tile.Construction.Passes.Cbp.Elbow.rows_elbow]
  apply rows_of_machine
  · fin_cases side <;> rfl
  · fin_cases side <;> rfl

/-- Reuse the original checked read-one option uniqueness on actual odd
rows, with their source index and both original written bits retained. -/
theorem row_bp_eq (side : Fin 4) (r r' : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows)
    (hr' : r' ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows)
    (hb : r.b = true) (hb' : r'.b = true) (hs : r'.s = r.s) : r.bp = r'.bp := by
  have he := Tile.Construction.Orientation.CertSelNativeProved.tab_data side
  apply Tile.Construction.Orientation.CertSelNativeProved.row_bp_eq
      (Tile.Construction.Labels.SelExhaustion.tab side).base.wf
    (Tile.Construction.Orientation.CertSelNativeProved.readOneCheck_tab side) r r' _ _ hb hb' hs
  · rw [he,← rows_eq_even side]
    exact hr
  · rw [he,← rows_eq_even side]
    exact hr'

/-- Validity is used only for an actual face of a whole original stock tile. -/
theorem stock_valid (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock) (e : Direction 3)
    (l : Label) (hf : t e = some l) :
    (∃ entry, oddTemplates[l.1]? = some entry) ∧ ∃ v, nativeSpell? true l = some v := by
  have checked : stockCheckP true (Tile.Construction.Family.Select.oddData side).elbow = true := by
    fin_cases side
    · exact stockCheckP_BF0o
    · exact stockCheckP_BF1o
    · exact stockCheckP_BF2o
    · exact stockCheckP_BF3o
  exact stock_validP true _ checked l ⟨t,ht,e,hf⟩

/-- The public query's own row and indexed slot give intrinsic validity. -/
theorem query_valid (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l) :
    (∃ entry, oddTemplates[l.1]? = some entry) ∧ ∃ v, nativeSpell? true l = some v :=
  stock_valid side _ ((Tile.Construction.Family.Select.oddData side).elbow.tile_mem_stock r hr x
    (List.mem_of_getElem? hx)) d l hf

/-- Conversion at abstract arrays avoids unfolding the installed dictionaries
when the native spelling's original conditional is specialized. -/
private theorem lookup_true_of {α : Type} (A B : Array α) (i : Nat) (a : α)
    (ha : A[i]? = some a) : (if true then A else B)[i]? = some a := by
  change A[i]? = some a
  exact ha

/-- The existing scanner, with the successful original lookup held abstract.
No odd descriptor array is evaluated and no extra numeric bound is assumed. -/
theorem native_cases (c : Nat) (vs : List Nat) (ar : Nat) (km : Bool) (t v : String)
    (ht : oddTemplates[c]? = some (ar,km,t)) (hv : nativeSpell? true (c,vs) = some v) :
    (ar = 0 ∧ vs = [] ∧ v = t) ∨
    (ar = 1 ∧ ∃ a, ∃ ha : a < (Tile.Construction.Select.SpellInj.names km).size,
      vs = [a] ∧ v = t.replace "{0}" (Tile.Construction.Select.SpellInj.names km)[a]) ∨
    (ar = 2 ∧ ∃ a b, ∃ ha : a < (Tile.Construction.Select.SpellInj.names km).size,
      ∃ hb : b < (Tile.Construction.Select.SpellInj.names km).size, vs = [a,b] ∧
      v = (t.replace "{0}" (Tile.Construction.Select.SpellInj.names km)[a]).replace "{1}"
        (Tile.Construction.Select.SpellInj.names km)[b]) := by
  have ht' := lookup_true_of oddTemplates evenTemplates c (ar,km,t) ht
  unfold nativeSpell? at hv
  generalize (if true then oddTemplates else evenTemplates) = T at ht' hv
  generalize (if true then oddPrivate else evenPrivate) = P at hv
  dsimp only at hv
  rw [ht'] at hv
  dsimp only at hv
  rw [Tile.Construction.Select.SpellInj.names_eq]
  generalize (if km = true then keyNames else stationNames) = N at hv ⊢
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨e,rest⟩⟩⟩ <;> rcases ar with _ | _ | _ | ar <;>
    simp at hv
  · exact Or.inl ⟨rfl,rfl,hv.symm⟩
  · obtain ⟨x,hx,hxv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨ha,rfl⟩ := Array.getElem?_eq_some_iff.mp hx
    exact Or.inr (Or.inl ⟨rfl,a,ha,rfl,(Option.some.inj hxv).symm⟩)
  · obtain ⟨x,hx,hxv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨y,hy,hyv⟩ := Option.bind_eq_some_iff.mp hxv
    obtain ⟨ha,rfl⟩ := Array.getElem?_eq_some_iff.mp hx
    obtain ⟨hb,rfl⟩ := Array.getElem?_eq_some_iff.mp hy
    exact Or.inr (Or.inr ⟨rfl,a,b,ha,hb,rfl,(Option.some.inj hyv).symm⟩)


/-- The three genuine pairs of coincident original odd template classes. -/
def AliasClass (c : Nat) : Prop :=
  c = 236 ∨ c = 247 ∨ c = 250 ∨ c = 293 ∨ c = 304 ∨ c = 307

private def aliasWrite (c : Nat) : Bool := decide (293 ≤ c)

/-- Project only the six original complete site slices.  This does not
construct a new class checker or evaluate shapes/rows/stocks. -/
private theorem original_alias_source (b bp : Bool) (x : Slot)
    (hx : x ∈ BF0o.data.slots b bp) (e : Direction 3) (c : Nat) (A : List Sel)
    (hf : x.2.1.face e = some (c,A)) (hc : AliasClass c) :
    b = true ∧ bp = aliasWrite c ∧ A = [Sel.s] := by
  have hclass : x.2.1.classAt e = some c := by
    simp only [Kind.classAt,hf,Option.map_some]
  have hs := ((BF0o.data.complete_of_completeB BF0o.data_complete).slots b bp x hx e c hclass).2
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals change (b,bp,e,x.2.1,x.2.2) ∈ [_,_] at hs
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  all_goals rcases hs with hs | hs
  all_goals simp only [Prod.mk.injEq] at hs
  all_goals obtain ⟨rfl,rfl,rfl,hkind,_⟩ := hs
  all_goals rw [hkind] at hf
  all_goals simp only [BF0o.k191,BF0o.k192,BF0o.k193,BF0o.k194,BF0o.k195,
    BF0o.k250,BF0o.k251,BF0o.k252,Kind.face,xm,xp,ym,yp] at hf
  all_goals exact ⟨rfl,rfl,(congrArg Prod.snd (Option.some.inj hf)).symm⟩

/-- Alias provenance stays at the actual source row through the elbow.
Moved store bonds have different original classes and cannot be aliases. -/
private theorem slot_alias_source (side : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)
    (e : Direction 3) (c : Nat) (A : List Sel)
    (hf : x.2.1.face e = some (c,A)) (hc : AliasClass c) :
    r.b = true ∧ r.bp = aliasWrite c ∧ A = [Sel.s] := by
  have slots : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp) := hx
  rcases Tile.Construction.Select.OddElbowFaces.odd_elbow_face_source side r.b r.bp x slots e (c,A)
      hf with
    ⟨y,hy,hyf⟩ | first | second
  · have same : (Tile.Construction.Family.Select.oddData side).slots r.b r.bp =
      BF0o.data.slots r.b r.bp := by
      fin_cases side <;> rfl
    rw [same] at hy
    exact original_alias_source r.b r.bp y hy e c A hyf hc
  · have eq := congrArg Prod.fst first
    cases hb : r.b <;> cases hw : r.bp
    all_goals simp only [Tile.Construction.Select.OddElbowSemantic.firstStoreRole,
      Tile.Checker.CBPDescriptor.StoreRole.classIndex,hb,hw] at eq
    all_goals rcases hc with hc | hc | hc | hc | hc | hc <;> omega
  · have eq := congrArg Prod.fst second
    cases hb : r.b <;> cases hw : r.bp
    all_goals simp only [Tile.Construction.Select.OddElbowFaces.secondStoreRole,
      Tile.Checker.CBPDescriptor.StoreRole.classIndex,hb,hw] at eq
    all_goals rcases hc with hc | hc | hc | hc | hc | hc <;> omega

/-- Every actual stock alias has read-one, its original written bit and
its same source-only value.  Extras are included and excluded directly. -/
theorem stock_alias_source (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock) (e : Direction 3)
    (l : Label) (hf : t e = some l) (hc : AliasClass l.1) :
    ∃ r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows,
      r.b = true ∧ r.bp = aliasWrite l.1 ∧ l.2 = [r.s] := by
  rcases ((Tile.Construction.Family.Select.oddData side).elbow.mem_stock t).mp ht with
    ⟨r,hr,x,hx,rfl⟩ | extra
  · change (x.2.1.face e).map _ = some l at hf
    obtain ⟨⟨c,A⟩,symbolic,values⟩ := Option.map_eq_some_iff.mp hf
    have ceq : c = l.1 := congrArg Prod.fst values
    have veq : A.map (evalSel (Tile.Construction.Family.Select.oddData side).elbow.keyOf r) = l.2 :=
      congrArg Prod.snd values
    have source := slot_alias_source side r x hx e c A symbolic (ceq ▸ hc)
    refine ⟨r,hr,source.1,by simpa only [ceq] using source.2.1,?_⟩
    rw [source.2.2,List.map_cons,List.map_nil,evalSel] at veq
    exact veq.symm
  · have same : (Tile.Construction.Family.Select.oddData side).elbow.extras = BF0o.extras := by
      fin_cases side <;> rfl
    rw [same] at extra
    change t ∈ [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm] at extra
    simp only [List.mem_cons,List.not_mem_nil,or_false] at extra
    rcases extra with rfl | rfl | rfl | rfl | rfl
    all_goals rcases e with ⟨axis,sign⟩
    all_goals fin_cases axis <;> cases sign
    all_goals simp [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm,
      mk,xm,xp,ym,yp,zm,zp] at hf
    all_goals cases hf
    all_goals rcases hc with hc | hc | hc | hc | hc | hc <;> omega

/-- Two different original alias classes with the same values cannot
coexist as faces of actual whole stock tiles. -/
theorem aliases_contra (side : Fin 4) (t t' : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (ht' : t' ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (e e' : Direction 3) (l l' : Label) (hf : t e = some l) (hf' : t' e' = some l')
    (hc : AliasClass l.1) (hc' : AliasClass l'.1) (values : l'.2 = l.2)
    (different : aliasWrite l.1 ≠ aliasWrite l'.1) : False := by
  obtain ⟨r,hr,read,write,vals⟩ := stock_alias_source side t ht e l hf hc
  obtain ⟨r',hr',read',write',vals'⟩ := stock_alias_source side t' ht' e' l' hf' hc'
  have state : r'.s = r.s := by simpa only [vals,vals',List.cons.injEq,and_true] using values
  have same := row_bp_eq side r r' hr hr' read read' state
  exact different (write.symm.trans (same.trans write'))


namespace Grammar

open Tile.Checker.CBPDescriptor

/-- Constructor grammar of the original odd dictionary.  Parameters are
literal source fields, never machine states or generated row values. -/
inductive Form where
  | tail (key : Fin 4)
  | edge (n : Nat)
  | guide (fork : Bool)
  | reset
  | ln (n : Fin 2)
  | lo (zero : Bool)
  | bi | cp
  | branch (bit : Bool)
  | q (bit : Bool)
  | d (bit : Bool)
  | sa (bit : Bool)
  | np (read write : Bool) (n : Nat)
  | repair (read write : Bool) (n : Nat)
  | ret (read write : Bool) (n : Nat)
  | bridge (read write : Bool) (n : Nat) (outward : Bool)
  | store (role : StoreRole true)

private def bitText (b : Bool) : String := if b then "1" else "0"
private def entry (arity : Nat) (key : Bool) (head : Head) (body : String) : Nat × Bool × String :=
  (arity,key,"c43-r1-BF0" ++ head.text ++ body)
private def pairBody (stem : String) (b bp : Bool) (n : Nat) : String :=
  stem ++ "[o,o:k{0}," ++ bitText b ++ "," ++ bitText bp ++
    ",o:k{1}," ++ toString n ++ "]]]"

def Form.render : Form → Nat × Bool × String
  | .tail key => entry 0 false .edge
      ("dge[tail,o,0]#" ++ if key.val = 0 then "ALIGN" else
        if key.val = 1 then "FUP" else if key.val = 2 then "PACE" else "bterm")
  | .edge n => entry 1 false .edge ("dge[guide,o,{0}," ++ toString n ++ "]")
  | .guide fork => entry 1 false .guide (if fork then "uide-fork[o,{0}]" else "uide-in[o,{0}]")
  | .reset => entry 1 true .reset "eset-start[o,{0}]"
  | .ln n => entry 1 false .northl ("n[o,o:k{0}," ++ toString n.val ++ "]]]")
  | .lo zero => entry 1 false .northl ("o[o,o:k{0}," ++ (if zero then "0" else "3") ++ "]]]")
  | .bi => entry 1 false .northb "i[o,o:k{0}]]]"
  | .cp => entry 1 false .northc "p[o,o:k{0}]]]"
  | .branch b => entry 1 false .northb ("ranch[o,o:k{0}," ++ bitText b ++ "]]]")
  | .q b => entry 1 false .northq ("[o,o:k{0}," ++ bitText b ++ "]]]")
  | .d b => entry 1 false .northd ("[o,o:k{0}," ++ bitText b ++ "]]]")
  | .sa b => entry 1 false .northsa ("[o,o:k{0}," ++ bitText b ++ "]]]")
  | .np b bp n => entry 2 false .northn (pairBody "p" b bp n)
  | .repair b bp n => entry 2 false .northo (pairBody "dd-repair" b bp n)
  | .ret b bp n => entry 2 false .northr (pairBody "eturn" b bp n)
  | .bridge b bp n outward => entry 2 false .bridge
      ("idge,o,o:k{0}," ++ bitText b ++ "," ++ bitText bp ++ ",o:k{1}," ++
        toString n ++ "," ++ (if outward then "out" else "in") ++ "]]")
  | .store role => (2,false,role.text)

/-- Intrinsic positions of the source's monotone runs and seven joining
nodes. The predicate is not a replacement dictionary or lookup table. -/
def Form.Pos (i : Nat) : Form → Prop
  | .tail key => i = key.val
  | .edge n => n ≤ 61 ∧ i =
      if n < 2 then n+103 else if n < 12 then n+104 else if n <
                                                          22 then
                                                          n+105 else if n < 32 then n+106 else
      if n < 42 then n-24 else if n < 52 then n-23 else n-22
  | .guide fork => i = if fork then 41 else 102
  | .reset => i = 42
  | .ln n => i = 4+2*n.val
  | .lo zero => i = if zero then 101 else 5
  | .bi => i = 49
  | .cp => i = 60
  | .branch b => i = if b then 72 else 71
  | .q b => if b then i = 236 ∨ i = 293 else i = 83
  | .d b => if b then i = 247 ∨ i = 304 else i = 94
  | .sa b => if b then i = 250 ∨ i = 307 else i = 105
  | .np b bp n =>
      match b,bp with
      | false,false => n ≤ 17 ∧ i = if n < 3 then 18+11*n else if n < 9 then 40+n else 41+n
      | false,true => n ≤ 15 ∧ i = 139+n
      | true,false => n ≤ 13 ∧ i = 197+n
      | true,true => n ≤ 11 ∧ i = 254+n
  | .repair b bp n => n ≤ 4 ∧ i =
      match b,bp with
      | false,false => 62+n
      | false,true => 157+n
      | true,false => 213+n
      | true,true => 268+n
  | .ret b bp n =>
      match b,bp with
      | false,false => n ≤ 28 ∧ n ≠ 8 ∧ i =
          if n < 4 then 67+n else if n < 9 then 69+n else if n < 13 then 70+n else
          if n < 23 then 71+n else 72+n
      | false,true => n ≤ 30 ∧ n ≠ 12 ∧ i = if n < 12 then 162+n else 163+n
      | true,false => n ≤ 28 ∧ n ≠ 8 ∧ i =
          if n < 8 then 218+n else if n < 17 then 219+n else if n < 27 then 220+n else 221+n
      | true,true => n ≤ 30 ∧ n ≠ 12 ∧ i =
          if n < 12 then 273+n else if n < 19 then 274+n else if n < 29 then 275+n else 276+n
  | .bridge b bp n outward => n < 2 ∧ i =
      match b,bp with
      | false,false => if n = 0 then (if outward then 61 else 59) else (if outward then 78 else 77)
      | false,true => if n = 0 then (if outward then 156 else 155) else
                                      (if outward then 175 else 174)
      | true,false => if n = 0 then (if outward then 212 else 211) else
                                      (if outward then 227 else 226)
      | true,true => if n = 0 then (if outward then 267 else 266) else
                                      (if outward then 286 else 285)
  | .store role => i = role.classIndex

/-- A local fact about the actual descriptor at its absolute source index. -/
def Good {i : Nat} (d : Template true i) : Prop :=
  ∃ form : Form, form.Pos i ∧ Template.render i d = form.render

def AllGood : {lo n : Nat} → LocatedTree (Template true) lo n → Prop
  | _,_,.leaf _ => True
  | _,_,.node left value right => AllGood left ∧ Good value ∧ AllGood right

/-- Preserve the exact absolute source index through original tree lookup. -/
theorem lookup_good {lo n : Nat} (tree : LocatedTree (Template true) lo n)
    (good : AllGood tree) {j : Nat} {value : Nat × Bool × String}
    (lookup : (tree.render Template.render).get? j = some value) :
    ∃ form : Form, form.Pos (lo+j) ∧ value = form.render := by
  induction tree generalizing j with
  | leaf => simp [LocatedTree.render,IndexTree.T.get?] at lookup
  | @node lo nl nr left value0 right ihl ihr =>
      obtain ⟨gl,⟨form,pos,render⟩,gr⟩ := good
      simp only [LocatedTree.render,IndexTree.T.get?,LocatedTree.render_size] at lookup
      split_ifs at lookup with less equal
      · exact ihl gl lookup
      · exact ⟨form,by simpa only [equal] using pos,(Option.some.inj lookup).symm.trans render⟩
      · obtain ⟨form,pos,render⟩ := ihr gr lookup
        refine ⟨form,?_,render⟩
        have same : lo+nl+1+(j-nl-1) = lo+j := by omega
        simpa only [same] using pos

/-- Equal semantic constructors identify the original position, except the
three genuine duplicate short roles already controlled by stock provenance. -/
theorem position_unique (form : Form) (i j : Nat) (hi : form.Pos i) (hj : form.Pos j) :
    i = j ∨ (AliasClass i ∧ AliasClass j ∧ aliasWrite i ≠ aliasWrite j) := by
  cases form with
  | q b | d b | sa b =>
      cases b
      · exact Or.inl (hi.trans hj.symm)
      · simp only [Form.Pos,if_true] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        all_goals first | exact Or.inl rfl | exact Or.inr ⟨by simp [AliasClass],by
            simp [AliasClass],by decide⟩
  | np b bp n =>
      cases b <;> cases bp
      all_goals exact Or.inl (hi.2.trans hj.2.symm)
  | ret b bp n =>
      cases b <;> cases bp
      all_goals exact Or.inl (hi.2.2.trans hj.2.2.symm)
  | edge n => exact Or.inl (hi.2.trans hj.2.symm)
  | repair b bp n => exact Or.inl (hi.2.trans hj.2.symm)
  | bridge b bp n outward => exact Or.inl (hi.2.trans hj.2.symm)
  | _ => exact Or.inl (hi.trans hj.symm)

private theorem good_of {i : Nat} (d : Template true i) (form : Form)
    (pos : form.Pos i) (render : Template.render i d = form.render) : Good d :=
  ⟨form,pos,render⟩

open Lean Elab Tactic Meta in
/-- Read the syntactic literal fields of one original descriptor, proposing
only a semantic constructor witness. Both the original rendered body and
absolute position are then checked by the kernel; no source array is run. -/
elab "odd_source_form" : tactic => do
  let goal ← getMainGoal
  let ty := (← instantiateMVars (← goal.getType)).consumeMData
  unless ty.isAppOf ``Good do throwError "expected Good application; raw goal {repr ty}"
  let desc := (← whnf ty.getAppArgs.back!).consumeMData
  let args := desc.getAppArgs
  let num (n : Nat) : TSyntax `term := ⟨Syntax.mkNumLit (toString n)⟩
  let form : TSyntax `term ← if desc.isAppOf ``Tile.Checker.CBPDescriptor.Template.store then do
      let role ← Lean.PrettyPrinter.delab args.back!
      `(Form.store $role)
    else do
      unless desc.isAppOf ``Tile.Checker.CBPDescriptor.Template.nonStore do
          throwError "expected original descriptor constructor; got {desc}; goal {ty}"
      let .lit (.strVal body) := args.back! | throwError "expected original literal body"
      let head := args[args.size-2]!
      let fields := body.splitOn ","
      let natOf (v : String) : TacticM Nat := do
        let digits := String.ofList (v.toList.takeWhile Char.isDigit)
        match digits.toNat? with
        | some n => pure n
        | none => throwError "expected original numeric literal field: {v}"
      let lastNat : TacticM Nat := natOf fields.getLast!
      let boolOf (v : String) : TacticM (TSyntax `term) :=
        if v == "1" then `(true) else if v == "0" then `(false)
        else throwError "expected original bit field: {v}"
      if head.isConstOf ``Head.edge then
        if body.startsWith "dge[guide," then
          `(Form.edge $(num (← lastNat)))
        else if body == "dge[tail,o,0]#ALIGN" then `(Form.tail ⟨0,by decide⟩)
        else if body == "dge[tail,o,0]#FUP" then `(Form.tail ⟨1,by decide⟩)
        else if body == "dge[tail,o,0]#PACE" then `(Form.tail ⟨2,by decide⟩)
        else if body == "dge[tail,o,0]#bterm" then `(Form.tail ⟨3,by decide⟩)
        else throwError "unclassified original edge constructor"
      else if head.isConstOf ``Head.guide then
        if body == "uide-fork[o,{0}]" then `(Form.guide true)
        else if body == "uide-in[o,{0}]" then `(Form.guide false)
        else throwError "unclassified original guide constructor"
      else if head.isConstOf ``Head.reset then `(Form.reset)
      else if head.isConstOf ``Head.northl then
        if body.startsWith "n[" then `(Form.ln ⟨$(num (← lastNat)),by decide⟩)
        else if (← lastNat) == 0 then `(Form.lo true) else `(Form.lo false)
      else if head.isConstOf ``Head.northb then
        if body == "i[o,o:k{0}]]]" then `(Form.bi)
        else `(Form.branch $(← boolOf (String.ofList (fields.getLast!.toList.takeWhile
            Char.isDigit))))
      else if head.isConstOf ``Head.northc then `(Form.cp)
      else if head.isConstOf ``Head.northq then
        `(Form.q $(← boolOf (String.ofList (fields.getLast!.toList.takeWhile Char.isDigit))))
      else if head.isConstOf ``Head.northd then
        `(Form.d $(← boolOf (String.ofList (fields.getLast!.toList.takeWhile Char.isDigit))))
      else if head.isConstOf ``Head.northsa then
        `(Form.sa $(← boolOf (String.ofList (fields.getLast!.toList.takeWhile Char.isDigit))))
      else if head.isConstOf ``Head.bridge then
        let b ← boolOf fields[3]!
        let bp ← boolOf fields[4]!
        let n ← natOf fields[6]!
        let out ← if fields.getLast!.startsWith "out" then `(true) else `(false)
        `(Form.bridge $b $bp $(num n) $out)
      else
        let b ← boolOf fields[2]!
        let bp ← boolOf fields[3]!
        let n ← lastNat
        if head.isConstOf ``Head.northn then `(Form.np $b $bp $(num n))
        else if head.isConstOf ``Head.northo then `(Form.repair $b $bp $(num n))
        else if head.isConstOf ``Head.northr then `(Form.ret $b $bp $(num n))
        else throwError "unclassified original head"
  evalTactic (← `(tactic| (refine good_of _ $form ?_ ?_ <;>
    first | (dsimp only [Form.Pos]; decide) | rfl)))

/-- The grammar is proved of the installed positioned tree itself.  The
only computation is the kernel's small literal body/position equality at
its original constructors, not a generated or evaluated template table. -/
theorem original_good : AllGood oddTemplatesDescTree := by
  simp only [oddTemplatesDescTree,oddTemplatesDescBlock0,oddTemplatesDescBlock1,
    oddTemplatesDescBlock2,oddTemplatesDescBlock3,oddTemplatesDescBlock4,
    oddTemplatesDescBlock5,oddTemplatesDescBlock6,oddTemplatesDescBlock7,AllGood,
    true_and,and_true]
  repeat' apply And.intro
  all_goals odd_source_form

/-- Every successful lookup is a source semantic form at its exact class. -/
theorem original_lookup (c : Nat) (value : Nat × Bool × String)
    (h : oddTemplates[c]? = some value) :
    ∃ form : Form, form.Pos c ∧ value = form.render := by
  change (oddTemplatesDescTree.render Template.render).toList.toArray[c]? = some value at h
  rw [LocatedTree.array_lookup_eq] at h
  simpa only [Nat.zero_add] using lookup_good oddTemplatesDescTree original_good h

end Grammar


namespace Grammar

open Tile.Construction.Select.SpellInj

private def oneEntry (key : Bool) (P Q : String) : TEntry := ⟨1,key,P.toList,[],Q.toList⟩
private def twoEntry (P M Q : String) : TEntry := ⟨2,false,P.toList,M.toList,Q.toList⟩
private def pairMid (b bp : Bool) : String :=
  "," ++ bitText b ++ "," ++ bitText bp ++ ",o:k"
private def endIndex (n : Nat) : String := "," ++ toString n ++ "]]]"
private def tailName (key : Fin 4) : String :=
  if key.val = 0 then "ALIGN" else if key.val = 1 then "FUP" else
  if key.val = 2 then "PACE" else "bterm"

/-- The existing scanner record, supplied by semantic source constructors.
It is not an auxiliary dictionary or a table indexed by class ordinals. -/
def Form.asEntry : Form → TEntry
  | .tail key => ⟨0,false,(":edge[tail,o,0]#" ++ tailName key).toList,[],[]⟩
  | .edge n => oneEntry false ":edge[guide,o," ("," ++ toString n ++ "]")
  | .guide fork => oneEntry false (if fork then ":guide-fork[o," else ":guide-in[o,") "]"
  | .reset => oneEntry true ":reset-start[o," "]"
  | .ln n => oneEntry false ":north[north17[base,ln[o,o:k" (endIndex n.val)
  | .lo zero => oneEntry false ":north[north17[base,lo[o,o:k" (if zero then ",0]]]" else ",3]]]")
  | .bi => oneEntry false ":north[north17[base,bi[o,o:k" "]]]"
  | .cp => oneEntry false ":north[north17[base,cp[o,o:k" "]]]"
  | .branch b => oneEntry false ":north[north17[base,branch[o,o:k" ("," ++ bitText b ++ "]]]")
  | .q b => oneEntry false ":north[north17[base,q[o,o:k" ("," ++ bitText b ++ "]]]")
  | .d b => oneEntry false ":north[north17[base,d[o,o:k" ("," ++ bitText b ++ "]]]")
  | .sa b => oneEntry false ":north[north17[base,sa[o,o:k" ("," ++ bitText b ++ "]]]")
  | .np b bp n => twoEntry ":north[north17[base,np[o,o:k" (pairMid b bp) (endIndex n)
  | .repair b bp n => twoEntry ":north[north17[base,odd-repair[o,o:k" (pairMid b bp) (endIndex n)
  | .ret b bp n => twoEntry ":north[north17[base,return[o,o:k" (pairMid b bp) (endIndex n)
  | .bridge b bp n outward => twoEntry ":north[north17[bridge,o,o:k" (pairMid b bp)
      ("," ++ toString n ++ "," ++ (if outward then "out" else "in") ++ "]]")
  | .store role =>
      let f := role.fields
      twoEntry (":north[north17[base,store[" ++ f.1 ++ "," ++ f.1 ++ ":k")
        ("," ++ bitText f.2.1 ++ "," ++ bitText f.2.2.1 ++ "," ++ f.1 ++ ":k")
        ("," ++ f.2.2.2 ++ "]]]")

/-- The semantic source form is exactly the original scanner's template,
including its arity and key-mode flag. -/
theorem Form.entry_render (form : Form) :
    (form.asEntry.ar,form.asEntry.km,form.asEntry.tmpl) = form.render := by
  cases form with
  | store role =>
      cases role
      all_goals
        dsimp only [Form.asEntry,Form.render,entry,oneEntry,twoEntry,tailName,pairMid,pairBody,
          endIndex,Tile.Construction.Select.SpellInj.TEntry.tmpl,
              Tile.Checker.CBPDescriptor.Head.text,
          Tile.Checker.CBPDescriptor.Head.suffix,Tile.Checker.CBPDescriptor.StoreRole.text,
          Tile.Checker.CBPDescriptor.StoreRole.body,Tile.Checker.CBPDescriptor.StoreRole.fields,
              bitText]
        simp only [String.ofList_toList,← String.append_assoc,String.reduceAppend]
        all_goals simp only [String.append_assoc,String.reduceAppend,Bool.false_eq_true,
          if_true,if_false]
  | guide fork | lo fork =>
      cases fork
      all_goals
        dsimp only [Form.asEntry,Form.render,entry,oneEntry,twoEntry,tailName,pairMid,pairBody,
          endIndex,Tile.Construction.Select.SpellInj.TEntry.tmpl,
              Tile.Checker.CBPDescriptor.Head.text,
          Tile.Checker.CBPDescriptor.Head.suffix,Tile.Checker.CBPDescriptor.StoreRole.text,
          Tile.Checker.CBPDescriptor.StoreRole.body,Tile.Checker.CBPDescriptor.StoreRole.fields,
              bitText]
        simp only [String.ofList_toList,← String.append_assoc,String.reduceAppend]
        all_goals simp only [String.append_assoc,String.reduceAppend,Bool.false_eq_true,
          if_true,if_false]
  | _ =>
      dsimp only [Form.asEntry,Form.render,entry,oneEntry,twoEntry,tailName,pairMid,pairBody,
        endIndex,Tile.Construction.Select.SpellInj.TEntry.tmpl,Tile.Checker.CBPDescriptor.Head.text,
        Tile.Checker.CBPDescriptor.Head.suffix,Tile.Checker.CBPDescriptor.StoreRole.text,
        Tile.Checker.CBPDescriptor.StoreRole.body,Tile.Checker.CBPDescriptor.StoreRole.fields,
            bitText]
      simp only [String.ofList_toList,← String.append_assoc,String.reduceAppend]
      all_goals simp only [String.append_assoc,String.reduceAppend,Bool.false_eq_true,
        if_true,if_false]


open Tile.Construction.Select.StoreSpelling

private theorem one_ok (P Q : String)
    (hp0 : 0 < P.utf8ByteSize) (hp123 : NoByte 123 P) (hp66 : NoByte 66 P) (hp70 : NoByte 70 P)
    (hq123 : NoByte 123 Q) (hq66 : NoByte 66 Q) (hq70 : NoByte 70 Q)
    (hsep : sepHead Q.toList = true) (hq0 : 0 < Q.utf8ByteSize) :
    EntryOK (oneEntry false P Q) := by
  dsimp only [oneEntry,EntryOK]
  simp only [String.ofList_toList]
  refine ⟨by decide,fun _ => trivial,?_,hp0,hp123,by decide,hq123,hp66,by decide,hq66,
    by decide,hq70,?_,?_,fun _ => ⟨hsep,hq0⟩,?_,?_⟩
  · intro impossible; omega
  · intro impossible; omega
  · intro _
    exact noStartIn_of_noByte' 70 h0FUP hbFUP hp70
  · intro impossible; omega
  · intro impossible; cases impossible

private theorem two_ok (P M Q : String)
    (hp0 : 0 < P.utf8ByteSize) (hp123 : NoByte 123 P) (hp66 : NoByte 66 P) (hp70 : NoByte 70 P)
    (hm123 : NoByte 123 M) (hm66 : NoByte 66 M) (hm70 : NoByte 70 M)
    (hq123 : NoByte 123 Q) (hq66 : NoByte 66 Q) (hq70 : NoByte 70 Q)
    (hsepM : sepHead M.toList = true) (hsepQ : sepHead Q.toList = true)
    (hq0 : 0 < Q.utf8ByteSize) : EntryOK (twoEntry P M Q) := by
  dsimp only [twoEntry,EntryOK]
  simp only [String.ofList_toList]
  refine ⟨by decide,?_,?_,hp0,hp123,hm123,hq123,hp66,hm66,hq66,hm70,hq70,?_,?_,
    fun _ => ⟨hsepQ,hq0⟩,fun _ => hsepM,?_⟩
  · intro impossible; omega
  · intro impossible; omega
  · intro impossible; omega
  · intro _
    exact noStartIn_of_noByte' 70 h0FUP hbFUP hp70
  · intro impossible; cases impossible

/-- Decimal fields are checked by the original digit-list induction.  The
leading comma supplies the delimiter and positive length independently of n. -/
private theorem decimal_suffix (n : Nat) (S : String)
    (h123 : NoByte 123 S) (h66 : NoByte 66 S) (h70 : NoByte 70 S) :
    NoByte 123 ("," ++ toString n ++ S) ∧
    NoByte 66 ("," ++ toString n ++ S) ∧
    NoByte 70 ("," ++ toString n ++ S) ∧
    sepHead ("," ++ toString n ++ S).toList = true ∧
    0 < ("," ++ toString n ++ S).utf8ByteSize := by
  refine ⟨NoByte.append (NoByte.append (by decide) (noByte_toString 123 (by decide) n)) h123,
    NoByte.append (NoByte.append (by decide) (noByte_toString 66 (by decide) n)) h66,
    NoByte.append (NoByte.append (by decide) (noByte_toString 70 (by decide) n)) h70,?_,?_⟩
  · simp only [String.toList_append,List.append_assoc]
    rfl
  · exact Tile.Construction.Select.StoreSpelling.pos_append_left _
      (Tile.Construction.Select.StoreSpelling.pos_append_left _ (by decide))

/-- The two source bit fields contain no placeholder or namespace bytes. -/
private theorem pair_mid_ok (b bp : Bool) :
    NoByte 123 (pairMid b bp) ∧ NoByte 66 (pairMid b bp) ∧ NoByte 70 (pairMid b bp) ∧
    sepHead (pairMid b bp).toList = true := by
  cases b <;> cases bp <;> decide

/-- Reuse the same source bit and decimal grammar for all three path heads. -/
private theorem path_entry_ok (P : String) (hp0 : 0 < P.utf8ByteSize)
    (hp123 : NoByte 123 P) (hp66 : NoByte 66 P) (hp70 : NoByte 70 P)
    (b bp : Bool) (n : Nat) : EntryOK (twoEntry P (pairMid b bp) (endIndex n)) := by
  obtain ⟨hm123,hm66,hm70,hmsep⟩ := pair_mid_ok b bp
  obtain ⟨hq123,hq66,hq70,hqsep,hqpos⟩ := decimal_suffix n "]]]" (by decide) (by decide) (by decide)
  exact two_ok P _ _ hp0 hp123 hp66 hp70 hm123 hm66 hm70 hq123 hq66 hq70 hmsep hqsep hqpos

private theorem bridge_entry_ok (b bp : Bool) (n : Nat) (out : Bool) :
    EntryOK (Form.bridge b bp n out).asEntry := by
  obtain ⟨hm123,hm66,hm70,hmsep⟩ := pair_mid_ok b bp
  have hQ := decimal_suffix n ("," ++ (if out then "out" else "in") ++ "]]")
    (by cases out <;> decide) (by cases out <;> decide) (by cases out <;> decide)
  obtain ⟨hq123,hq66,hq70,hqsep,hqpos⟩ := hQ
  have h := two_ok ":north[north17[bridge,o,o:k" (pairMid b bp)
    ("," ++ toString n ++ ("," ++ (if out then "out" else "in") ++ "]]"))
    (by decide) (by decide) (by decide) (by decide)
    hm123 hm66 hm70 hq123 hq66 hq70 hmsep hqsep hqpos
  simpa only [Form.asEntry,String.append_assoc] using h

/-- The twelve original store constructors have only literal fields. -/
private theorem store_entry_ok (role : CBPDescriptor.StoreRole true) :
    EntryOK (Form.store role).asEntry := by
  cases role <;> decide

/-- Generic decimal fields use the original digit-list induction.  All
other literal pieces are checked at their source grammar constructors. -/
theorem Form.entry_ok (form : Form) : EntryOK form.asEntry := by
  cases form with
  | tail key => fin_cases key <;> decide
  | ln n => fin_cases n <;> decide
  | guide b | lo b | branch b | q b | d b | sa b => cases b <;> decide
  | reset | bi | cp => decide
  | store role => exact store_entry_ok role
  | edge n =>
      obtain ⟨h123,h66,h70,hsep,hpos⟩ := decimal_suffix n "]" (by decide) (by decide) (by decide)
      exact one_ok _ _ (by decide) (by decide) (by decide) (by decide) h123 h66 h70 hsep hpos
  | np b bp n | repair b bp n | ret b bp n =>
      exact path_entry_ok _ (by decide) (by decide) (by decide) (by decide) b bp n
  | bridge b bp n out => exact bridge_entry_ok b bp n out

/-- Decimal numerals have neither of the source name-field delimiters. -/
private theorem decimal_sep (n : Nat) :
    ∀ c ∈ (toString n).toList, isSep c = false := by
  intro c hc
  have hcomma : c ≠ ',' := by
    intro he; subst c; exact comma_not_mem_toString n hc
  have hrbr : c ≠ ']' := by
    intro he; subst c; exact rbr_not_mem_toString n hc
  simp only [isSep,Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  exact ⟨hcomma,hrbr⟩

/-- A comma-delimited decimal field cannot be a proper suffix of another
such field with the same closing literal.  No bound on the natural is used. -/
private theorem decimal_suffix_inj (n m : Nat) (S : String)
    (h : ("," ++ toString n ++ S).toList <:+ ("," ++ toString m ++ S).toList) : n = m := by
  obtain ⟨pre,h⟩ := h
  simp only [String.toList_append,show ",".toList = [','] by decide] at h
  have hcut : pre ++ (',' :: (toString n).toList) = ',' :: (toString m).toList := by
    apply List.append_cancel_right (bs := S.toList)
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
  have hrev := congrArg List.reverse hcut
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc] at hrev
  have hn : ∀ c ∈ (toString n).toList.reverse, isSep c = false :=
    fun c hc => decimal_sep n c (List.mem_reverse.mp hc)
  have hm : ∀ c ∈ (toString m).toList.reverse, isSep c = false :=
    fun c hc => decimal_sep m c (List.mem_reverse.mp hc)
  have hnm := (sep_inj2 _ _ _ _ ',' ',' hn hm (by decide) (by decide) hrev).1
  exact toString_inj (String.toList_injective (List.reverse_injective hnm))

private theorem incompS_of_not_suffix {a b : List Char}
    (hab : ¬ a <:+ b) (hba : ¬ b <:+ a) : incompS a b = true := by
  simp only [incompS,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · cases h : a.isSuffixOf b
    · rfl
    · exact False.elim (hab (List.isSuffixOf_iff_suffix.mp h))
  · cases h : b.isSuffixOf a
    · rfl
    · exact False.elim (hba (List.isSuffixOf_iff_suffix.mp h))

private theorem decimal_incomp (n m : Nat) (S : String) (hne : n ≠ m) :
    incompS ("," ++ toString n ++ S).toList ("," ++ toString m ++ S).toList = true :=
  incompS_of_not_suffix (fun h => hne (decimal_suffix_inj n m S h))
    (fun h => hne (decimal_suffix_inj m n S h).symm)

/-- Distinct closing source literals remain distinct after arbitrary prefixes. -/
private theorem incompS_append (a b S T : List Char) (h : incompS S T = true) :
    incompS (a ++ S) (b ++ T) = true := by
  obtain ⟨hst,hts⟩ := incompS_spec h
  apply incompS_of_not_suffix
  · rintro ⟨pre,hpre⟩
    exact suffix_contra (a := pre ++ a) (b := S) (c := b) (d := T)
      (by simpa only [List.append_assoc] using hpre) hst hts
  · rintro ⟨pre,hpre⟩
    exact suffix_contra (a := pre ++ b) (b := T) (c := a) (d := S)
      (by simpa only [List.append_assoc] using hpre) hts hst

/-- Read only the fixed source head, before any filled name.  These
patterns are the original displayed grammar, not an inventory lookup. -/
private def northTag : List Char → Nat
  | 'l' :: 'n' :: _ => 4
  | 'l' :: 'o' :: _ => 5
  | 'b' :: 'i' :: _ => 6
  | 'c' :: 'p' :: _ => 7
  | 'b' :: 'r' :: _ => 8
  | 'q' :: _ => 9
  | 'd' :: _ => 10
  | 's' :: 'a' :: _ => 11
  | 'n' :: 'p' :: _ => 12
  | 'o' :: 'd' :: _ => 13
  | 'r' :: 'e' :: _ => 14
  | 's' :: 't' :: _ => 16
  | _ => 17

private def headTag : List Char → Nat
  | ':' :: 'e' :: 'd' :: 'g' :: 'e' :: '[' :: 't' :: _ => 0
  | ':' :: 'e' :: 'd' :: 'g' :: 'e' :: '[' :: 'g' :: _ => 1
  | ':' :: 'g' :: _ => 2
  | ':' :: 'r' :: _ => 3
  | ':' :: 'n' :: 'o' :: 'r' :: 't' :: 'h' :: '[' ::
      'n' :: 'o' :: 'r' :: 't' :: 'h' :: '1' :: '7' :: '[' ::
      'b' :: 'a' :: 's' :: 'e' :: ',' :: rest => northTag rest
  | ':' :: 'n' :: 'o' :: 'r' :: 't' :: 'h' :: '[' ::
      'n' :: 'o' :: 'r' :: 't' :: 'h' :: '1' :: '7' :: '[' :: 'b' :: 'r' :: _ => 15
  | _ => 17

private def Form.tag : Form → Nat
  | .tail _ => 0 | .edge _ => 1 | .guide _ => 2 | .reset => 3
  | .ln _ => 4 | .lo _ => 5 | .bi => 6 | .cp => 7 | .branch _ => 8
  | .q _ => 9 | .d _ => 10 | .sa _ => 11 | .np _ _ _ => 12
  | .repair _ _ _ => 13 | .ret _ _ _ => 14 | .bridge _ _ _ _ => 15 | .store _ => 16

/-- Arbitrary filled names cannot change their preceding source head. -/
private theorem headTag_tail (form : Form) (xs ys : List Char) :
    headTag (tailL form.asEntry xs ys) = form.tag := by
  cases form with
  | store role =>
      cases role
      all_goals
        dsimp only [Form.asEntry,twoEntry,tailL,CBPDescriptor.StoreRole.fields]
        simp only [String.toList_append]
        rfl
  | guide b =>
      cases b
      all_goals
        dsimp only [Form.asEntry,oneEntry,tailL]
        rfl
  | _ =>
      dsimp only [Form.asEntry,oneEntry,twoEntry,tailL]
      simp only [String.toList_append]
      rfl

private theorem tag_eq_of_tail (form form' : Form) (xs ys xs' ys' : List Char)
    (h : tailL form.asEntry xs ys = tailL form'.asEntry xs' ys') : form.tag = form'.tag := by
  have hh := congrArg headTag h
  simpa only [headTag_tail] using hh

private theorem distinct_of_suffix (E E' : TEntry)
    (h : incompS (lastLit E) (lastLit E') = true) : distinct E E' = true := by
  simp only [distinct,h,Bool.or_true,Bool.true_or]

private theorem two_distinct_mid (P M M' Q Q' : String)
    (h : incompP M.toList.tail M'.toList.tail = true) :
    distinct (twoEntry P M Q) (twoEntry P M' Q') = true := by
  simp only [distinct,twoEntry,beq_self_eq_true,Nat.reduceBEq,Bool.true_and,h,Bool.or_true]

/-- Only the two original literal bit fields are compared here. -/
private theorem pair_mid_compare (b bp b' bp' : Bool) :
    pairMid b bp = pairMid b' bp' ∨
      incompP (pairMid b bp).toList.tail (pairMid b' bp').toList.tail = true := by
  cases b <;> cases bp <;> cases b' <;> cases bp' <;> decide

private theorem one_decimal_compare (P S : String) (n m : Nat) :
    oneEntry false P ("," ++ toString n ++ S) = oneEntry false P ("," ++ toString m ++ S) ∨
      distinct (oneEntry false P ("," ++ toString n ++ S))
        (oneEntry false P ("," ++ toString m ++ S)) = true := by
  by_cases h : n = m
  · subst m; exact Or.inl rfl
  · apply Or.inr
    apply distinct_of_suffix
    exact decimal_incomp n m S h

private theorem two_decimal_compare (P S : String) (b bp b' bp' : Bool) (n m : Nat) :
    twoEntry P (pairMid b bp) ("," ++ toString n ++ S) =
      twoEntry P (pairMid b' bp') ("," ++ toString m ++ S) ∨
      distinct (twoEntry P (pairMid b bp) ("," ++ toString n ++ S))
        (twoEntry P (pairMid b' bp') ("," ++ toString m ++ S)) = true := by
  rcases pair_mid_compare b bp b' bp' with hmid | hmid
  · by_cases h : n = m
    · subst m; rw [hmid]; exact Or.inl rfl
    · exact Or.inr (distinct_of_suffix _ _ (decimal_incomp n m S h))
  · exact Or.inr (two_distinct_mid _ _ _ _ _ hmid)

private theorem bridge_compare (b bp b' bp' : Bool) (n m : Nat) (out out' : Bool) :
    (Form.bridge b bp n out).asEntry = (Form.bridge b' bp' m out').asEntry ∨
      distinct (Form.bridge b bp n out).asEntry (Form.bridge b' bp' m out').asEntry = true := by
  cases out <;> cases out'
  · dsimp only [Form.asEntry]
    simpa only [Bool.false_eq_true,if_true,if_false,String.append_assoc,String.reduceAppend] using
      two_decimal_compare ":north[north17[bridge,o,o:k" ",in]]" b bp b' bp' n m
  · apply Or.inr
    apply distinct_of_suffix
    dsimp only [Form.asEntry,twoEntry,lastLit]
    have hi := incompS_append ("," ++ toString n).toList ("," ++ toString m).toList
        ",in]]".toList ",out]]".toList (by decide)
    simp only [String.append_assoc,String.reduceAppend,String.toList_append,List.append_assoc]
        at ⊢ hi
    exact hi
  · apply Or.inr
    apply distinct_of_suffix
    dsimp only [Form.asEntry,twoEntry,lastLit]
    have hi := incompS_append ("," ++ toString n).toList ("," ++ toString m).toList
        ",out]]".toList ",in]]".toList (by decide)
    simp only [String.append_assoc,String.reduceAppend,String.toList_append,List.append_assoc]
        at ⊢ hi
    exact hi
  · dsimp only [Form.asEntry]
    simpa only [Bool.false_eq_true,if_true,if_false,String.append_assoc,String.reduceAppend] using
      two_decimal_compare ":north[north17[bridge,o,o:k" ",out]]" b bp b' bp' n m

/-- Equal original source heads have either the same scanner entry or
incomparable literal fields.  Decimal indices remain arbitrary. -/
private theorem entry_compare (form form' : Form) (htag : form.tag = form'.tag) :
    form.asEntry = form'.asEntry ∨ distinct form.asEntry form'.asEntry = true := by
  cases form <;> cases form'
  all_goals simp [Form.tag] at htag
  case tail.tail key key' => fin_cases key <;> fin_cases key' <;> decide
  case edge.edge n m => exact one_decimal_compare _ _ n m
  case guide.guide b b' => cases b <;> cases b' <;> decide
  case reset.reset => exact Or.inl rfl
  case ln.ln n m => fin_cases n <;> fin_cases m <;> decide
  case lo.lo b b' => cases b <;> cases b' <;> decide
  case bi.bi => exact Or.inl rfl
  case cp.cp => exact Or.inl rfl
  case branch.branch b b' => cases b <;> cases b' <;> decide
  case q.q b b' => cases b <;> cases b' <;> decide
  case d.d b b' => cases b <;> cases b' <;> decide
  case sa.sa b b' => cases b <;> cases b' <;> decide
  case np.np b bp n b' bp' m => exact two_decimal_compare _ _ b bp b' bp' n m
  case repair.repair b bp n b' bp' m => exact two_decimal_compare _ _ b bp b' bp' n m
  case ret.ret b bp n b' bp' m => exact two_decimal_compare _ _ b bp b' bp' n m
  case bridge.bridge b bp n out b' bp' m out' => exact bridge_compare b bp b' bp' n m out out'
  case store.store role role' => cases role <;> cases role' <;> decide

/-- The existing generic delimiter theorem now applies to the original
odd grammar without any new entry-pair certificate. -/
theorem tail_entries_eq (form form' : Form) (xs ys xs' ys' : List Char)
    (hx : ∀ c ∈ xs, isSep c = false) (hy : ∀ c ∈ ys, isSep c = false)
    (hx' : ∀ c ∈ xs', isSep c = false) (hy' : ∀ c ∈ ys', isSep c = false)
    (h : tailL form.asEntry xs ys = tailL form'.asEntry xs' ys') :
    form.asEntry = form'.asEntry ∧ (1 ≤ form.asEntry.ar → xs = xs') ∧
      (form.asEntry.ar = 2 → ys = ys') :=
  tail_inj _ _ form.entry_ok form'.entry_ok
    (entry_compare form form' (tag_eq_of_tail form form' xs ys xs' ys' h))
    xs ys xs' ys' hx hy hx' hy' h

private theorem decimal_eq_inj (n m : Nat) (S : String)
    (h : ("," ++ toString n ++ S).toList = ("," ++ toString m ++ S).toList) : n = m :=
  decimal_suffix_inj n m S (by rw [h])

private theorem pair_mid_inj (b bp b' bp' : Bool) :
    pairMid b bp = pairMid b' bp' → b = b' ∧ bp = bp' := by
  cases b <;> cases bp <;> cases b' <;> cases bp' <;> decide

/-- Recover a symbolic decimal field and its following literal separately. -/
private theorem decimal_field_inj (n m : Nat) (S T : String)
    (h : "," ++ toString n ++ "," ++ S = "," ++ toString m ++ "," ++ T) : n = m ∧ S = T := by
  have hc := congrArg String.toList h
  simp only [String.toList_append,show ",".toList = [','] by decide,
    List.cons_append,List.nil_append] at hc
  have hcut := (List.cons.inj hc).2
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hcut
  obtain ⟨hd,_,ht⟩ := sep_inj2 _ _ _ _ ',' ',' (decimal_sep n) (decimal_sep m)
    (by decide) (by decide) hcut
  exact ⟨toString_inj (String.toList_injective hd),String.toList_injective ht⟩

/-- The scanner record retains every semantic source field, independently
of the absolute descriptor position where that source constructor appears. -/
theorem Form.entry_injective (form form' : Form) (h : form.asEntry = form'.asEntry) : form =
    form' := by
  have htag := tag_eq_of_tail form form' [] [] [] [] (by rw [h])
  cases form <;> cases form'
  all_goals simp [Form.tag] at htag
  case tail.tail key key' =>
    fin_cases key <;> fin_cases key'
    all_goals first | rfl | (exfalso; revert h; decide)
  case edge.edge n m =>
    have hn := decimal_eq_inj n m "]" (congrArg TEntry.suf h)
    subst m; rfl
  case guide.guide b b' =>
    cases b <;> cases b'
    all_goals first | rfl | (exfalso; revert h; decide)
  case reset.reset => rfl
  case ln.ln n m =>
    fin_cases n <;> fin_cases m
    all_goals first | rfl | (exfalso; revert h; decide)
  case lo.lo b b' =>
    cases b <;> cases b'
    all_goals first | rfl | (exfalso; revert h; decide)
  case bi.bi => rfl
  case cp.cp => rfl
  case branch.branch b b' =>
    cases b <;> cases b'
    all_goals first | rfl | (exfalso; revert h; decide)
  case q.q b b' =>
    cases b <;> cases b'
    all_goals first | rfl | (exfalso; revert h; decide)
  case d.d b b' =>
    cases b <;> cases b'
    all_goals first | rfl | (exfalso; revert h; decide)
  case sa.sa b b' =>
    cases b <;> cases b'
    all_goals first | rfl | (exfalso; revert h; decide)
  case np.np b bp n b' bp' m | repair.repair b bp n b' bp' m | ret.ret b bp n b' bp' m =>
    have hm := String.toList_injective (congrArg TEntry.mid h)
    obtain ⟨rfl,rfl⟩ := pair_mid_inj b bp b' bp' hm
    have hn := decimal_eq_inj n m "]]]" (congrArg TEntry.suf h)
    subst m; rfl
  case bridge.bridge b bp n out b' bp' m out' =>
    have hm := String.toList_injective (congrArg TEntry.mid h)
    obtain ⟨rfl,rfl⟩ := pair_mid_inj b bp b' bp' hm
    have hs := String.toList_injective (congrArg TEntry.suf h)
    have he : "," ++ toString n ++ "," ++ ((if out then "out" else "in") ++ "]]") =
        "," ++ toString m ++ "," ++ ((if out' then "out" else "in") ++ "]]") := by
      simpa only [Form.asEntry,twoEntry,String.append_assoc] using hs
    obtain ⟨rfl,ht⟩ := decimal_field_inj n m _ _ he
    have ho : out = out' := by
      cases out <;> cases out'
      all_goals first | rfl | (exfalso; revert ht; decide)
    subst out'; rfl
  case store.store role role' =>
    cases role <;> cases role'
    all_goals first | rfl | (exfalso; revert h; decide)

end Grammar

section NativeForm
open Tile.Construction.Select.SpellInj Tile.Construction.Labels.StringReplaceCertificate

/-- Original placeholder replacement on an odd source template, with its
lookup and name bounds produced by the actual successful scanner. -/
theorem raw_form (c : ℕ) (vs : List ℕ) (v : String) (E : TEntry) (hok : EntryOK E)
    (ht : oddTemplates[c]? = some (E.ar, E.km, E.tmpl))
    (hv : nativeSpell? true (c, vs) = some v) :
    ∃ x y, Fills E vs x y ∧ NameP E.km x ∧ NameP E.km y ∧ v = "c43-r1-BF0" ++ tailS E x y := by
  obtain ⟨har, -, -, -, hP123, hmid123, hsuf123, -, -, -, -, -, -, -, hsuf, -, -⟩ := hok
  rcases native_cases c vs E.ar E.km E.tmpl v ht hv with
    ⟨h0, rfl, rfl⟩ | ⟨h1, a, ha, rfl, rfl⟩ | ⟨h2, a, b, ha, hb, rfl, rfl⟩
  · refine ⟨"", "", Or.inl ⟨h0, rfl⟩, nameP_empty _, nameP_empty _, ?_⟩
    simp only [TEntry.tmpl, tailS, h0]
  · refine ⟨_, "", Or.inr (Or.inl ⟨h1, a, ha, rfl, rfl⟩), names_nameP _ a ha, nameP_empty _, ?_⟩
    have ht1 : E.tmpl = ("c43-r1-BF0" ++ String.ofList E.P) ++ ("{0}" ++ String.ofList E.suf) := by
      simp only [TEntry.tmpl, h1, String.append_assoc]
    rw [ht1, replace_one _ "{0}" _ _ (by decide) (pos_append_left _ (by decide))
      (hsuf (by omega)).2 (noStartIn_of_noByte' 123 h0P0 hbP0 (NoByte.append (by decide) hP123))
      (noStartIn_of_noByte' 123 h0P0 hbP0 hsuf123)]
    simp only [tailS, h1, String.append_assoc]
  · have hx := names_nameP _ a ha
    refine ⟨_, _, Or.inr (Or.inr ⟨h2, a, b, ha, hb, rfl, rfl, rfl⟩), hx, names_nameP _ b hb, ?_⟩
    have ht2 : E.tmpl = ("c43-r1-BF0" ++ String.ofList E.P) ++
        ("{0}" ++ (String.ofList E.mid ++ ("{1}" ++ String.ofList E.suf))) := by
      simp only [TEntry.tmpl, h2, String.append_assoc]
    have hB : NoStartIn (String.ofList E.mid ++ ("{1}" ++ String.ofList E.suf)) "{0}" :=
      noStartIn_append_both (noStartIn_of_noByte' 123 h0P0 hbP0 hmid123)
        (noStartIn_append' 123 h0P0 hbP0 (by decide) hsuf123)
    rw [ht2, replace_one _ "{0}" _ _ (by decide) (pos_append_left _ (by decide))
      (pos_append_right _ (pos_append_left _ (by decide)))
      (noStartIn_of_noByte' 123 h0P0 hbP0 (NoByte.append (by decide) hP123)) hB]
    rw [show ("c43-r1-BF0" ++ String.ofList E.P) ++ ((names E.km)[a] ++
        (String.ofList E.mid ++ ("{1}" ++ String.ofList E.suf))) =
        (("c43-r1-BF0" ++ String.ofList E.P) ++ ((names E.km)[a] ++ String.ofList E.mid)) ++
          ("{1}" ++ String.ofList E.suf) by simp only [String.append_assoc]]
    rw [replace_one _ "{1}" _ _ (by decide) (pos_append_left _ (pos_append_left _ (by decide)))
      (hsuf (by omega)).2
      (noStartIn_of_noByte' 123 h0P1 hbP1
        ((NoByte.append (by decide) hP123).append (hx.b123.append hmid123)))
      (noStartIn_of_noByte' 123 h0P1 hbP1 hsuf123)]
    simp only [tailS, h2, String.append_assoc]


/-- The actual side substitution, retaining both original filled names. -/
theorem spell_form (k : Fin 4) (c : ℕ) (vs : List ℕ) (v : String) (E : TEntry) (hok : EntryOK E)
    (ht : oddTemplates[c]? = some (E.ar, E.km, E.tmpl))
    (hv : nativeSpell? true (c, vs) = some v) :
    ∃ x y, Fills E vs x y ∧ NameP E.km x ∧ NameP E.km y ∧
      spell k (true, (c, vs)) = "c43-r1-" ++ (("BF" ++ toString k.val) ++ tailS E x y) := by
  obtain ⟨x, y, hf, hx, hy, rfl⟩ := raw_form c vs v E hok ht hv
  refine ⟨x, y, hf, hx, hy, ?_⟩
  obtain ⟨h0, hB, hF⟩ := tail_facts E hok x y hx hy
  show sideSpell k ((nativeSpell? true (c, vs)).getD _) = _
  rw [hv, Option.getD_some]
  exact side_tail k _ h0 hB hF


/-- Reflection for successful original odd source spellings.  The only
possible distinct classes are the original duplicate positions, with the
same numeric name values; stock provenance will exclude those aliases. -/
theorem spell_reflection (side : Fin 4) (l l' : Label)
    (hT : ∃ e, oddTemplates[l.1]? = some e) (hv : ∃ v, nativeSpell? true l = some v)
    (hT' : ∃ e, oddTemplates[l'.1]? = some e) (hv' : ∃ v, nativeSpell? true l' = some v)
    (h : spell side (true,l') = spell side (true,l)) :
    (l'.1 = l.1 ∨ (AliasClass l'.1 ∧ AliasClass l.1 ∧ aliasWrite l'.1 ≠ aliasWrite l.1)) ∧
      l'.2 = l.2 := by
  obtain ⟨c,vs⟩ := l
  obtain ⟨c',vs'⟩ := l'
  obtain ⟨e,he⟩ := hT
  obtain ⟨v,hv⟩ := hv
  obtain ⟨e',he'⟩ := hT'
  obtain ⟨v',hv'⟩ := hv'
  obtain ⟨form,hpos,hrender⟩ := Grammar.original_lookup c e he
  obtain ⟨form',hpos',hrender'⟩ := Grammar.original_lookup c' e' he'
  rw [hrender,← form.entry_render] at he
  rw [hrender',← form'.entry_render] at he'
  obtain ⟨x,y,hfills,hx,hy,hs⟩ := spell_form side c vs v form.asEntry form.entry_ok he hv
  obtain ⟨x',y',hfills',hx',hy',hs'⟩ := spell_form side c' vs' v' form'.asEntry form'.entry_ok he'
      hv'
  rw [hs,hs'] at h
  have ht : tailL form'.asEntry x'.toList y'.toList = tailL form.asEntry x.toList y.toList := by
    rw [← tailS_toList,← tailS_toList]
    have hh := congrArg String.toList h
    simp only [String.toList_append] at hh
    exact List.append_cancel_left (List.append_cancel_left hh)
  obtain ⟨hentry,hxx,hyy⟩ := Grammar.tail_entries_eq form' form _ _ _ _ hx'.sep hy'.sep hx.sep
      hy.sep ht
  have hform := Grammar.Form.entry_injective form' form hentry
  subst form'
  refine ⟨Grammar.position_unique form c' c hpos' hpos,?_⟩
  rcases hfills' with ⟨h0,rfl⟩ | ⟨h1,a',ha',rfl,rfl⟩ | ⟨h2,a',b',ha',hb',rfl,rfl,rfl⟩ <;>
    rcases hfills with ⟨h0',rfl⟩ | ⟨h1',a,ha,rfl,rfl⟩ | ⟨h2',a,b,ha,hb,rfl,rfl,rfl⟩ <;>
    first | omega | skip
  · rfl
  · rw [names_inj _ a' a ha' ha (String.toList_injective (hxx (by omega)))]
  · rw [names_inj _ a' a ha' ha (String.toList_injective (hxx (by omega))),
      names_inj _ b' b hb' hb (String.toList_injective (hyy h2))]

/-- Equal spellings of actual original stock labels have identical numeric
classes and values.  The real read-one row law discharges every alias. -/
theorem stock_spell_injective (side : Fin 4) (t t' : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (ht' : t' ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (e e' : Direction 3) (l l' : Label) (hf : t e = some l) (hf' : t' e' = some l')
    (h : spell side (true,l') = spell side (true,l)) : l' = l := by
  obtain ⟨hT,hv⟩ := stock_valid side t ht e l hf
  obtain ⟨hT',hv'⟩ := stock_valid side t' ht' e' l' hf'
  obtain ⟨hclass,hvalues⟩ := spell_reflection side l l' hT hv hT' hv' h
  rcases hclass with hc | ⟨ha',ha,hwrite⟩
  · exact Prod.ext hc hvalues
  · exact False.elim (aliases_contra side t' t ht' ht e' e l' l hf' hf ha' ha hvalues.symm hwrite)

end NativeForm

namespace Grammar

open Tile.Checker.CBPDescriptor Tile.Construction.Select.StoreSpelling

/-- Read the first literal parity field, stopping before the first name.
The original source heads put [p, or ,p, before every placeholder. -/
private def scanParity : List Char → Option Bool
  | '[' :: 'e' :: ',' :: _ => some false
  | ',' :: 'e' :: ',' :: _ => some false
  | '[' :: 'o' :: ',' :: _ => some true
  | ',' :: 'o' :: ',' :: _ => some true
  | _ :: rest => scanParity rest
  | [] => none

private def ParityPrefix (parity : Bool) (text : String) : Prop :=
  ∃ P R, text = "c43-r1-BF0" ++ P ++ R ∧ NoB P ∧
    ∀ tail, scanParity (P.toList ++ tail) = some parity

private def EvenNode {i : Nat} (descriptor : Template false i) : Prop :=
  ParityPrefix false (Template.render i descriptor).2.2

private def EvenTree : {lo n : Nat} → LocatedTree (Template false) lo n → Prop
  | _,_,.leaf _ => True
  | _,_,.node left value right => EvenTree left ∧ EvenNode value ∧ EvenTree right

private theorem even_nonStore {i : Nat} (ar : Nat) (km : Bool) (head : Head)
    (body P R : String) (hbody : body = P ++ R) (hno : NoB (head.text ++ P))
    (hpar : ∀ tail, scanParity ((head.text ++ P).toList ++ tail) = some false) :
    EvenNode (Template.nonStore (i := i) ar km head body) := by
  refine ⟨head.text ++ P,R,?_,hno,hpar⟩
  simp only [Template.render,hbody,String.append_assoc]

private theorem even_store (role : StoreRole false) : EvenNode (Template.store role) := by
  let R := "{0}," ++ bitText role.fields.2.1 ++ "," ++ bitText role.fields.2.2.1 ++
    ",e:k{1}," ++ role.fields.2.2.2 ++ "]]]"
  refine ⟨":north[north17[base,store[e,e:k",R,?_,by decide,fun tail => rfl⟩
  cases role <;> decide

open Lean Elab Tactic Meta in
/-- Propose a prefix split from one literal source constructor.  The
original rendered text, byte properties and parity are kernel checked. -/
elab "even_source_parity" : tactic => do
  let goal ← getMainGoal
  let ty := (← instantiateMVars (← goal.getType)).consumeMData
  unless ty.isAppOf ``EvenNode do throwError "expected original EvenNode"
  let desc := (← whnf ty.getAppArgs.back!).consumeMData
  let args := desc.getAppArgs
  if desc.isAppOf ``Template.store then
    let role ← Lean.PrettyPrinter.delab args.back!
    evalTactic (← `(tactic| exact even_store $role))
  else
    unless desc.isAppOf ``Template.nonStore do throwError "expected original descriptor constructor"
    let .lit (.strVal body) := args.back! | throwError "expected original literal body"
    let leadChars := body.toList.takeWhile (fun c => c != '{' && c != 'B' && c != 'F')
    let lead := String.ofList leadChars
    let rest := String.ofList (body.toList.drop leadChars.length)
    let ar ← Lean.PrettyPrinter.delab args[args.size-4]!
    let km ← Lean.PrettyPrinter.delab args[args.size-3]!
    let head ← Lean.PrettyPrinter.delab args[args.size-2]!
    let bodyStx : TSyntax `term := ⟨Syntax.mkStrLit body⟩
    let leadStx : TSyntax `term := ⟨Syntax.mkStrLit lead⟩
    let restStx : TSyntax `term := ⟨Syntax.mkStrLit rest⟩
    evalTactic (← `(tactic| exact even_nonStore $ar $km $head $bodyStx $leadStx $restStx
      (by decide) (by decide) (fun tail => by rfl)))

private theorem original_even_parity : EvenTree evenTemplatesDescTree := by
  simp only [evenTemplatesDescTree,evenTemplatesDescBlock0,evenTemplatesDescBlock1,
    evenTemplatesDescBlock2,evenTemplatesDescBlock3,evenTemplatesDescBlock4,
    evenTemplatesDescBlock5,evenTemplatesDescBlock6,evenTemplatesDescBlock7,EvenTree,
    true_and,and_true]
  repeat' apply And.intro
  all_goals even_source_parity

private theorem even_tree_lookup {lo n : Nat} (tree : LocatedTree (Template false) lo n)
    (good : EvenTree tree) {j : Nat} {value : Nat × Bool × String}
    (h : (tree.render Template.render).get? j = some value) : ParityPrefix false value.2.2 := by
  induction tree generalizing j with
  | leaf => simp [LocatedTree.render,IndexTree.T.get?] at h
  | node left descriptor right ihl ihr =>
    obtain ⟨hleft,hdescriptor,hright⟩ := good
    simp only [LocatedTree.render,IndexTree.T.get?,LocatedTree.render_size] at h
    split_ifs at h
    · exact ihl hleft h
    · dsimp only [EvenNode] at hdescriptor
      rw [Option.some.inj h] at hdescriptor
      exact hdescriptor
    · exact ihr hright h

private theorem even_template_parity (c : Nat) (value : Nat × Bool × String)
    (h : evenTemplates[c]? = some value) : ParityPrefix false value.2.2 := by
  change (evenTemplatesDescTree.render Template.render).toList.toArray[c]? = some value at h
  rw [LocatedTree.array_lookup_eq] at h
  exact even_tree_lookup evenTemplatesDescTree original_even_parity h

/-- The same parity read is fixed before arbitrary filled names in every
original odd semantic constructor. -/
private theorem odd_tail_parity (form : Form) (xs ys : List Char) :
    scanParity (Tile.Construction.Select.SpellInj.tailL form.asEntry xs ys) = some true := by
  cases form with
  | store role =>
      cases role
      all_goals
        dsimp only [Form.asEntry,twoEntry,Tile.Construction.Select.SpellInj.tailL,StoreRole.fields]
        simp only [String.toList_append]
        rfl
  | guide b =>
      cases b
      all_goals
        dsimp only [Form.asEntry,oneEntry,Tile.Construction.Select.SpellInj.tailL]
        rfl
  | _ =>
      dsimp only [Form.asEntry,oneEntry,twoEntry,Tile.Construction.Select.SpellInj.tailL]
      simp only [String.toList_append]
      rfl

end Grammar

/-- Valid original even and odd station spellings have different literal
parity fields before any names; side replacement preserves these fields. -/
theorem even_odd_spell_ne (side : Fin 4) (even odd : Label)
    (hTe : ∃ value, evenTemplates[even.1]? = some value)
    (hve : ∃ value, nativeSpell? false even = some value)
    (hTo : ∃ value, oddTemplates[odd.1]? = some value)
    (hvo : ∃ value, nativeSpell? true odd = some value) :
    spell side (false,even) ≠ spell side (true,odd) := by
  intro heq
  obtain ⟨⟨ar,km,text⟩,hte⟩ := hTe
  obtain ⟨ve,hve⟩ := hve
  obtain ⟨P,R,htext,hno,hpar⟩ := Grammar.even_template_parity even.1 _ hte
  change text = "c43-r1-BF0" ++ P ++ R at htext
  subst text
  obtain ⟨R',hspell⟩ := Tile.Construction.Select.StoreSpelling.spell_head_some false side even P R
      ar km
    (by simpa only [Bool.false_eq_true,if_false] using hte) hno ve hve
  obtain ⟨value,hto⟩ := hTo
  obtain ⟨vo,hvo⟩ := hvo
  obtain ⟨form,hpos,hrender⟩ := Grammar.original_lookup odd.1 value hto
  rw [hrender,← form.entry_render] at hto
  obtain ⟨x,y,hfills,hx,hy,hs⟩ := spell_form side odd.1 odd.2 vo form.asEntry form.entry_ok hto hvo
  have hchars := congrArg String.toList (hspell.symm.trans (heq.trans hs))
  simp only [String.toList_append,List.append_assoc] at hchars
  have htail : P.toList ++ R'.toList = Tile.Construction.Select.SpellInj.tailL form.asEntry x.toList
      y.toList := by
    rw [← Tile.Construction.Select.SpellInj.tailS_toList]
    exact List.append_cancel_left (List.append_cancel_left (List.append_cancel_left hchars))
  have hp := congrArg Grammar.scanParity htail
  rw [hpar,Grammar.odd_tail_parity] at hp
  cases hp

/-- Project exactly the original first six complete class-site slices.
These are source statements; no source state or row is instantiated. -/
private theorem original_low_source (b bp : Bool) (x : Slot)
    (hx : x ∈ BF0o.data.slots b bp) (e : Direction 3) (c : Nat) (A : List Sel)
    (hf : x.2.1.face e = some (c,A)) (hc : c ≤ 5) :
    (c = 4 ∧ (e = xp ∨ e = xm) ∧ A = [Sel.s]) ∨
      (c = 5 ∧ ((e = zm ∧ A = [Sel.s]) ∨ (e = zp ∧ A = [Sel.t]))) := by
  have hclass : x.2.1.classAt e = some c := by
    simp only [Kind.classAt,hf,Option.map_some]
  have hs := ((BF0o.data.complete_of_completeB BF0o.data_complete).slots b bp x hx e c hclass).2
  interval_cases c
  all_goals first | (change _ ∈ ([] : List Site) at hs; cases hs) | skip
  · change (b,bp,e,x.2.1,x.2.2) ∈ [_,_,_,_,_,_,_,_] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs
    all_goals simp only [Prod.mk.injEq] at hs
    all_goals obtain ⟨rfl,rfl,rfl,hkind,_⟩ := hs
    all_goals rw [hkind] at hf
    all_goals simp only [BF0o.k0,BF0o.k1,Kind.face,xm,xp,ym,yp,zm,zp] at hf
    all_goals first
      | exact Or.inl ⟨rfl,Or.inl rfl,(congrArg Prod.snd (Option.some.inj hf)).symm⟩
      | exact Or.inl ⟨rfl,Or.inr rfl,(congrArg Prod.snd (Option.some.inj hf)).symm⟩
  · change (b,bp,e,x.2.1,x.2.2) ∈ [_,_,_,_,_,_,_,_] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs
    all_goals simp only [Prod.mk.injEq] at hs
    all_goals obtain ⟨rfl,rfl,rfl,hkind,_⟩ := hs
    all_goals rw [hkind] at hf
    all_goals simp only [BF0o.k0,BF0o.k132,Kind.face,xm,xp,ym,yp,zm,zp] at hf
    all_goals apply Or.inr
    all_goals first
      | exact ⟨rfl,Or.inl ⟨rfl,(congrArg Prod.snd (Option.some.inj hf)).symm⟩⟩
      | exact ⟨rfl,Or.inr ⟨rfl,(congrArg Prod.snd (Option.some.inj hf)).symm⟩⟩

private theorem slot_low_source (side : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)
    (e : Direction 3) (c : Nat) (A : List Sel)
    (hf : x.2.1.face e = some (c,A)) (hc : c ≤ 5) :
    (c = 4 ∧ (e = xp ∨ e = xm) ∧ A = [Sel.s]) ∨
      (c = 5 ∧ ((e = zm ∧ A = [Sel.s]) ∨ (e = zp ∧ A = [Sel.t]))) := by
  have slots : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp) := hx
  rcases Tile.Construction.Select.OddElbowFaces.odd_elbow_face_source side r.b r.bp x slots e (c,A)
      hf with
    ⟨y,hy,hyf⟩ | first | second
  · have same : (Tile.Construction.Family.Select.oddData side).slots r.b r.bp =
      BF0o.data.slots r.b r.bp := by
      fin_cases side <;> rfl
    rw [same] at hy
    exact original_low_source r.b r.bp y hy e c A hyf hc
  · have eq := congrArg Prod.fst first
    cases hb : r.b <;> cases hw : r.bp
    all_goals simp only [Tile.Construction.Select.OddElbowSemantic.firstStoreRole,
      Tile.Checker.CBPDescriptor.StoreRole.classIndex,hb,hw] at eq
    all_goals omega
  · have eq := congrArg Prod.fst second
    cases hb : r.b <;> cases hw : r.bp
    all_goals simp only [Tile.Construction.Select.OddElbowFaces.secondStoreRole,
      Tile.Checker.CBPDescriptor.StoreRole.classIndex,hb,hw] at eq
    all_goals omega

/-- An actual low-class query preserves its source-only selectors through
the original elbow, at the very same arbitrary machine row. -/
theorem query_low_source (side : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)
    (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r e = some l)
        (hc : l.1 ≤ 5) :
    (l = (4,[r.s]) ∧ (e = xp ∨ e = xm)) ∨
      (l.1 = 5 ∧ ((e = zm ∧ l.2 = [r.s]) ∨ (e = zp ∧ l.2 = [r.t]))) := by
  change (x.2.1.face e).map _ = some l at hf
  obtain ⟨⟨c,A⟩,symbolic,values⟩ := Option.map_eq_some_iff.mp hf
  have ceq : c = l.1 := congrArg Prod.fst values
  have veq : A.map (evalSel (Tile.Construction.Family.Select.oddData side).elbow.keyOf r) = l.2 :=
    congrArg Prod.snd values
  rcases slot_low_source side r x hx e c A symbolic (ceq ▸ hc) with ⟨rfl,hdir,rfl⟩ | ⟨rfl,hrole⟩
  · apply Or.inl
    refine ⟨Prod.ext ceq.symm ?_,hdir⟩
    simpa only [List.map_cons,List.map_nil,evalSel] using veq.symm
  · apply Or.inr
    refine ⟨ceq.symm,?_⟩
    rcases hrole with ⟨he,rfl⟩ | ⟨he,rfl⟩
    · exact Or.inl ⟨he,by simpa only [List.map_cons,List.map_nil,evalSel] using veq.symm⟩
    · exact Or.inr ⟨he,by simpa only [List.map_cons,List.map_nil,evalSel] using veq.symm⟩

/-- A singleton filter retains only its head occurrence, not a second
occurrence with equal value.  The actual source ordinal is preserved. -/
private theorem singleton_filter_index {α : Type} (p : α → Bool) (a x : α) (rest : List α)
    (j : Nat) (ha : p a = true) (hfilter : (a :: rest).filter p = [a])
    (hx : (a :: rest)[j]? = some x) (hpx : p x = true) : j = 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    have hnil : rest.filter p = [] := by
      simpa only [List.filter_cons,ha,if_true,List.cons.injEq,true_and] using hfilter
    have hm : x ∈ rest := List.mem_of_getElem? hx
    have hf := List.mem_filter.mpr ⟨hm,hpx⟩
    rw [hnil] at hf
    cases hf

/-- The excluded launch direction really has ordinal zero in the
original list; a kind equality is not substituted for an index proof. -/
private theorem class_five_zm_index (side : Fin 4) (r : Row) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r zm =
        some (5,r.s :: [])) : j = 0 := by
  change (x.2.1.face zm).map _ = some (5,[r.s]) at hf
  obtain ⟨⟨c,A⟩,hs,he⟩ := Option.map_eq_some_iff.mp hf
  have hc : c = 5 := congrArg Prod.fst he
  subst c
  have hp : Tile.Construction.Odd.AlignSourceInverse.separatedZmB x.2.1 = false := by
    simp only [Tile.Construction.Odd.AlignSourceInverse.separatedZmB,hs,
        Tile.Construction.Odd.AlignSourceInverse.odd_template_five]
    rfl
  let a : Slot := (pos (-1) 1 1,(Tile.Construction.Family.Select.oddData side).luKind,Mode.plain)
  have hshape : (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp =
      a :: ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp).tail := by
    rw [Tile.Construction.Odd.AlignSourceInverse.odd_slots_same]
    fin_cases side <;> cases r.b <;> cases r.bp <;> rfl
  have hfilter := Tile.Construction.Odd.AlignSourceInverse.odd_launch_source_filter side r.b r.bp
  rw [hshape] at hx hfilter
  have hlu : a.2.1.face zm = some (5,[Sel.s]) := by fin_cases side <;> rfl
  have hpa : Bool.not (Tile.Construction.Odd.AlignSourceInverse.separatedZmB a.2.1) = true := by
    simp only [Tile.Construction.Odd.AlignSourceInverse.separatedZmB,hlu,
        Tile.Construction.Odd.AlignSourceInverse.odd_template_five]
    rfl
  exact singleton_filter_index (fun (y : Slot) => Bool.not
      (Tile.Construction.Odd.AlignSourceInverse.separatedZmB y.2.1))
    a x _ j hpa hfilter hx (by simp only [hp,Bool.not_false])

/-- A permitted original class-five query is the fork's +z field at the
same actual target state.  The sole -z alternative is excluded internally. -/
theorem query_five (side : Fin 4) (r : Row) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (hc : l.1 = 5) (hnot : ¬(j = 0 ∧ d = zm)) : d = zp ∧ l = (5,[r.t]) := by
  rcases query_low_source side r x (List.mem_of_getElem? hx) d l hf (by omega) with hl | ⟨_,hrole⟩
  · have : l.1 = 4 := congrArg Prod.fst hl.1
    omega
  · rcases hrole with ⟨rfl,hvals⟩ | ⟨he,hvals⟩
    · have hl : l = (5,[r.s]) := Prod.ext hc hvals
      rw [hl] at hf
      exact (hnot ⟨class_five_zm_index side r j x hx hf,rfl⟩).elim
    · exact ⟨he,Prod.ext hc hvals⟩

namespace Grammar

open Tile.Construction.Select.SpellInj

/-- The head and parity are fixed on the source prefix even when an
arbitrary additional frame suffix is appended to the eventual label. -/
private theorem prefix_features (form : Form) (tail : List Char) :
    headTag (form.asEntry.P ++ tail) = form.tag ∧
      scanParity (form.asEntry.P ++ tail) = some true := by
  cases form with
  | store role =>
      cases role
      all_goals
        dsimp only [Form.asEntry,twoEntry,Tile.Checker.CBPDescriptor.StoreRole.fields]
        try simp only [String.toList_append]
        constructor <;> rfl
  | guide b =>
      cases b
      all_goals
        dsimp only [Form.asEntry,oneEntry]
        constructor <;> rfl
  | _ =>
      dsimp only [Form.asEntry,oneEntry,twoEntry]
      try simp only [String.toList_append]
      constructor <;> rfl

private theorem tail_features (form : Form) (xs ys suffix : List Char) :
    headTag (tailL form.asEntry xs ys ++ suffix) = form.tag ∧
      scanParity (tailL form.asEntry xs ys ++ suffix) = some true := by
  obtain ⟨R,hR⟩ := tailL_pre form.asEntry xs ys
  simpa only [hR,List.append_assoc] using prefix_features form (R ++ suffix)

/-- Of the original six foreign tails, only the odd northl heads can
match an original odd source constructor, regardless of frame suffixes. -/
private theorem foreign_shape (form : Form) (xs ys suffix suffix' : List Char)
    (T : String) (hT : T ∈ Tile.Construction.Labels.BFNamespaceCensus.bfTails)
    (h : tailL form.asEntry xs ys ++ suffix = T.toList ++ suffix') :
    (form.tag = 4 ∧ T = ":north[north17[base,ln[o,o:kH.out,0]]]") ∨
      (form.tag = 5 ∧ (T = ":north[north17[base,lo[o,o:kH.sel,3]]]" ∨
        T = ":north[north17[base,lo[o,o:kH.out,3]]]")) := by
  obtain ⟨hhead,hpar⟩ := tail_features form xs ys suffix
  have hh := congrArg headTag h
  have hp := congrArg scanParity h
  rw [hhead] at hh
  rw [hpar] at hp
  rcases Tile.Construction.Orientation.CertSelNativeProved.bfTails_cases T hT with
      rfl | rfl | rfl | rfl | rfl | rfl
  · change some true = some false at hp; cases hp
  · exact Or.inr ⟨hh,Or.inl rfl⟩
  · change some true = some false at hp; cases hp
  · exact Or.inr ⟨hh,Or.inr rfl⟩
  · change some true = some false at hp; cases hp
  · exact Or.inl ⟨hh,rfl⟩

/-- Generic station-name delimiter reflection, with both frame suffixes
kept arbitrary. Only the fixed digit after the name is compared. -/
private theorem north_digit (P nm : String) (D E : Char) (xs suffix suffix' : List Char)
    (hnm : ',' ∉ nm.toList) (hxs : ∀ c ∈ xs, isSep c = false)
    (h : (P.toList ++ (xs ++ (Tile.Construction.Orientation.CertSelNativeProved.fld D).toList)) ++
        suffix =
      (P ++ (nm ++ Tile.Construction.Orientation.CertSelNativeProved.fld E)).toList ++ suffix') :
          D = E := by
  have hs : ',' ∉ (String.ofList xs).toList := by
    intro hm
    rw [String.toList_ofList] at hm
    have impossible := hxs ',' hm
    cases impossible
  apply (Tile.Construction.Orientation.CertSelNativeProved.field_eq (P := P) (nm := nm)
      (st := String.ofList xs)
    (D := D) (E := E) (suf := suffix) (suf' := suffix') hnm hs _).2
  simpa only [String.toList_append,String.toList_ofList,List.append_assoc] using h

/-- An original odd lo3 launch fixes the source class for any comma-free
name, including the actual ALIGN/PACE names outside the foreign-tail list. -/
private theorem lo_launch_class (f : Form) (c : Nat) (hpos : f.Pos c)
    (xs ys suffix suffix' : List Char) (hxs : ∀ a ∈ xs, isSep a = false)
    (nm : String) (hnm : ',' ∉ nm.toList)
    (heq : tailL f.asEntry xs ys ++ suffix =
      (":north[north17[base,lo[o,o:k" ++
          (nm ++ Tile.Construction.Orientation.CertSelNativeProved.fld '3')).toList ++ suffix') :
          c = 5 := by
  have htag := congrArg headTag heq
  rw [(tail_features f xs ys suffix).1] at htag
  have hhead : headTag ((":north[north17[base,lo[o,o:k" ++
      (nm ++ Tile.Construction.Orientation.CertSelNativeProved.fld '3')).toList ++ suffix') =
          5 := by
    simp only [String.toList_append,List.append_assoc]
    rfl
  rw [hhead] at htag
  cases f <;> simp [Form.tag] at htag
  rename_i zero
  cases zero
  · exact hpos
  · exfalso
    apply (show ('0' : Char) ≠ '3' by decide)
    apply north_digit ":north[north17[base,lo[o,o:k" nm '0' '3' xs suffix suffix' hnm hxs
    exact heq

/-- Full original foreign-tail classification at the actual positioned
node: class4 reader-start or class5 fork launch, with no state restriction. -/
theorem foreign_classes (form : Form) (c : Nat) (hc : form.Pos c)
    (xs ys suffix suffix' : List Char) (hxs : ∀ a ∈ xs, isSep a = false)
    (T : String) (hT : T ∈ Tile.Construction.Labels.BFNamespaceCensus.bfTails)
    (h : tailL form.asEntry xs ys ++ suffix = T.toList ++ suffix') :
    (c = 4 ∧ T = ":north[north17[base,ln[o,o:kH.out,0]]]") ∨
      (c = 5 ∧ (T = ":north[north17[base,lo[o,o:kH.sel,3]]]" ∨
        T = ":north[north17[base,lo[o,o:kH.out,3]]]")) := by
  rcases foreign_shape form xs ys suffix suffix' T hT h with ⟨htag,rfl⟩ | ⟨htag,hT⟩
  · cases form <;> simp [Form.tag] at htag
    rename_i n
    fin_cases n
    · exact Or.inl ⟨hc,rfl⟩
    · exfalso
      apply (show ('1' : Char) ≠ '0' by decide)
      apply north_digit ":north[north17[base,ln[o,o:k" "H.out" '1' '0' xs suffix suffix' (by decide)
          hxs
      exact h
  · apply Or.inr
    refine ⟨?_,hT⟩
    rcases hT with rfl | rfl
    · exact lo_launch_class form c hc xs ys suffix suffix' hxs "H.sel" (by decide) h
    · exact lo_launch_class form c hc xs ys suffix suffix' hxs "H.out" (by decide) h

end Grammar

private theorem side_digit_length (side : Fin 4) :
    (toString side.val).toList.length = 1 := by
  fin_cases side <;> rfl

/-- Cancel the two actual one-digit namespace prefixes while preserving
both independent frame suffixes and the complete remaining source tail. -/
private theorem framed_tail_eq (side owner frame frame' : Fin 4) (spelling tail T : String)
    (hs : spelling = "c43-r1-" ++ ("BF" ++ toString side.val) ++ tail)
    (h : Tile.Construction.Frames.Frozen.label frame spelling =
      "c43-r1-BF" ++ toString owner.val ++ T ++ Tile.Construction.Frames.Frozen.suffix frame') :
    tail.toList ++ (Tile.Construction.Frames.Frozen.suffix frame).toList =
      T.toList ++ (Tile.Construction.Frames.Frozen.suffix frame').toList := by
  have hh := congrArg String.toList h
  simp only [Tile.Construction.Frames.Frozen.label,hs,String.toList_append,List.append_assoc] at hh
  have hfull : ("c43-r1-" ++ ("BF" ++ toString side.val)).toList ++
      (tail.toList ++ (Tile.Construction.Frames.Frozen.suffix frame).toList) =
      ("c43-r1-BF" ++ toString owner.val).toList ++
      (T.toList ++ (Tile.Construction.Frames.Frozen.suffix frame').toList) := by
    simpa only [String.toList_append,List.append_assoc] using hh
  have hlen : ("c43-r1-" ++ ("BF" ++ toString side.val)).toList.length =
      ("c43-r1-BF" ++ toString owner.val).toList.length := by
    simp only [String.toList_append,List.length_append,side_digit_length]
    rfl
  exact (List.append_inj hfull hlen).2

/-- The whole original query, rather than an assumed receiving role,
classifies every possible foreign BF-tail match and retains its direction. -/
private theorem foreign_query_direction (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (hnot : ¬(j = 0 ∧ d = zm)) (owner frame : Fin 4) (T : String)
    (hT : T ∈ Tile.Construction.Labels.BFNamespaceCensus.bfTails)
    (heq : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side) (spell side (true,l)) =
      "c43-r1-BF" ++ toString owner.val ++ T ++ Tile.Construction.Frames.Frozen.suffix frame) :
    (l.1 = 4 ∧ (d = xp ∨ d = xm) ∧ T = ":north[north17[base,ln[o,o:kH.out,0]]]") ∨
      (l.1 = 5 ∧ d = zp ∧ (T = ":north[north17[base,lo[o,o:kH.sel,3]]]" ∨
        T = ":north[north17[base,lo[o,o:kH.out,3]]]")) := by
  obtain ⟨⟨value,ht⟩,v,hv⟩ := query_valid side r hr j x hx d l hf
  obtain ⟨form,hpos,hrender⟩ := Grammar.original_lookup l.1 value ht
  rw [hrender,← form.entry_render] at ht
  obtain ⟨a,b,hfills,ha,hb,hs⟩ := spell_form side l.1 l.2 v form.asEntry form.entry_ok ht hv
  have he := framed_tail_eq side owner (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) frame
    (spell side (true,l)) (Tile.Construction.Select.SpellInj.tailS form.asEntry a b) T
    (by simpa only [String.append_assoc] using hs) heq
  rw [Tile.Construction.Select.SpellInj.tailS_toList] at he
  rcases Grammar.foreign_classes form l.1 hpos a.toList b.toList _ _ ha.sep T hT he with
    ⟨hc,hT⟩ | ⟨hc,hT⟩
  · rcases query_low_source side r x (List.mem_of_getElem? hx) d l hf (by omega) with ⟨hl,hdir⟩ | ⟨h5,_⟩
    · exact Or.inl ⟨hc,hdir,hT⟩
    · omega
  · exact Or.inr ⟨hc,(query_five side r j x hx d l hf hc hnot).1,hT⟩

/-- Original query directions remain distinct from +z after the actual
quarter turn and opposite map; no receiving-input convention is assumed. -/
private theorem foreign_receiver_ne_zp (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (hnot : ¬(j = 0 ∧ d = zm))
    (hforeign : Tile.Construction.Labels.BFNamespaceCensus.ForeignBF
        (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (spell side (true,l)))) :
    (Tile.Construction.Labels.SelExhaustion.σk side d).opposite ≠ zp := by
  obtain ⟨owner,frame,T,hT,heq,_⟩ := hforeign
  rcases foreign_query_direction side r hr j x hx d l hf hnot owner frame T hT heq with
    ⟨_,hdir,_⟩ | ⟨_,rfl,_⟩
  · rcases hdir with rfl | rfl
    all_goals fin_cases side <;> decide
  · fin_cases side <;> decide


/-- Every actual query retains its original side namespace after framing. -/
private theorem query_digit (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l) :
    Tile.Construction.Labels.SelExhaustion.DigitBF side
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (spell side (true,l))) := by
  obtain ⟨⟨entry,ht⟩,v,hv⟩ := query_valid side r hr j x hx d l hf
  obtain ⟨rest,he⟩ := spell_bf_of_some true side l entry ht v hv
  have hd : Tile.Construction.Labels.SelExhaustion.DigitBF side (spell side (true,l)) := ⟨rest,he⟩
  exact hd.append _

private theorem fan_launch_tail (p : Tile.Construction.Passes.Fan.Core.Parity) :
    ∃ T ∈ Tile.Construction.Labels.BFNamespaceCensus.bfTails,
      T ≠ ":north[north17[base,ln[o,o:kH.out,0]]]" ∧
      Tile.Construction.Passes.Fan.Spelling.spell (.bfLaunch p) = "c43-r1-" ++ ("BF0" ++ T) := by
  cases p
  · exact ⟨":north[north17[base,lo[e,e:kH.out,3]]]", by decide, by decide, rfl⟩
  · exact ⟨":north[north17[base,lo[o,o:kH.out,3]]]", by decide, by decide, rfl⟩

/-- Installed foreign families cannot receive this original positioned query.
The gate direction and FAN-owned source facts refer to actual physical faces. -/
private theorem foreign_family_excluded (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (hnot : ¬(j = 0 ∧ d = zm))
    (fam : Tile.Construction.Labels.Inventory.Fam) (hcbp : ∀ k, fam ≠ .cbp k)
    (i : (Tile.Construction.Labels.Inventory.r5Inventory.family fam).Index)
    (h : (Tile.Construction.Labels.Inventory.r5Inventory.family fam).gen i
        (Tile.Construction.Labels.SelExhaustion.σk side d).opposite =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (spell side (true,l)))) : False := by
  have hb := (query_digit side r hr j x hx d l hf).BFNs
  have hport : (Tile.Construction.Labels.SelExhaustion.σk side d).opposite = zp →
      Tile.Construction.Labels.BFNamespaceCensus.ForeignBF
          (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side) (spell side (true,l))) → False := by
    intro hz hforeign
    exact foreign_receiver_ne_zp side r hr j x hx d l hf hnot hforeign hz
  cases fam with
  | cbp k => exact hcbp k rfl
  | bgate k =>
    exact hport (Tile.Construction.Labels.BFNamespaceCensus.bgate_dir k i _ _ h hb)
      (Tile.Construction.Labels.BFNamespaceCensus.bgate_census k i _ _ h hb)
  | bgateSide fs outer =>
    rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound fs outer i _ _ h with
      ⟨-,hl'⟩ | ⟨hne,-⟩
    · have hsplit : "c43-r1-ret[D,gate]#side" = "c43-r1-r" ++ "et[D,gate]#side" := by decide
      have hl'' :
          Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (spell side (true,l)) =
          "c43-r1-r" ++ ("et[D,gate]#side" ++ toString fs.val ++
              Tile.Construction.Frames.Frozen.suffix outer) := by
        rw [hl']
        unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
            Tile.Construction.Frames.Frozen.label
        rw [hsplit]
        simp only [String.append_assoc]
      rw [hl''] at hb
      exact absurd hb (((Tile.Construction.Labels.BFNamespaceCensus.Stem.lit (by decide)).append
          _).not_BFNs)
    · exact hport (Tile.Construction.Labels.BFNamespaceCensus.bgateSide_dir fs outer i _ _ h hne hb)
        (Tile.Construction.Labels.BFNamespaceCensus.bgateSide_census fs outer i _ _ h hb)
  | originGate k =>
    have hforeign := Tile.Construction.Labels.BFNamespaceCensus.originGate_census k i _ _ h hb
    change (Tile.Construction.Family.OriginE.gate k).gen i _ = some _ at h
    have hmem : (Tile.Construction.Family.OriginE.gate k).gen i ∈
        (Tile.Construction.Family.OriginE.gate k).stock :=
      Tile.Construction.Family.Family.gen_mem_stock _ i
    have heq : (Tile.Construction.Family.OriginE.gate k).gen i =
        Tile.Construction.Family.OriginE.gateTile k := by
      simp only [Tile.Construction.Family.OriginE.gate,Tile.Construction.Family.Family.stock_ofList,
          List.mem_toFinset,List.mem_singleton] at hmem
      exact hmem
    rw [heq] at h
    exact hport (Tile.Construction.Labels.BFNamespaceCensus.originGate_dir k _ _ h hb) hforeign
  | fan fs =>
    change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Fan.String.outerFrame fs)
        ((Tile.Construction.Passes.Fan.String.sourceFamily fs).gen i) _ = some _ at h
    rw [Tile.Construction.Frames.Frozen.tile_apply] at h
    obtain ⟨s,hs,hl'⟩ := Option.map_eq_some_iff.mp h
    change (Tile.Construction.Passes.Fan.String.ownFamily.gen i _).map
        (Tile.Construction.Passes.Fan.String.labelName fs) = some s at hs
    obtain ⟨g,hg,hgs⟩ := Option.map_eq_some_iff.mp hs
    subst hgs
    rcases Tile.Construction.Orientation.CertSelNativeProved.fan_g_cases g with
        ⟨p,rfl⟩ | ⟨p,rfl⟩ | hpre
    · obtain ⟨T,hTm,hTne,hTe⟩ := fan_launch_tail p
      have hL :
          Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (spell side (true,l)) =
          "c43-r1-BF" ++ toString fs.val ++ T ++ Tile.Construction.Frames.Frozen.suffix
              (Tile.Construction.Passes.Fan.String.outerFrame fs) := by
        rw [← hl']
        unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Passes.Fan.String.labelName
        rw [hTe,Tile.Construction.Labels.BFNamespaceCensus.fan_side_bf fs T hTm]
      rcases foreign_query_direction side r hr j x hx d l hf hnot fs _ T hTm hL with
        ⟨-, -,hln⟩ | ⟨-,hd,-⟩
      · exact hTne hln
      · subst d
        have hphys : (Tile.Construction.Labels.SelExhaustion.σk side zp).opposite = zm := by
            fin_cases side <;> rfl
        have hinv : (Tile.Construction.Family.FrameAction.dirPerm
            (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Fan.String.outerFrame
            fs).val)).symm zm = zm := by
          fin_cases fs <;> rfl
        rw [hphys,hinv] at hg
        have hmem : Tile.Construction.Passes.Fan.String.ownFamily.gen i ∈
            (Tile.Construction.Passes.Fan.Station.stationFamily.union
                Tile.Construction.Passes.Fan.StructuralRouteRoles.routeRoleFamily).stock :=
          Tile.Construction.Family.Family.gen_mem_stock
              Tile.Construction.Passes.Fan.String.ownFamily i
        rw [Tile.Construction.Family.Family.stock_union] at hmem
        rcases Finset.mem_union.mp hmem with hstation | hroute
        · exact Tile.Construction.Passes.Fan.StructuralLaunchStation.stationFamily_noLaunch p _
            hstation hg
        · exact Tile.Construction.Passes.Fan.StructuralRouteRoles.routeRoleFamily_noLaunch_zm p _
            hroute hg
    · exact Tile.Construction.Orientation.CertSelNativeProved.own_noReader i _ p hg
    · rw [← hl'] at hb
      unfold Tile.Construction.Passes.Fan.String.labelName at hb
      exact absurd hb (((Tile.Construction.Labels.BFNamespaceCensus.fan_fan0_stem fs _ hpre).label
          _).not_BFNs)
  | cdprime j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.cdprime_faceB j).noBF
      i _ _ h)
  | drp j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.drp_faceB j).noBF i _ _ h)
  | f j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.f_faceB j).noBF i _ _ h)
  | fup side => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.fup_faceB side).noBF i
      _ _ h)
  | leg j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.leg_faceB j).noBF i _ _ h)
  | originProbeRace j =>
    exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.originProbeRace_faceB j).noBF i _ _
        h)
  | originRetCd j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.originRetCd_faceB
      j).noBF i _ _ h)
  | originSeal j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.originSeal_faceB
      j).noBF i _ _ h)
  | q6d j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.q6d_faceB j).noBF i _ _ h)
  | q6eStitch j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.q6eStitch_faceB
      j).noBF i _ _ h)
  | q6e j =>
    exact absurd hb
      (Tile.Construction.Labels.BFNamespaceCensus.q6e_noBF
          Tile.Construction.Family.CodebookPremisesProved.q6eCodebookBF j i _ _ h)
  | race55 j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.race55_faceB j).noBF i
      _ _ h)
  | ret j =>
    exact absurd hb
      ((Tile.Construction.Labels.BFNamespaceCensus.ret_faceB
          Tile.Construction.Family.CodebookPremisesProved.retCodebookBF j).noBF i _ _ h)
  | retSide side j =>
    exact absurd hb
      ((Tile.Construction.Labels.BFNamespaceCensus.retSide_faceB
          Tile.Construction.Family.CodebookPremisesProved.retCodebookBF side j).noBF
        i _ _ h)
  | seed => exact absurd hb (Tile.Construction.Labels.BFNamespaceCensus.seed_faceB.noBF i _ _ h)
  | z10b j => exact absurd hb ((Tile.Construction.Labels.BFNamespaceCensus.z10b_faceB j).noBF i _ _
      h)



/-- Whole installed stock ownership for every original permitted odd slot
query.  The candidate tile is retained unchanged through all inventories. -/
theorem star_owning (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (hnot : ¬(j = 0 ∧ d = zm)) (u : TileType 3 (GluePort String))
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hface : u (Tile.Construction.Labels.SelExhaustion.σk side d).opposite =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (spell side (true,l)))) :
    u ∈ (Tile.Construction.Family.Select.physicalFamily side).stock := by
  have hd := query_digit side r hr j x hx d l hf
  have hb := hd.BFNs
  have member : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (spell side (true,l)))) :=
    Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu,hface⟩
  have old := Tile.Construction.Tower.StarTransfer.bfns_star_fibre_subset_seam _ _ hb member
  have fibre := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
    (some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side) (spell side (true,l))))
    (fun k p _ h => Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF k p
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (spell side (true,l))) h hb)
    (fun k p _ h => Tile.Construction.FrameZero.ApexSeamRepair.seamFork_face_not_BF k p
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (spell side (true,l))) h hb)
  rw [fibre] at old
  obtain ⟨hstock,hface⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp old
  obtain ⟨fam,hfam⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hstock
  obtain ⟨i,hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hfam
  by_cases hcbp : ∃ k : Fin 4, fam = .cbp k
  · obtain ⟨k,rfl⟩ := hcbp
    have hclass := Tile.Construction.Labels.SelExhaustion.cbp_face_class
      Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced k i _ _
      (by simpa only [hi] using hface)
    rcases hclass with hd' | hs
    · have hk := Tile.Construction.Labels.SelExhaustion.DigitBF.inj hd' hd
      subst k
      simpa only [Tile.Construction.Labels.Inventory.r5Inventory,
          Tile.Construction.Labels.Inventory.PartialCatalog.finalInventory,
        Tile.Construction.Labels.Inventory.PartialCatalog.family,
            Tile.Construction.Labels.Inventory.partialCatalog,Option.get] using hfam
    · exact (hs.not_BFNs hb).elim
  · exact (foreign_family_excluded side r hr j x hx d l hf hnot fam
      (fun k hk => hcbp ⟨k,hk⟩) i (by simpa only [hi] using hface)).elim


namespace Grammar

open Tile.Construction.Select.SpellInj

private def keyedTail (parity : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port) : String :=
  ":" ++ Tile.Construction.Family.SelectKeyedRoute.stem parity p ++ "#" ++
    Tile.Construction.Family.SelectKeyedRoute.keyName key

private def resetStart : List Char → Bool
  | ':' :: 'r' :: 'e' :: 's' :: 'e' :: 't' :: '-' :: 's' :: _ => true
  | _ => false

/-- The original keyed grammar contains tail edges, other edges and reset
ports, with no reset-start constructor. Path ordinals remain symbolic. -/
private theorem keyedTail_tags (parity : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    headTag (keyedTail parity key p).toList = 0 ∨
      headTag (keyedTail parity key p).toList = 3 ∨
      headTag (keyedTail parity key p).toList = 17 := by
  cases p <;> dsimp only [keyedTail,Tile.Construction.Family.SelectKeyedRoute.stem]
  all_goals simp only [String.toList_append,List.append_assoc]
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private theorem keyedTail_not_resetStart (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    resetStart (keyedTail parity key p).toList = false := by
  cases p <;> dsimp only [keyedTail,Tile.Construction.Family.SelectKeyedRoute.stem]
  all_goals simp only [String.toList_append,List.append_assoc]
  all_goals rfl

/-- Ordinary keyed-return ports cannot spell a positioned station class
at least four; the only tail templates are the four original extras. -/
private theorem keyedTail_ne (form : Form) (c : Nat) (hpos : form.Pos c) (hge : 4 ≤ c)
    (xs ys : List Char) (parity : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    tailL form.asEntry xs ys ≠ (keyedTail parity key p).toList := by
  intro heq
  have htag := congrArg headTag heq
  rw [headTag_tail] at htag
  rcases keyedTail_tags parity key p with ht | ht | ht
  · rw [ht] at htag
    cases form <;> simp [Form.tag] at htag
    rename_i key'
    change c = key'.val at hpos
    have hb := key'.isLt
    omega
  · rw [ht] at htag
    cases form <;> simp [Form.tag] at htag
    have he := congrArg resetStart heq
    have hs : resetStart (tailL Form.reset.asEntry xs ys) = true := rfl
    rw [hs,keyedTail_not_resetStart] at he
    cases he
  · rw [ht] at htag
    cases form <;> simp [Form.tag] at htag

private theorem keyed_spell_tail (side : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (p : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hne : p ≠ .launch) :
    Tile.Construction.Family.SelectKeyedRoute.spell side parity key p =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++ keyedTail parity key p) := by
  cases p <;> try exact (hne rfl).elim
  all_goals
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,keyedTail,
      Tile.Construction.Seed.RootedNative.str_toString,String.append_assoc]
    rfl

end Grammar

private theorem query_class_ge (side : Fin 4) (r : Row) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l) : 4 ≤
        l.1 := by
  by_contra hge
  rcases query_low_source side r x (List.mem_of_getElem? hx) d l hf (by omega) with
    ⟨hl,-⟩ | ⟨hc,-⟩
  · have hc := congrArg Prod.fst hl
    omega
  · omega

/-- The complete actual source query excludes every nonlaunch keyed port,
including its arbitrary key and original symbolic route index. -/
private theorem query_keyed_nonlaunch_ne (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (parity : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port) (hne : p ≠ .launch) :
    Tile.Construction.Family.SelectKeyedRoute.spell side parity key p ≠ spell side (true,l) := by
  intro heq
  obtain ⟨⟨value,ht⟩,v,hv⟩ := query_valid side r hr j x hx d l hf
  obtain ⟨form,hpos,hrender⟩ := Grammar.original_lookup l.1 value ht
  rw [hrender,← form.entry_render] at ht
  obtain ⟨a,b,-,ha,hb,hs⟩ := spell_form side l.1 l.2 v form.asEntry form.entry_ok ht hv
  rw [Grammar.keyed_spell_tail side parity key p hne,hs] at heq
  have hh := congrArg String.toList heq
  simp only [String.toList_append] at hh
  have ht := (List.append_cancel_left (List.append_cancel_left hh)).symm
  rw [Tile.Construction.Select.SpellInj.tailS_toList] at ht
  exact Grammar.keyedTail_ne form l.1 hpos (query_class_ge side r j x hx d l hf)
    a.toList b.toList parity key p ht

/-- A full original odd numeric tile lies in the installed physical family. -/
private theorem odd_render_owning (side : Fin 4) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock) :
    Tile.Construction.Native.SelectClassifier.renderSelect side true v ∈
        (Tile.Construction.Family.Select.physicalFamily side).stock := by
  have htag : GlueLift.liftTile (fun l => (true,l)) v ∈
      (Tile.Construction.Passes.Cbp.Elbow.cbp side).stock := by
    rw [Tile.Construction.Family.Select.cbp_data,Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
  rw [Tile.Construction.Family.Select.stock_physicalFamily]
  refine Finset.mem_image.mpr ⟨GlueLift.liftTile (spell side)
    (GlueLift.liftTile (fun l => (true,l)) v),?_,?_⟩
  · change _ ∈ ((Tile.Construction.Family.Select.stationStringFamily side).union
      (Tile.Construction.Family.SelectKeyedRoute.stringFamily side)).stock
    rw [Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    rw [Tile.Construction.Family.Select.stationStringFamily,
        Tile.Construction.Family.Family.stock_lift]
    exact Finset.mem_image.mpr ⟨_,htag,rfl⟩
  · rw [Tile.Construction.Labels.SelExhaustion.liftTile_comp]
    rfl


/-- Both original deletions preserve this same full odd receiver. -/
private theorem odd_receiver_survives (side : Fin 4) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock) (d : Direction 3)
        (l : Label)
    (hf : v d.opposite = some l) :
    Tile.Construction.Native.SelectClassifier.renderSelect side true v ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hown := odd_render_owning side v hv
  obtain ⟨⟨entry,ht⟩,w,hw⟩ := stock_valid side v hv d.opposite l hf
  obtain ⟨rest,he⟩ := spell_bf_of_some true side l entry ht w hw
  have hd : Tile.Construction.Labels.SelExhaustion.DigitBF side (spell side (true,l)) := ⟨rest,he⟩
  have hb := (hd.append (Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side))).BFNs
  have hface : Tile.Construction.Native.SelectClassifier.renderSelect side true v
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (spell side (true,l))) := by
    rw [Tile.Construction.Select.Fibres.render_face_opp,hf]
    rfl
  have member : Tile.Construction.Native.SelectClassifier.renderSelect side true v ∈
      Tile.Construction.Labels.Inventory.r5Inventory.fibre
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (spell side (true,l)))) :=
    Tile.Construction.Family.Inventory.mem_fibre.mpr
        ⟨Tile.Construction.Family.Inventory.mem_stock.mpr ⟨.cbp side,hown⟩,hface⟩
  have fibre := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
    (some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side) (spell side (true,l))))
    (fun k p _ h => Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF k p
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (spell side (true,l))) h hb)
    (fun k p _ h => Tile.Construction.FrameZero.ApexSeamRepair.seamFork_face_not_BF k p
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (spell side (true,l))) h hb)
  rw [← fibre] at member
  exact Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _
      (Tile.Construction.Family.Inventory.mem_fibre.mp member).1
    (Tile.Construction.Orientation.SelectHeader.cbp_not_E side _ hown)

/-- Actual keyed launch direction, not an assumed input convention,
excludes both BF launches; the other two launches have a different namespace. -/
private theorem query_keyed_launch_ne (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (hnot : ¬(j = 0 ∧ d = zm)) (parity : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (hport : Tile.Construction.Family.SelectKeyedRoute.PortFace d.opposite .launch) :
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity key ≠
        spell side (true,l) := by
  intro heq
  obtain ⟨⟨value,ht⟩,v,hv⟩ := query_valid side r hr j x hx d l hf
  obtain ⟨form,hpos,hrender⟩ := Grammar.original_lookup l.1 value ht
  rw [hrender,← form.entry_render] at ht
  obtain ⟨a,b,-,ha,hb,hs⟩ := spell_form side l.1 l.2 v form.asEntry form.entry_ok ht hv
  have cut (T : String) (hT : Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity
      key =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++ T)) :
      Tile.Construction.Select.SpellInj.tailL form.asEntry a.toList b.toList = T.toList := by
    have hh := congrArg String.toList (hs.symm.trans (heq.symm.trans hT))
    simp only [String.toList_append] at hh
    rw [← Tile.Construction.Select.SpellInj.tailS_toList]
    exact List.append_cancel_left (List.append_cancel_left hh)
  have hB : (spell side (true,l)).toList[7]? = some 'B' := by
    obtain ⟨rest,hrest⟩ := spell_bf_of_some true side l _ ht v hv
    rw [hrest]
    simp only [String.toList_append,List.append_assoc]
    rw [List.getElem?_append_left (by decide : 7 < ("c43-r1-BF" : String).toList.length)]
    rfl
  cases key with
  | align =>
    cases parity with
    | false =>
      have he := cut (":north[north17[base,lo[o,o:k" ++ ("H.al" ++
          Tile.Construction.Orientation.CertSelNativeProved.fld '3')) (by
        simp only [Tile.Construction.Family.SelectKeyedRoute.launchSpell,
            Tile.Construction.Family.SelectKeyedRoute.parityName,
          Bool.not_false,Tile.Construction.Seed.RootedNative.str_toString,String.append_assoc]
        rfl)
      have hc := Grammar.lo_launch_class form l.1 hpos a.toList b.toList [] [] ha.sep
        "H.al" (by decide) (by simpa only [List.append_nil] using he)
      rcases query_five side r j x hx d l hf hc hnot with ⟨rfl,-⟩
      exact (show zp.opposite ≠ zp by decide) hport
    | true =>
      have he := cut ":north[north17[base,lo[e,e:kH.al,3]]]" (by
        simp only [Tile.Construction.Family.SelectKeyedRoute.launchSpell,
            Tile.Construction.Family.SelectKeyedRoute.parityName,
          Bool.not_true,Tile.Construction.Seed.RootedNative.str_toString,String.append_assoc]
        rfl)
      have hp := congrArg Grammar.scanParity he
      rw [Grammar.odd_tail_parity] at hp
      have heven : Grammar.scanParity (":north[north17[base,lo[e,e:kH.al,3]]]" : String).toList =
          some false := rfl
      rw [heven] at hp
      cases hp
  | pace =>
    cases parity with
    | false =>
      have he := cut (":north[north17[base,lo[o,o:k" ++ ("H.pa" ++
          Tile.Construction.Orientation.CertSelNativeProved.fld '3')) (by
        simp only [Tile.Construction.Family.SelectKeyedRoute.launchSpell,
            Tile.Construction.Family.SelectKeyedRoute.parityName,
          Bool.not_false,Tile.Construction.Seed.RootedNative.str_toString,String.append_assoc]
        rfl)
      have hc := Grammar.lo_launch_class form l.1 hpos a.toList b.toList [] [] ha.sep
        "H.pa" (by decide) (by simpa only [List.append_nil] using he)
      rcases query_five side r j x hx d l hf hc hnot with ⟨rfl,-⟩
      exact (show zp.opposite ≠ zp by decide) hport
    | true =>
      have he := cut ":north[north17[base,lo[e,e:kH.pa,3]]]" (by
        simp only [Tile.Construction.Family.SelectKeyedRoute.launchSpell,
            Tile.Construction.Family.SelectKeyedRoute.parityName,
          Bool.not_true,Tile.Construction.Seed.RootedNative.str_toString,String.append_assoc]
        rfl)
      have hp := congrArg Grammar.scanParity he
      rw [Grammar.odd_tail_parity] at hp
      have heven : Grammar.scanParity (":north[north17[base,lo[e,e:kH.pa,3]]]" : String).toList =
          some false := rfl
      rw [heven] at hp
      cases hp
  | fup =>
    have hp : (Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .fup).toList[7]? =
        some 'F' := by
      cases parity <;>
        simp only [Tile.Construction.Family.SelectKeyedRoute.launchSpell,
            Tile.Construction.Family.SelectKeyedRoute.parityName,
          Bool.not_false,Bool.not_true,Tile.Construction.Seed.RootedNative.str_toString,
              String.toList_append,List.append_assoc]
      all_goals rfl
    have he := congrArg (fun text : String => text.toList[7]?) heq
    rw [hp,hB] at he
    cases he
  | bterm =>
    have hp : (Tile.Construction.Family.SelectKeyedRoute.launchSpell side
        parity .bterm).toList[7]? = some 'n' := by
      cases parity <;>
        simp only [Tile.Construction.Family.SelectKeyedRoute.launchSpell,
            Tile.Construction.Family.SelectKeyedRoute.parityName,
          Bool.not_false,Bool.not_true,Tile.Construction.Seed.RootedNative.str_toString,
              String.toList_append,List.append_assoc]
      all_goals rfl
    have he := congrArg (fun text : String => text.toList[7]?) heq
    rw [hp,hB] at he
    cases he

/-- The complete actual keyed source alternative is excluded on its real
source face, with every source parity, key and route role retained. -/
private theorem keyed_receiver_excluded (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (hnot : ¬(j = 0 ∧ d = zm)) (i : Tile.Construction.Family.SelectKeyedRoute.Index)
    (h : Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (Tile.Construction.Family.SelectKeyedRoute.sourceTile side i)
          (Tile.Construction.Labels.SelExhaustion.σk side d).opposite =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (spell side (true,l)))) : False := by
  rw [Tile.Construction.Labels.SelExhaustion.σk_opp,Tile.Construction.Frames.Frozen.tile_apply,
      Tile.Construction.Labels.SelExhaustion.σk_symm] at h
  change ((Tile.Construction.Family.SelectKeyedRoute.sourceFaces i.role d.opposite).map
    (Tile.Construction.Family.SelectKeyedRoute.spell side i.parity i.key)).map
    (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)) = some _ at h
  obtain ⟨a,ha,hL⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp ha
  have heq := Tile.Construction.Frames.Frozen.label_injective _ hL
  by_cases he : p = .launch
  · subst p
    exact query_keyed_launch_ne side r hr j x hx d l hf hnot i.parity i.key
      (Tile.Construction.Family.SelectKeyedRoute.sourceFaces_portFace i.role d.opposite .launch hp)
          heq
  · exact query_keyed_nonlaunch_ne side r hr j x hx d l hf i.parity i.key p he heq


/-- Exact whole-U* incoming fibre for the original arbitrary odd row and
positioned slot. Both directions retain the full numeric/physical tile;
there is no receiver classifier or extra source premise. -/
theorem slot_star_fibre (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (hnot : ¬(j = 0 ∧ d = zm)) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (spell side (true,l)))) =
      Finset.image (Tile.Construction.Native.SelectClassifier.renderSelect side true)
        ((Tile.Construction.Family.Select.oddData side).elbow.stock.filter fun v => v d.opposite =
            some l) := by
  classical
  apply Finset.ext
  intro u
  constructor
  · intro hu
    obtain ⟨hstock,hface⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp hu
    have hown := star_owning side r hr j x hx d l hf hnot u hstock hface
    rcases Tile.Construction.Native.SelectClassifier.physical_source_inv side u hown with
      ⟨parity,v,hv,rfl⟩ | ⟨i,rfl⟩
    · rw [Tile.Construction.Select.Fibres.render_face_opp] at hface
      obtain ⟨label,hlabel,hL⟩ := Option.map_eq_some_iff.mp hface
      have hspell := Tile.Construction.Frames.Frozen.label_injective _ hL
      cases parity with
      | false =>
        exfalso
        change v ∈ (Tile.Construction.Family.Select.evenData side).stock at hv
        obtain ⟨hTe,hve⟩ := Tile.Construction.Select.StoreSpelling.stock_valid
            (Tile.Construction.Family.Select.evenData side)
          (Tile.Construction.Passes.Out.EvenAlignExclusion.even_stock_valid side) label
              ⟨v,hv,d.opposite,hlabel⟩
        obtain ⟨hTo,hvo⟩ := query_valid side r hr j x hx d l hf
        exact even_odd_spell_ne side label l hTe hve hTo hvo hspell
      | true =>
        change v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock at hv
        have hquery := (Tile.Construction.Family.Select.oddData side).elbow.tile_mem_stock r hr x
            (List.mem_of_getElem? hx)
        have heq := stock_spell_injective side _ v hquery hv d d.opposite l label hf hlabel hspell
        subst label
        exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hlabel⟩,rfl⟩
    · exact (keyed_receiver_excluded side r hr j x hx d l hf hnot i hface).elim
  · intro hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hv,hface⟩ := Finset.mem_filter.mp hv
    apply Tile.Construction.Family.Inventory.mem_fibre.mpr
    refine ⟨odd_receiver_survives side v hv d l hface,?_⟩
    rw [Tile.Construction.Select.Fibres.render_face_opp,hface]
    rfl

end Tile.Construction.Odd.SlotReceiver

#check @Tile.Construction.Odd.SlotReceiver.rows_eq_even
#check @Tile.Construction.Odd.SlotReceiver.query_valid
#print axioms Tile.Construction.Odd.SlotReceiver.rows_eq_even
#print axioms Tile.Construction.Odd.SlotReceiver.row_bp_eq
#print axioms Tile.Construction.Odd.SlotReceiver.stock_valid
#print axioms Tile.Construction.Odd.SlotReceiver.query_valid
#print axioms Tile.Construction.Odd.SlotReceiver.native_cases

#check @Tile.Construction.Odd.SlotReceiver.stock_alias_source
#check @Tile.Construction.Odd.SlotReceiver.aliases_contra
#print axioms Tile.Construction.Odd.SlotReceiver.stock_alias_source
#print axioms Tile.Construction.Odd.SlotReceiver.aliases_contra

#check @Tile.Construction.Odd.SlotReceiver.Grammar.original_lookup
#print axioms Tile.Construction.Odd.SlotReceiver.Grammar.position_unique
#print axioms Tile.Construction.Odd.SlotReceiver.Grammar.original_good
#print axioms Tile.Construction.Odd.SlotReceiver.Grammar.original_lookup

#check @Tile.Construction.Odd.SlotReceiver.Grammar.Form.entry_render
#check @Tile.Construction.Odd.SlotReceiver.spell_form
#print axioms Tile.Construction.Odd.SlotReceiver.Grammar.Form.entry_render
#print axioms Tile.Construction.Odd.SlotReceiver.raw_form
#print axioms Tile.Construction.Odd.SlotReceiver.spell_form

#check @Tile.Construction.Odd.SlotReceiver.Grammar.Form.entry_ok
#print axioms Tile.Construction.Odd.SlotReceiver.Grammar.Form.entry_ok

#check @Tile.Construction.Odd.SlotReceiver.Grammar.decimal_suffix_inj
#print axioms Tile.Construction.Odd.SlotReceiver.Grammar.decimal_suffix_inj

#print axioms Tile.Construction.Odd.SlotReceiver.Grammar.headTag_tail

#check @Tile.Construction.Odd.SlotReceiver.Grammar.tail_entries_eq
#print axioms Tile.Construction.Odd.SlotReceiver.Grammar.tail_entries_eq

#check @Tile.Construction.Odd.SlotReceiver.spell_reflection
#check @Tile.Construction.Odd.SlotReceiver.stock_spell_injective
#print axioms Tile.Construction.Odd.SlotReceiver.Grammar.Form.entry_injective
#print axioms Tile.Construction.Odd.SlotReceiver.spell_reflection
#print axioms Tile.Construction.Odd.SlotReceiver.stock_spell_injective

#check @Tile.Construction.Odd.SlotReceiver.even_odd_spell_ne
#print axioms Tile.Construction.Odd.SlotReceiver.Grammar.original_even_parity
#print axioms Tile.Construction.Odd.SlotReceiver.even_odd_spell_ne

#check @Tile.Construction.Odd.SlotReceiver.query_low_source
#check @Tile.Construction.Odd.SlotReceiver.query_five
#print axioms Tile.Construction.Odd.SlotReceiver.query_low_source
#print axioms Tile.Construction.Odd.SlotReceiver.query_five

#check @Tile.Construction.Odd.SlotReceiver.Grammar.foreign_classes
#print axioms Tile.Construction.Odd.SlotReceiver.Grammar.foreign_classes

#check @Tile.Construction.Odd.SlotReceiver.foreign_query_direction
#check @Tile.Construction.Odd.SlotReceiver.foreign_receiver_ne_zp
#print axioms Tile.Construction.Odd.SlotReceiver.foreign_query_direction
#print axioms Tile.Construction.Odd.SlotReceiver.foreign_receiver_ne_zp

#check @Tile.Construction.Odd.SlotReceiver.foreign_family_excluded
#print axioms Tile.Construction.Odd.SlotReceiver.foreign_family_excluded

#check @Tile.Construction.Odd.SlotReceiver.star_owning
#print axioms Tile.Construction.Odd.SlotReceiver.star_owning

#check @Tile.Construction.Odd.SlotReceiver.query_keyed_nonlaunch_ne
#print axioms Tile.Construction.Odd.SlotReceiver.query_keyed_nonlaunch_ne
#check @Tile.Construction.Odd.SlotReceiver.odd_render_owning
#print axioms Tile.Construction.Odd.SlotReceiver.odd_render_owning

#check Tile.Construction.Odd.SlotReceiver.odd_receiver_survives
#print axioms Tile.Construction.Odd.SlotReceiver.odd_receiver_survives

#check @Tile.Construction.Odd.SlotReceiver.query_keyed_launch_ne
#print axioms Tile.Construction.Odd.SlotReceiver.query_keyed_launch_ne

#check @Tile.Construction.Odd.SlotReceiver.keyed_receiver_excluded
#print axioms Tile.Construction.Odd.SlotReceiver.keyed_receiver_excluded

#check @Tile.Construction.Odd.SlotReceiver.slot_star_fibre
#print axioms Tile.Construction.Odd.SlotReceiver.slot_star_fibre
