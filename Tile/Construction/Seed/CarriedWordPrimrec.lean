/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.CarriedWordSelectionPrimrec
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum

/-!
# The canonical carried-word layout is primitive recursive

`Tile.Construction.Passes.Out.CarriedWord.render c mk` lays out a carried word from its static content `c`
and working marks `mk`.  Word symbols (`Sym`) form a finite type, so every
per-symbol map (constructors, bit encodings) is primitive recursive by
`Primrec.dom_finite`.  The three recursive pieces of the layout (`cbSyms`,
`flagSyms`, `recsFrom`) are restated as `List.range`-indexed maps
(`cbSyms_eq`, `flagSyms_eq`, `recsFrom_eq`), which are primitive recursive.

`render_primrec`: for a parametrized content whose numeric fields are
primitive recursive and whose flag table is primitive recursive as a function
of `(parameter, record, segment)`, the rendered word is primitive recursive.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.CarriedWordPrimrec

open Tile.Construction.Encoding.SideEncoder (Mark)
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Seed.CarriedWordSelectionPrimrec

/-! ## 1. Symbols and marks as data -/

instance : Finite Mark := Finite.of_equiv (Fin 3) markEquiv.symm

/-- The constructor-tagged data of a word symbol. -/
abbrev SymData : Type :=
  Bool ⊕ (Bool × Bool) ⊕ Bool ⊕ (Bool × Bool) ⊕ Bool ⊕ (Mark × Bool × Bool) ⊕ Bool ⊕ Unit

def symEquiv : Sym ≃ SymData where
  toFun s := match s with
    | .D x => .inl x
    | .cnt b a => .inr (.inl (b, a))
    | .S st => .inr (.inr (.inl st))
    | .B st dg => .inr (.inr (.inr (.inl (st, dg))))
    | .SEG l => .inr (.inr (.inr (.inr (.inl l))))
    | .flag m e t => .inr (.inr (.inr (.inr (.inr (.inl (m, e, t))))))
    | .P x => .inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))
    | .E => .inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
  invFun x := match x with
    | .inl x => .D x
    | .inr (.inl (b, a)) => .cnt b a
    | .inr (.inr (.inl st)) => .S st
    | .inr (.inr (.inr (.inl (st, dg)))) => .B st dg
    | .inr (.inr (.inr (.inr (.inl l)))) => .SEG l
    | .inr (.inr (.inr (.inr (.inr (.inl (m, e, t)))))) => .flag m e t
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => .P x
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))) => .E
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with x | ⟨b, a⟩ | x | ⟨st, dg⟩ | x | ⟨m, e, t⟩ | x | ⟨⟩ <;> rfl

instance : Primcodable Sym := Primcodable.ofEquiv SymData symEquiv

instance : Finite Sym := Finite.of_equiv SymData symEquiv.symm

def marksEquiv : Marks ≃
    Option ℕ × Option ℕ × Option ℕ × Option (ℕ × Fin 4) × Option ℕ × Option ℕ where
  toFun m := (m.sstar, m.bstar, m.bdag, m.live, m.em, m.t)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Marks := Primcodable.ofEquiv _ marksEquiv

theorem marksEquiv_primrec : Primrec marksEquiv := Primrec.of_equiv

theorem marksEquiv_symm_primrec : Primrec marksEquiv.symm := Primrec.of_equiv_symm

theorem sstar_primrec : Primrec Marks.sstar :=
  (Primrec.fst.comp marksEquiv_primrec).of_eq fun _ => rfl

theorem bstar_primrec : Primrec Marks.bstar :=
  (Primrec.fst.comp (Primrec.snd.comp marksEquiv_primrec)).of_eq fun _ => rfl

theorem bdag_primrec : Primrec Marks.bdag :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp marksEquiv_primrec))).of_eq
    fun _ => rfl

theorem live_primrec : Primrec Marks.live :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    marksEquiv_primrec)))).of_eq fun _ => rfl

theorem em_primrec : Primrec Marks.em :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp marksEquiv_primrec))))).of_eq fun _ => rfl

theorem t_primrec : Primrec Marks.t :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp marksEquiv_primrec))))).of_eq fun _ => rfl

theorem symD_primrec : Primrec Sym.D := Primrec.dom_finite _
theorem symS_primrec : Primrec Sym.S := Primrec.dom_finite _
theorem symSEG_primrec : Primrec Sym.SEG := Primrec.dom_finite _
theorem symP_primrec : Primrec Sym.P := Primrec.dom_finite _

theorem symCnt_primrec : Primrec (fun p : Bool × Bool => Sym.cnt p.1 p.2) :=
  Primrec.dom_finite _

theorem symB_primrec : Primrec (fun p : Bool × Bool => Sym.B p.1 p.2) :=
  Primrec.dom_finite _

theorem symFlag_primrec : Primrec (fun p : Mark × Bool × Bool => Sym.flag p.1 p.2.1 p.2.2) :=
  Primrec.dom_finite _

/-! ## 2. Index-form restatements -/

theorem cbSyms_eq (ss : Option ℕ) :
    ∀ (i : ℕ) (cs : List (List (Bool × Bool))),
      cbSyms ss i cs = (List.range cs.length).flatMap fun k =>
        Sym.S (decide (ss = some (i + k))) ::
          (cs.getD k []).map fun x => Sym.cnt x.1 x.2 := by
  intro i cs
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      have h : ∀ k, i + 1 + k = i + (k + 1) := by intro k; omega
      simp only [cbSyms, ih (i + 1), h, Nat.add_zero, List.getD_cons_zero,
        List.getD_cons_succ, List.cons_append]

theorem flagSyms_eq (L : Bool) (em t : Option ℕ) :
    ∀ (i : ℕ) (ms : List Mark),
      flagSyms L em t i ms = (List.range ms.length).map fun k =>
        Sym.flag (ms.getD k Mark.n) (L && decide (em = some (i + k)))
          (L && decide (t = some (i + k))) := by
  intro i ms
  induction ms generalizing i with
  | nil => rfl
  | cons m ms ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      have h : ∀ k, i + 1 + k = i + (k + 1) := by intro k; omega
      simp only [flagSyms, ih (i + 1), h, Nat.add_zero, List.getD_cons_zero,
        List.getD_cons_succ, Function.comp_def]

theorem recsFrom_eq (c : Content) (mk : Marks) :
    ∀ (r k : ℕ), recsFrom c mk r k = (List.range k).flatMap fun j => recSyms c mk (r + j) := by
  intro r k
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      have h : ∀ j, r + 1 + j = r + (j + 1) := by intro j; omega
      simp only [recsFrom, ih (r + 1), h, Nat.add_zero]

/-! ## 3. Primitive recursion of the layout -/

section Layout

variable {α : Type*} [Primcodable α] {c : α → Content} {mk : α → Marks}

theorem cbSyms_primrec {ss : α → Option ℕ} {i : α → ℕ} {cs : α → List (List (Bool × Bool))}
    (hss : Primrec ss) (hi : Primrec i) (hcs : Primrec cs) :
    Primrec (fun a => cbSyms (ss a) (i a) (cs a)) := by
  refine (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp hcs))
    (Primrec.list_cons.comp
      (symS_primrec.comp (Primrec.eq.decide.comp (hss.comp Primrec.fst)
        (Primrec.option_some.comp (Primrec.nat_add.comp (hi.comp Primrec.fst) Primrec.snd))))
      (Primrec.list_map ((Primrec.list_getD []).comp (hcs.comp Primrec.fst) Primrec.snd)
        (symCnt_primrec.comp Primrec.snd).to₂)).to₂).of_eq fun a => ?_
  rw [cbSyms_eq]

theorem flagSyms_primrec {L : α → Bool} {em t : α → Option ℕ} {i : α → ℕ}
    {ms : α → List Mark} (hL : Primrec L) (hem : Primrec em) (ht : Primrec t)
    (hi : Primrec i) (hms : Primrec ms) :
    Primrec (fun a => flagSyms (L a) (em a) (t a) (i a) (ms a)) := by
  have hik : Primrec (fun p : α × ℕ => some (i p.1 + p.2)) :=
    Primrec.option_some.comp (Primrec.nat_add.comp (hi.comp Primrec.fst) Primrec.snd)
  refine (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hms))
    (symFlag_primrec.comp (Primrec.pair
      ((Primrec.list_getD Mark.n).comp (hms.comp Primrec.fst) Primrec.snd)
      (Primrec.pair
        (Primrec.and.comp (hL.comp Primrec.fst)
          (Primrec.eq.decide.comp (hem.comp Primrec.fst) hik))
        (Primrec.and.comp (hL.comp Primrec.fst)
          (Primrec.eq.decide.comp (ht.comp Primrec.fst) hik))))).to₂).of_eq fun a => ?_
  rw [flagSyms_eq]

variable (hn : Primrec fun a => (c a).n) (hdig : Primrec fun a => (c a).dig)
  (hcb : Primrec fun a => (c a).cb)
  (htab : Primrec fun x : α × ℕ × Fin 4 => (c x.1).tab x.2.1 x.2.2)
  (hprobe : Primrec fun a => (c a).probe) (hmk : Primrec mk)

include htab hmk in
theorem segSyms_primrec :
    Primrec (fun x : α × ℕ × Fin 4 =>
      segSyms (c x.1) (mk x.1).live (mk x.1).em (mk x.1).t x.2.1 x.2.2) := by
  have hlive : Primrec (fun x : α × ℕ × Fin 4 =>
      decide ((mk x.1).live = some (x.2.1, x.2.2))) :=
    Primrec.eq.decide.comp (live_primrec.comp (hmk.comp Primrec.fst))
      (Primrec.option_some.comp Primrec.snd)
  unfold segSyms
  exact Primrec.list_cons.comp (symSEG_primrec.comp hlive)
    (flagSyms_primrec hlive (em_primrec.comp (hmk.comp Primrec.fst))
      (t_primrec.comp (hmk.comp Primrec.fst)) (Primrec.const 0) htab)

include htab hmk in
theorem recSyms_primrec :
    Primrec (fun x : α × ℕ => recSyms (c x.1) (mk x.1) x.2) := by
  have hseg := segSyms_primrec (c := c) (mk := mk) htab hmk
  have hs : ∀ s : Fin 4, Primrec (fun x : α × ℕ =>
      segSyms (c x.1) (mk x.1).live (mk x.1).em (mk x.1).t x.2 s) := fun s =>
    hseg.comp (Primrec.pair Primrec.fst (Primrec.pair Primrec.snd (Primrec.const s)))
  have hsegs : Primrec (fun x : α × ℕ =>
      segsOf (c x.1) (mk x.1).live (mk x.1).em (mk x.1).t x.2) := by
    unfold segsOf
    exact Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (hs 0) (hs 1)) (hs 2)) (hs 3)
  unfold recSyms
  exact Primrec.list_cons.comp
    (symB_primrec.comp (Primrec.pair
      (Primrec.eq.decide.comp (bstar_primrec.comp (hmk.comp Primrec.fst))
        (Primrec.option_some.comp Primrec.snd))
      (Primrec.eq.decide.comp (bdag_primrec.comp (hmk.comp Primrec.fst))
        (Primrec.option_some.comp Primrec.snd))))
    hsegs

include hn hdig hcb htab hprobe hmk in
/-- **The rendered carried word is primitive recursive.** -/
theorem render_primrec : Primrec (fun a => render (c a) (mk a)) := by
  have hrec := recSyms_primrec (c := c) (mk := mk) htab hmk
  have hrecs : Primrec (fun a => recsFrom (c a) (mk a) 1 (c a).n) := by
    refine (Primrec.list_flatMap (Primrec.list_range.comp hn)
      (hrec.comp (Primrec.pair Primrec.fst
        (Primrec.nat_add.comp (Primrec.const 1) Primrec.snd))).to₂).of_eq fun a => ?_
    rw [recsFrom_eq]
  have hpre : Primrec (fun a => preSyms (c a) (mk a)) := by
    unfold preSyms
    exact Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_cons.comp (symD_primrec.comp (Primrec.fst.comp hdig))
        (Primrec.list_cons.comp (symD_primrec.comp (Primrec.snd.comp hdig))
          (Primrec.const [])))
      (cbSyms_primrec (sstar_primrec.comp hmk) (Primrec.const 0) hcb))
      (Primrec.const [Sym.S false])
  have hpost : Primrec (fun a => postSyms (c a)) := by
    unfold postSyms
    exact Primrec.list_cons.comp (Primrec.const (Sym.S false))
      (Primrec.list_append.comp (Primrec.list_map hprobe (symP_primrec.comp Primrec.snd).to₂)
        (Primrec.const [Sym.S false, Sym.E]))
  have hB0 : Primrec (fun a => Sym.B (decide ((mk a).bstar = some 0))
      (decide ((mk a).bdag = some 0))) :=
    symB_primrec.comp (Primrec.pair
      (Primrec.eq.decide.comp (bstar_primrec.comp hmk) (Primrec.const (some 0)))
      (Primrec.eq.decide.comp (bdag_primrec.comp hmk) (Primrec.const (some 0))))
  unfold render
  exact Primrec.list_append.comp (Primrec.list_append.comp hpre
    (Primrec.list_cons.comp hB0 hrecs)) hpost

end Layout

/-- Any per-symbol bit encoding of a primitive recursive word is primitive
recursive. -/
theorem flatMap_sym_primrec {α : Type*} [Primcodable α] {w : α → List Sym}
    (enc : Sym → List Bool) (hw : Primrec w) :
    Primrec (fun a => (w a).flatMap enc) :=
  Primrec.list_flatMap hw ((Primrec.dom_finite enc).comp Primrec.snd).to₂

#print axioms cbSyms_eq
#print axioms flagSyms_eq
#print axioms recsFrom_eq
#print axioms render_primrec
#print axioms flatMap_sym_primrec

end Tile.Construction.Seed.CarriedWordPrimrec
