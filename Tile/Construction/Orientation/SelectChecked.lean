/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.SelectHeader
import Tile.Construction.Select.ShapeIdx

/-!
# Exact Checked domain for arbitrary installed even SELECT slots

This module
uses the existing source shape-support theorem; it creates no shape scan.
Every actual nonblank slot face except the LU entry is proved Checked.
The read fork is witnessed at the opposite-read occurrence of the same
complete tile, and the terminal faces use the other exit guard. Actual
head extras are outside this statement. No compilation claim is made.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectChecked

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Select.Select Tile.Construction.Passes.Choice
open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion
open Tile.Construction.Select.CertNative

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

section Route

variable {d : ℕ} {L : Type*} [DecidableEq L]

/-- Every later route entry is fresh for the original occupied set. -/
theorem route_tail_fresh {S : System d L} {I : PortIndex d L}
    (current : Entry d L) (rest : List (Entry d L))
    (occupied : Finset (Position d))
    (hroute : RouteOKC S I occupied (current :: rest))
    (m : Entry d L) (hm : m ∈ rest) : m.1.1 ∉ occupied := by
  induction rest generalizing current occupied with
  | nil => simp only [List.not_mem_nil] at hm
  | cons next tail ih =>
      obtain ⟨⟨out, hstep⟩, htail⟩ := hroute
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hstep.fresh
      · have hf := ih next (insert current.1.1 occupied) htail hm
        intro hmem
        exact hf (Finset.mem_insert_of_mem hmem)

/-- A nonempty certified route is fresh when its first entry is fresh.
The list is abstract here, so no installed driver projection is unfolded. -/
theorem route_template_fresh {S : System d L} {I : PortIndex d L}
    (template : List (Entry d L)) (first exit : Entry d L)
    (occupied : Finset (Position d))
    (hhead : template.head? = some first)
    (hfirst : first.1.1 ∉ occupied)
    (hroute : RouteOKC S I occupied (template ++ [exit]))
    (m : Entry d L) (hm : m ∈ template) : m.1.1 ∉ occupied := by
  cases template with
  | nil => cases hhead
  | cons current rest =>
      have he : current = first := Option.some.inj hhead
      rcases List.mem_cons.mp hm with rfl | hm
      · simpa only [he] using hfirst
      · exact route_tail_fresh current (rest ++ [exit]) occupied hroute m
          (List.mem_append.mpr (Or.inl hm))

end Route

/-- Template membership without enumerating the installed row table. -/
theorem slotEntry_mem (T : BFSelectTable) (s : Fin T.base.data.n)
    (b a : Bool) (x : Slot)
    (hx : x ∈ T.base.data.slots b (T.base.data.pick s b a).1) :
    T.base.data.slotEntry (T.base.data.rowOf s b a)
      (T.base.data.altOf s b a) x ∈ T.base.data.driver.template s (b, a) := by
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

/-- All actual template cells avoid carried/parent cells, with final=false.
Only the first coordinate and generic certified-route freshness are used. -/
theorem template_fresh (T : BFSelectTable) (s : Fin T.base.data.n)
    (b a : Bool) (m : Entry 3 Label)
    (hm : m ∈ T.base.data.driver.template s (b, a)) :
    m.1.1 ∉ T.base.data.driver.carried s (b, a) false ∪
      T.base.data.driver.parent s (b, a) false := by
  have hr := (srcSys_obligations T).route s (b, a) false (by intro h; cases h)
  have hh := (srcSys_obligations T).head_first s (b, a)
  apply route_template_fresh (T.base.data.driver.template s (b, a))
    (T.base.data.driver.first s (b, a), none)
    (T.base.data.driver.exit s (b, a) false, none) _ hh ?_ hr m hm
  change pos (-1) 1 1 ∉
    ({Data.readGuard b, Data.exitGuard false} ∪ {pos (-1) 1 0} :
      Finset (Position 3))
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  intro h
  rcases h with (h | h) | h
  · have he := congrFun h 0
    cases b <;> norm_num [Data.readGuard, pos] at he
  · have he := congrFun h 0
    norm_num [Data.exitGuard, pos] at he
  · have he := congrFun h 2
    norm_num [pos] at he

/-- A face looking at another actual template cell is in the exact
installed certificate domain; no path-order or closure hypothesis occurs. -/
theorem checked_of_template_neighbour (T : BFSelectTable)
    (s : Fin T.base.data.n) (b a : Bool) (x : Slot)
    (hx : x ∈ T.base.data.slots b (T.base.data.pick s b a).1)
    (e : Direction 3)
    (hneighbour : ∃ m ∈ T.base.data.driver.template s (b, a), nbr x.1 e = m.1.1) :
    Checked T (T.base.data.tile x.2.1 (T.base.data.rowOf s b a)) e := by
  obtain ⟨m, hm, hpos⟩ := hneighbour
  refine ⟨s, (b, a), false,
    T.base.data.slotEntry (T.base.data.rowOf s b a)
      (T.base.data.altOf s b a) x, slotEntry_mem T s b a x hx, rfl, ?_⟩
  change nbr x.1 e ∉ _
  rw [hpos]
  exact template_fresh T s b a m hm

/-- No slot has this position: an Option lookup cannot report that position. -/
private theorem lookup_any_false (l : List Slot) (q : Position 3)
    (hnone : ¬ ∃ y ∈ l, y.1 = q) (j : ℕ) :
    (l[j]?.any fun y => decide (y.1 = q)) = false := by
  cases hget : l[j]? with
  | none => rfl
  | some y =>
      obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hy : y ∈ l := he ▸ List.getElem_mem hj
      have hne : y.1 ≠ q := fun he => hnone ⟨y, hy, he⟩
      change decide (y.1 = q) = false
      exact decide_eq_false_iff_not.mpr hne

private theorem slots_any_false (l : List Slot) (q : Position 3)
    (hnone : ¬ ∃ y ∈ l, y.1 = q) :
    (l.any fun y => decide (y.1 = q)) = false := by
  revert hnone
  induction l with
  | nil => intro _; rfl
  | cons y rest ih =>
      intro hnone
      have hy : y.1 ≠ q := fun he => hnone ⟨y, List.mem_cons_self, he⟩
      have hr : ¬ ∃ z ∈ rest, z.1 = q := by
        rintro ⟨z, hz, he⟩
        exact hnone ⟨z, List.mem_cons_of_mem _ hz, he⟩
      simp only [List.any_cons, show decide (y.1 = q) = false from
        decide_eq_false_iff_not.mpr hy, Bool.false_or]
      exact ih hr

/-- Decode the existing dangling-face equality, without generating or
checking a new table. The first branch is an actual source-slot witness. -/
theorem slot_support (k : Fin 4) (b bp : Bool) (j : ℕ) (x : Slot)
    (hx : ((installedData k false).slots b bp)[j]? = some x)
    (e : Direction 3) (c : ℕ) (A : List Sel) (hf : x.2.1.face e = some (c, A)) :
    (∃ y ∈ (installedData k false).slots b bp, y.1 = nbr x.1 e) ∨
      (j = 0 ∧ e = zm) ∨
      (j = 4 ∧ e = if b then ym else yp) ∨
      (j = Tile.Construction.Select.BondGraph.shapeLen b - 1 ∧ e = yp) ∨
      (j = Tile.Construction.Select.BondGraph.shapeLen b - 1 ∧ e = zp) := by
  classical
  let l := (installedData k false).slots b bp
  let q := nbr x.1 e
  by_cases hn : ∃ y ∈ l, y.1 = q
  · exact Or.inl hn
  · right
    have hnext := lookup_any_false l q hn (j + 1)
    have hprev := lookup_any_false l q hn (j - 1)
    have hall := slots_any_false l q hn
    dsimp only [q] at hnext hprev hall
    have hnear : ((l[j + 1]?.any fun y => decide (y.1 = nbr x.1 e)) ||
        (if j = 0 then false else
          l[j - 1]?.any fun y => decide (y.1 = nbr x.1 e))) = false := by
      simp only [hnext, hprev, ite_self, Bool.false_or]
    have hj : j < l.length := (List.getElem?_eq_some_iff.mp hx).1
    have hmem : (j, e, c, false) ∈ Tile.Construction.Select.BondGraph.dangling l := by
      simp only [Tile.Construction.Select.BondGraph.dangling, List.mem_flatMap]
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      rw [hx]
      simp only [List.mem_filterMap]
      refine ⟨e, Tile.Construction.Select.ShapeIdx.mem_dirs e, ?_⟩
      simp only [hf]
      change (if ((l[j + 1]?.any fun y => decide (y.1 = nbr x.1 e)) ||
          (if j = 0 then false else
            l[j - 1]?.any fun y => decide (y.1 = nbr x.1 e))) then none
        else some (j, e, c, l.any fun y => decide (y.1 = nbr x.1 e))) =
        some (j, e, c, false)
      simp only [hnear, hall, Bool.false_eq_true, if_false]
    rw [Tile.Construction.Select.BondGraph.shape_dangling k b bp] at hmem
    simp only [Tile.Construction.Select.BondGraph.expectedDangling, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with h | h | h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1⟩))


/-- Identify the exact installed even data once, before dependent lookup use. -/
theorem tab_installed (k : Fin 4) :
    (tab k).base.data = installedData k false :=
  Tile.Construction.Orientation.CertSelNativeProved.tab_data k

/-- The complete five-prefix fork constructor, whose selectors are only s. -/
def readForkKind : Kind :=
  ⟨some (56, [.s]), none, some (67, [.s]), some (68, [.s]), none, none⟩

/-- Projection of the literal prefix, not a new scan of any source stock. -/
theorem read_fork_at (k : Fin 4) (b bp : Bool) :
    ((tab k).base.data.slots b bp)[4]? =
      some (pos 2 1 0, readForkKind, Mode.plain) := by
  fin_cases k <;> cases b <;> cases bp <;> rfl

/-- The fork's complete tile is unchanged when read bit/option changes. -/
theorem read_fork_same_source (D : Data) (s : ℕ) (b a b' a' : Bool) :
    D.tile readForkKind (D.rowOf s b a) =
      D.tile readForkKind (D.rowOf s b' a') := by
  funext e
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- The blocked read output has a genuine opposite-read occurrence of the
same physical source tile; neither the row table nor its option is inspected. -/
theorem read_fork_checked (k : Fin 4) (s : Fin (tab k).base.data.n)
    (b a : Bool) :
    Checked (tab k) ((tab k).base.data.tile readForkKind
      ((tab k).base.data.rowOf s b a)) (if b then ym else yp) := by
  let x : Slot := (pos 2 1 0, readForkKind, Mode.plain)
  have hlookup := read_fork_at k (!b)
    ((tab k).base.data.pick s (!b) false).1
  have hx : x ∈ (tab k).base.data.slots (!b)
      ((tab k).base.data.pick s (!b) false).1 := by
    simpa only [x] using List.mem_of_getElem? hlookup
  refine ⟨s, (!b, false), false,
    (tab k).base.data.slotEntry ((tab k).base.data.rowOf s (!b) false)
      ((tab k).base.data.altOf s (!b) false) x,
    slotEntry_mem (tab k) s (!b) false x hx, ?_, ?_⟩
  · exact read_fork_same_source _ _ (!b) false b a
  · change nbr (pos 2 1 0) (if b then ym else yp) ∉
      ({Data.readGuard (!b), Data.exitGuard false} ∪ {pos (-1) 1 0} :
        Finset (Position 3))
    have hneighbour : nbr (pos 2 1 0) (if b then ym else yp) =
        Data.readGuard b := by
      cases b <;> funext axis <;> fin_cases axis <;> rfl
    rw [hneighbour]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    intro h
    rcases h with (h | h) | h
    · have he := congrFun h 1
      cases b <;> norm_num [Data.readGuard, pos] at he
    · have he := congrFun h 0
      cases b <;> norm_num [Data.readGuard, Data.exitGuard, pos] at he
    · have he := congrFun h 0
      cases b <;> norm_num [Data.readGuard, pos] at he

/-- Either terminal face can use the other guard; Checked does not require
that the final=true driver execution is live. -/
theorem last_face_checked (k : Fin 4) (s : Fin (tab k).base.data.n)
    (b a : Bool) (x : Slot)
    (hx : x ∈ (tab k).base.data.slots b ((tab k).base.data.pick s b a).1)
    (hp : x.1 = pos 31 1 0) (e : Direction 3) (he : e = yp ∨ e = zp) :
    Checked (tab k) ((tab k).base.data.tile x.2.1
      ((tab k).base.data.rowOf s b a)) e := by
  rcases he with rfl | rfl
  · refine ⟨s, (b, a), true,
      (tab k).base.data.slotEntry ((tab k).base.data.rowOf s b a)
        ((tab k).base.data.altOf s b a) x,
      slotEntry_mem (tab k) s b a x hx, rfl, ?_⟩
    change nbr x.1 yp ∉
      ({Data.readGuard b, Data.exitGuard true} ∪ {pos (-1) 1 0} :
        Finset (Position 3))
    have hneighbour : nbr (pos 31 1 0) yp = pos 31 2 0 := by
      funext axis
      fin_cases axis <;> rfl
    rw [hp, hneighbour]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    intro h
    rcases h with (h | h) | h
    · have hc := congrFun h 0
      cases b <;> norm_num [Data.readGuard, pos] at hc
    · have hc := congrFun h 1
      norm_num [Data.exitGuard, pos] at hc
    · have hc := congrFun h 0
      norm_num [pos] at hc
  · refine ⟨s, (b, a), false,
      (tab k).base.data.slotEntry ((tab k).base.data.rowOf s b a)
        ((tab k).base.data.altOf s b a) x,
      slotEntry_mem (tab k) s b a x hx, rfl, ?_⟩
    change nbr x.1 zp ∉
      ({Data.readGuard b, Data.exitGuard false} ∪ {pos (-1) 1 0} :
        Finset (Position 3))
    have hneighbour : nbr (pos 31 1 0) zp = pos 31 1 1 := by
      funext axis
      fin_cases axis <;> rfl
    rw [hp, hneighbour]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    intro h
    rcases h with (h | h) | h
    · have hc := congrFun h 0
      cases b <;> norm_num [Data.readGuard, pos] at hc
    · have hc := congrFun h 1
      norm_num [Data.exitGuard, pos] at hc
    · have hc := congrFun h 0
      norm_num [pos] at hc

/-- Every actual even station slot's nonblank face other than the initial
LU input belongs to certSel_installed's exact domain. Quantifies all states,
read bits and actual choices; no reachable/live/unique-row restriction. -/
theorem slot_checked (k : Fin 4) (s : Fin (tab k).base.data.n)
    (b a : Bool) (j : ℕ) (x : Slot)
    (hx : ((tab k).base.data.slots b ((tab k).base.data.pick s b a).1)[j]? = some x)
    (e : Direction 3)
    (hf : (tab k).base.data.tile x.2.1 ((tab k).base.data.rowOf s b a) e ≠ none)
    (hentry : ¬ (j = 0 ∧ e = zm)) :
    Checked (tab k) ((tab k).base.data.tile x.2.1
      ((tab k).base.data.rowOf s b a)) e := by
  have hxmem : x ∈ (tab k).base.data.slots b ((tab k).base.data.pick s b a).1 := by
    obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hx
    exact he ▸ List.getElem_mem hj
  have hs : x.2.1.face e ≠ none := by
    intro hn
    apply hf
    change (x.2.1.face e).map _ = none
    rw [hn] <;> rfl
  obtain ⟨⟨c, A⟩, hface⟩ := Option.ne_none_iff_exists'.mp hs
  have hx' : ((installedData k false).slots b
      ((tab k).base.data.pick s b a).1)[j]? = some x := by
    rw [← tab_installed k]
    exact hx
  rcases slot_support k b ((tab k).base.data.pick s b a).1 j x hx' e c A hface with
    hn | hfirst | hfork | hlast | hlast
  · obtain ⟨y, hy, hpos⟩ := hn
    rw [← tab_installed k] at hy
    apply checked_of_template_neighbour (tab k) s b a x hxmem e
    exact ⟨_, slotEntry_mem (tab k) s b a y hy, hpos.symm⟩
  · exact False.elim (hentry hfirst)
  · obtain ⟨rfl, rfl⟩ := hfork
    have he := read_fork_at k b ((tab k).base.data.pick s b a).1
    rw [hx] at he
    have hxeq := Option.some.inj he
    rw [hxeq]
    exact read_fork_checked k s b a
  all_goals
    obtain ⟨rfl, hdir⟩ := hlast
    have hl := Tile.Construction.Select.BondGraph.last_launch k b ((tab k).base.data.pick s b a).1
    rw [hx'] at hl
    have hp : x.1 = pos 31 1 0 := congrArg Prod.fst (Option.some.inj hl)
    apply last_face_checked k s b a x hxmem hp e
    first | exact Or.inl hdir | exact Or.inr hdir

end Tile.Construction.Orientation.SelectChecked

#print axioms Tile.Construction.Orientation.SelectChecked.slot_checked
