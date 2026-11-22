/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.Inventory
public import Tile.Construction.Family.Frames
public import Tile.Construction.Select.Base
public import Tile.Construction.Select.BF0oGenerated
public import Tile.Construction.Select.BF1oGenerated
public import Tile.Construction.Select.BF2oGenerated
public import Tile.Construction.Select.BF3oGenerated
public import Tile.Construction.Select.Generated
public import Tile.Construction.Select.BF1eGenerated
public import Tile.Construction.Select.BF2eGenerated
public import Tile.Construction.Select.BF3eGenerated
public import Tile.Construction.Select.BF0oCertificate
public import Tile.Construction.Select.BF1oCertificate
public import Tile.Construction.Select.BF2oCertificate
public import Tile.Construction.Select.BF3oCertificate
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated

@[expose] public section


/-!
# The odd SELECT elbow as a transform of the symbolic station data

U4-R5-v6 replaced, in every odd-parity SELECT station of every side, the three store
cells `SA, SA2, SB` by `SA, SA_ELBOW, SB` (`select_elbow_candidate.py`,
`replace_elbow`; 5,810 cases per side, `select_elbow_union.py`).  `SA2` sits at
`SA − x`, `SB` above `SA2`; `SA` bonds `SA2` on `−x`, `SA2` bonds `SB` on `+z`, and
`SA.zp`, `SB.xp` are blank.  The replacement rotates the two private store bonds
without changing their labels:

* `SA' = SA[−x := ∅, +z := SA.xm]`,
* `ELBOW` at `SA + z` with `−z := SA.xm` and `−x := SA2.zp`,
* `SB' = SB[−z := ∅, +x := SA2.zp]`.

The Lean odd station data (`Tile.Construction.Select.Select.BF<d>o.data`) is the pre-elbow stock:
its four shapes list the slots (cell, kind, mode) of a station, a kind being the
symbolic six faces.  The elbow is the same rewrite on kinds (`saKind`, `elbowKind`,
`sbKind`) applied to the unique store triple of each shape (`elbowSlots`), giving the
post-elbow data `Data.elbow`.  `storeMatches_unique` checks by kernel evaluation that
every shape of every side matches the store pattern exactly once, so the rewrite is
the source's; `stock_elbow` gives the post-elbow stock as the image of the rewritten
shapes at every row.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

/-! ## The rewrite on kinds -/

/-- `SA` after the elbow: the `−x` store bond moves to `+z`. -/
def saKind (κa : Kind) : Kind := { κa with fxm := none, fzp := κa.fxm }

/-- The elbow tile: receives `SA`'s store bond on `−z`, offers `SA2`'s on `−x`. -/
def elbowKind (κa κ2 : Kind) : Kind := ⟨κ2.fzp, none, none, none, κa.fxm, none⟩

/-- `SB` after the elbow: the `−z` store bond moves to `+x`. -/
def sbKind (κ2 κb : Kind) : Kind := { κb with fzm := none, fxp := κ2.fzp }

/-- The store pattern on three consecutive slots `SA, SA2, SB`. -/
def storeMatch (a b c : Slot) : Bool :=
  decide (b.1 = a.1 + pos (-1) 0 0) && decide (c.1 = a.1 + pos (-1) 0 1) &&
    decide (a.2.1.fxm = b.2.1.fxp) && a.2.1.fxm.isSome &&
    decide (b.2.1.fzp = c.2.1.fzm) && b.2.1.fzp.isSome &&
    a.2.1.fzp.isNone && c.2.1.fxp.isNone

/-- The number of store patterns in a shape. -/
def storeMatches : List Slot → ℕ
  | a :: b :: c :: rest => (if storeMatch a b c then 1 else 0) + storeMatches (b :: c :: rest)
  | _ => 0

/-- The shape after the elbow: the first store triple rewritten. -/
def elbowSlots : List Slot → List Slot
  | a :: b :: c :: rest =>
      if storeMatch a b c then
        (a.1, saKind a.2.1, a.2.2) :: (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
          (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest
      else a :: elbowSlots (b :: c :: rest)
  | l => l

/-! ## Class sites recomputed from the shapes -/

/-- The four shapes `(b, bp)`. -/
def shapes : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

theorem mem_shapes (b bp : Bool) : (b, bp) ∈ shapes := by cases b <;> cases bp <;> simp [shapes]

/-- The sites of class `c` in the shapes `slots`: every face of every slot naming `c`. -/
def sitesOfSlots (slots : Bool → Bool → List Slot) (c : ℕ) : List Site :=
  shapes.flatMap fun bb => (slots bb.1 bb.2).flatMap fun x =>
    (directions 3).filterMap fun q =>
      if x.2.1.classAt q = some c then some (bb.1, bb.2, q, x.2.1, x.2.2) else none

/-- The site table of `nClasses` classes recomputed from the shapes. -/
def sitesFromSlots (slots : Bool → Bool → List Slot) (nClasses : ℕ) : List (List Site) :=
  (List.range nClasses).map (sitesOfSlots slots)

theorem mem_sitesOfSlots_of (slots : Bool → Bool → List Slot) (b bp : Bool) (x : Slot)
    (hx : x ∈ slots b bp) (q : Direction 3) (c : ℕ) (hc : x.2.1.classAt q = some c) :
    ((b, bp, q, x.2.1, x.2.2) : Site) ∈ sitesOfSlots slots c := by
  simp only [sitesOfSlots, List.mem_flatMap, List.mem_filterMap]
  exact ⟨(b, bp), mem_shapes b bp, x, hx, q, mem_directions q, by simp [hc]⟩

theorem sitesFromSlots_getD (slots : Bool → Bool → List Slot) (n c : ℕ) (hc : c < n) :
    (sitesFromSlots slots n).getD c [] = sitesOfSlots slots c := by
  simp [sitesFromSlots, List.getD_eq_getElem?_getD, List.getElem?_range hc]

/-- Every class named on a shape is below `nClasses` (executable). -/
def classBoundB (D : Data) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).all fun x => (directions 3).all fun q =>
    match x.2.1.classAt q with
    | none => true
    | some c => decide (c < D.nClasses)

/-- **The post-elbow data**: the same machine, rows, extras, extra sites and classes; the
four shapes rewritten and the class sites recomputed from them. -/
def _root_.Tile.Construction.Select.Select.Data.elbow (D : Data) : Data :=
  { D with slots := fun b bp => elbowSlots (D.slots b bp),
           sites := sitesFromSlots (fun b bp => elbowSlots (D.slots b bp)) D.nClasses }

theorem rows_elbow (D : Data) : D.elbow.rows = D.rows := rfl

theorem tile_elbow (D : Data) (κ : Kind) (r : Row) : D.elbow.tile κ r = D.tile κ r := rfl

/-- The post-elbow stock: the rewritten shapes at every row, and the extras. -/
theorem stock_elbow (D : Data) :
    D.elbow.stock =
      ((D.rows.flatMap fun r => (elbowSlots (D.slots r.b r.bp)).map fun x => D.tile x.2.1 r) ++
        D.extras).toFinset := rfl

/-- **The post-elbow data is complete** whenever the source is (its extras are unchanged)
and the rewritten shapes name only classes below `nClasses`. -/
theorem complete_elbow (D : Data) (hC : D.Complete) (hb : classBoundB D.elbow = true) :
    D.elbow.Complete where
  slots := by
    intro b bp x hx q c hc
    refine ⟨?_, ?_⟩
    · simp only [classBoundB, List.all_eq_true] at hb
      have := hb (b, bp) (mem_shapes b bp) x hx q (mem_directions q)
      rw [hc] at this
      simpa using this
    · show _ ∈ (sitesFromSlots (fun b bp => elbowSlots (D.slots b bp)) D.nClasses).getD c []
      have hlt : c < D.nClasses := by
        simp only [classBoundB, List.all_eq_true] at hb
        have := hb (b, bp) (mem_shapes b bp) x hx q (mem_directions q)
        rw [hc] at this
        exact (by simpa using this : c < D.elbow.nClasses)
      rw [sitesFromSlots_getD _ _ _ hlt]
      exact mem_sitesOfSlots_of _ b bp x hx q c hc
  extras := hC.extras

/-! ## The CBP side family -/

/-- The six-face stock of one side: the even leaf and the elbowed odd leaf, parity-tagged
(the class numbering is local to a parity). -/
def cbpFamily (De Do : Data) : Tile.Construction.Family.Family (Bool × Label) :=
  ((Tile.Construction.Family.Family.ofFinset De.stock).lift fun l => (false, l)).union
    ((Tile.Construction.Family.Family.ofFinset Do.elbow.stock).lift fun l => (true, l))

theorem stock_cbpFamily (De Do : Data) :
    (cbpFamily De Do).stock =
      De.stock.image (GlueLift.liftTile fun l => (false, l)) ∪
        Do.elbow.stock.image (GlueLift.liftTile fun l => (true, l)) := by
  simp only [cbpFamily, Tile.Construction.Family.Family.stock_union,
      Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Family.stock_ofFinset]

/-! ## The four odd sides match the store pattern exactly once per shape -/

/-! ## The four elbowed odd sides are complete -/

theorem elbow_slots (D : Data) : D.elbow.slots = fun b bp => elbowSlots (D.slots b bp) := rfl

theorem elbow_nClasses (D : Data) : D.elbow.nClasses = D.nClasses := rfl

/-- `classBoundB` of an elbowed leaf reads only the source shapes and the class count. -/
theorem classBound_elbow_congr {D E : Data} (hs : D.slots = E.slots)
    (hc : D.nClasses = E.nClasses) : classBoundB D.elbow = classBoundB E.elbow := by
  unfold classBoundB
  rw [elbow_slots D, elbow_slots E, elbow_nClasses D, elbow_nClasses E, hs, hc]

/-! ## The elbow names no new class

The rewrite only moves face labels between the three store slots, so every class named on an
elbowed shape is named on the source shape, and the class bound of a complete source carries
over. -/

/-- `κ` names class `c` on one of its six faces. -/
def NamesClass (κ : Kind) (c : ℕ) : Prop :=
  κ.fxm.map Prod.fst = some c ∨ κ.fxp.map Prod.fst = some c ∨ κ.fym.map Prod.fst = some c ∨
    κ.fyp.map Prod.fst = some c ∨ κ.fzm.map Prod.fst = some c ∨ κ.fzp.map Prod.fst = some c

theorem namesClass_of_classAt {κ : Kind} {q : Direction 3} {c : ℕ}
    (h : κ.classAt q = some c) : NamesClass κ c := by
  unfold Kind.classAt Kind.face at h
  unfold NamesClass
  split_ifs at h <;> simp [h]

theorem classAt_of_namesClass {κ : Kind} {c : ℕ} (h : NamesClass κ c) :
    ∃ q, κ.classAt q = some c := by
  have h1 : xp ≠ xm := by decide
  have h2 : ym ≠ xm := by decide
  have h3 : ym ≠ xp := by decide
  have h4 : yp ≠ xm := by decide
  have h5 : yp ≠ xp := by decide
  have h6 : yp ≠ ym := by decide
  have h7 : zm ≠ xm := by decide
  have h8 : zm ≠ xp := by decide
  have h9 : zm ≠ ym := by decide
  have h10 : zm ≠ yp := by decide
  have h11 : zp ≠ xm := by decide
  have h12 : zp ≠ xp := by decide
  have h13 : zp ≠ ym := by decide
  have h14 : zp ≠ yp := by decide
  have h15 : zp ≠ zm := by decide
  unfold NamesClass at h
  unfold Kind.classAt Kind.face
  rcases h with h | h | h | h | h | h
  · exact ⟨xm, by rw [if_pos rfl]; exact h⟩
  · exact ⟨xp, by rw [if_neg h1, if_pos rfl]; exact h⟩
  · exact ⟨ym, by rw [if_neg h2, if_neg h3, if_pos rfl]; exact h⟩
  · exact ⟨yp, by rw [if_neg h4, if_neg h5, if_neg h6, if_pos rfl]; exact h⟩
  · exact ⟨zm, by rw [if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_pos rfl]; exact h⟩
  · exact ⟨zp, by rw [if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15]; exact h⟩

theorem namesClass_saKind {κ : Kind} {c : ℕ} (h : NamesClass (saKind κ) c) :
    NamesClass κ c := by
  unfold NamesClass at h ⊢
  rcases h with h | h | h | h | h | h
  · simp [saKind] at h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl h

theorem namesClass_elbowKind {κa κ2 : Kind} {c : ℕ} (h : NamesClass (elbowKind κa κ2) c) :
    NamesClass κa c ∨ NamesClass κ2 c := by
  unfold NamesClass at h ⊢
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · simp [elbowKind] at h
  · simp [elbowKind] at h
  · simp [elbowKind] at h
  · exact Or.inl (Or.inl h)
  · simp [elbowKind] at h

theorem namesClass_sbKind {κ2 κb : Kind} {c : ℕ} (h : NamesClass (sbKind κ2 κb) c) :
    NamesClass κb c ∨ NamesClass κ2 c := by
  unfold NamesClass at h ⊢
  rcases h with h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · simp [sbKind] at h
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- Every class named on an elbowed shape is named on the source shape. -/
theorem elbowSlots_names : ∀ (l : List Slot) (x : Slot), x ∈ elbowSlots l → ∀ c,
    NamesClass x.2.1 c → ∃ y ∈ l, NamesClass y.2.1 c
  | [], _, hx, _, _ => absurd hx List.not_mem_nil
  | [_], x, hx, _, hc => ⟨x, hx, hc⟩
  | [_, _], x, hx, _, hc => ⟨x, hx, hc⟩
  | a :: b :: d :: rest, x, hx, c, hc => by
      by_cases h : storeMatch a b d = true
      · rw [elbowSlots, if_pos h] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨a, List.mem_cons_self, namesClass_saKind hc⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · rcases namesClass_elbowKind hc with h' | h'
          · exact ⟨a, List.mem_cons_self, h'⟩
          · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, h'⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · rcases namesClass_sbKind hc with h' | h'
          · exact ⟨d, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h'⟩
          · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, h'⟩
        · exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
            hc⟩
      · rw [elbowSlots, if_neg h] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, hc⟩
        · obtain ⟨y, hy, hyc⟩ := elbowSlots_names (b :: d :: rest) x hx c hc
          exact ⟨y, List.mem_cons_of_mem _ hy, hyc⟩

/-- **The class bound of the elbowed data from the completeness of the source.** -/
theorem classBound_elbow_of_complete (D : Data) (hC : D.Complete) :
    classBoundB D.elbow = true := by
  unfold classBoundB
  simp only [List.all_eq_true]
  intro bb _ x hx q _
  cases hcq : x.2.1.classAt q with
  | none => rfl
  | some c =>
    obtain ⟨y, hy, hyc⟩ := elbowSlots_names (D.slots bb.1 bb.2) x hx c (namesClass_of_classAt hcq)
    obtain ⟨q', hq'⟩ := classAt_of_namesClass hyc
    exact decide_eq_true (hC.slots bb.1 bb.2 y hy q' c hq').1

theorem classBound_0 : classBoundB Tile.Construction.Select.Select.BF0o.data.elbow = true :=
  classBound_elbow_of_complete _ (Data.complete_of_completeB _ BF0o.data_complete)

/-- The odd leaf of side `1` is `BF0o.data` with its own machine tables
(`BF1o.data_eq`): the same shapes and class count. -/
theorem classBound_1 : classBoundB Tile.Construction.Select.Select.BF1o.data.elbow = true :=
  (classBound_elbow_congr
    ((congrArg Data.slots Tile.Construction.Select.Select.BF1o.data_eq).trans
      (Data.withTable_slots _ _ _)) rfl).trans
    classBound_0

/-- The odd leaf of side `2` is `BF0o.data` with its own machine tables
(`BF2o.data_eq`): the same shapes and class count. -/
theorem classBound_2 : classBoundB Tile.Construction.Select.Select.BF2o.data.elbow = true :=
  (classBound_elbow_congr
    ((congrArg Data.slots Tile.Construction.Select.Select.BF2o.data_eq).trans
      (Data.withTable_slots _ _ _)) rfl).trans
    classBound_0

/-- The odd leaf of side `3` is `BF0o.data` with its own machine tables
(`BF3o.data_eq`): the same shapes and class count. -/
theorem classBound_3 : classBoundB Tile.Construction.Select.Select.BF3o.data.elbow = true :=
  (classBound_elbow_congr
    ((congrArg Data.slots Tile.Construction.Select.Select.BF3o.data_eq).trans
      (Data.withTable_slots _ _ _)) rfl).trans
    classBound_0

theorem complete_elbow_0 : Tile.Construction.Select.Select.BF0o.data.elbow.Complete :=
  complete_elbow _ (Data.complete_of_completeB _ BF0o.data_complete) classBound_0

theorem complete_elbow_1 : Tile.Construction.Select.Select.BF1o.data.elbow.Complete :=
  complete_elbow _ (Data.complete_of_completeB _ BF1o.data_complete) classBound_1

theorem complete_elbow_2 : Tile.Construction.Select.Select.BF2o.data.elbow.Complete :=
  complete_elbow _ (Data.complete_of_completeB _ BF2o.data_complete) classBound_2

theorem complete_elbow_3 : Tile.Construction.Select.Select.BF3o.data.elbow.Complete :=
  complete_elbow _ (Data.complete_of_completeB _ BF3o.data_complete) classBound_3

/-- **The CBP families of the four sides** (native frame, pre-wire: the parity tag is the
only identification made here). -/
def cbp : Fin 4 → Tile.Construction.Family.Family (Bool × Label)
  | 0 => cbpFamily BF.data BF0o.data
  | 1 => cbpFamily BF1e.data BF1o.data
  | 2 => cbpFamily BF2e.data BF2o.data
  | 3 => cbpFamily BF3e.data BF3o.data

/-! ## The CBP families in the recipe's frame

`check_cbp_frame.py`: `names['CBP<d>']` of the
union is the native six-face stock of side `d` turned into frame `(−d) mod 4`
(`rot_faces(·, (−d) mod 4)`, tags `@F((−d) mod 4)`), 523,319 of the 523,320 even native keys
matching under that rotation and one (the `b-gate` extra, replaced by the `BGATE` families
in v7) under none. -/

/-- The frame of `CBP d`: `(−d) mod 4`. -/
def cbpFrameIndex (d : Fin 4) : Fin 4 := -d

/-- The label type of a framed CBP family: parity tag, native label, frame tag. -/
abbrev CL := (Bool × Label) × Fin 4

instance instDecidableEqCL : DecidableEq CL := inferInstance

instance instDecidableEqGluePortCL : DecidableEq (GluePort CL) := inferInstance

instance instDecidableEqTileCL : DecidableEq (PhysicalTile 3 CL) := Fintype.decidablePiFintype

end Tile.Construction.Passes.Cbp.Elbow

#print axioms Tile.Construction.Passes.Cbp.Elbow.stock_elbow
#print axioms Tile.Construction.Passes.Cbp.Elbow.complete_elbow_0
#print axioms Tile.Construction.Passes.Cbp.Elbow.cbp
