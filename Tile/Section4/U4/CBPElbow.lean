/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Inventory
public import Tile.Section4.U4.Frames
public import Tile.Section4.Round3.PassDriverSelectBase
public import Tile.Section4.Round3.PassDriverBF0oGenerated
public import Tile.Section4.Round3.PassDriverBF1oGenerated
public import Tile.Section4.Round3.PassDriverBF2oGenerated
public import Tile.Section4.Round3.PassDriverBF3oGenerated
public import Tile.Section4.Round3.PassDriverBFGenerated
public import Tile.Section4.Round3.PassDriverBF1eGenerated
public import Tile.Section4.Round3.PassDriverBF2eGenerated
public import Tile.Section4.Round3.PassDriverBF3eGenerated
public import Tile.Section4.Round3.PassDriverBF0oCertificate
public import Tile.Section4.Round3.PassDriverBF1oCertificate
public import Tile.Section4.Round3.PassDriverBF2oCertificate
public import Tile.Section4.Round3.PassDriverBF3oCertificate
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated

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

The Lean odd station data (`PassDriverSelect.BF<d>o.data`) is the pre-elbow stock:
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

namespace Tile.Section4.U4.CBPElbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Section4.Round3.PassDriverSelect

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
def _root_.Tile.Section4.Round3.PassDriverSelect.Data.elbow (D : Data) : Data :=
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
def cbpFamily (De Do : Data) : Family (Bool × Label) :=
  ((Family.ofFinset De.stock).lift fun l => (false, l)).union
    ((Family.ofFinset Do.elbow.stock).lift fun l => (true, l))

theorem stock_cbpFamily (De Do : Data) :
    (cbpFamily De Do).stock =
      De.stock.image (GlueLift.liftTile fun l => (false, l)) ∪
        Do.elbow.stock.image (GlueLift.liftTile fun l => (true, l)) := by
  simp only [cbpFamily, Family.stock_union, Family.stock_lift, Family.stock_ofFinset]

theorem parity_lift_injective (b : Bool) : Function.Injective fun l : Label => (b, l) :=
  fun _ _ h => (Prod.mk.inj h).2

/-- A fibre of the side family at an even-tagged port is the lifted even-leaf fibre. -/
theorem fibre_cbpFamily_even (De Do : Data) (e : Direction 3) (l : Label) :
    (cbpFamily De Do).fibre e (some (false, l)) =
      ((Family.ofFinset De.stock).fibre e (some l)).image (GlueLift.liftTile fun l => (false, l)) := by
  have h1 := Family.fibre_lift (fun l : Label => (false, l)) (parity_lift_injective false)
    (Family.ofFinset De.stock) e (some l)
  have h2 := Family.fibre_lift_eq_empty (fun l : Label => (true, l))
    (Family.ofFinset Do.elbow.stock) e (p := some (false, l)) (by
      rintro (_ | l₀) h
      · simp at h
      · simp at h)
  rw [cbpFamily, Family.fibre_union, Option.map_some] at *
  rw [h1, h2, Finset.union_empty]

/-- A fibre of the side family at an odd-tagged port is the lifted elbowed odd-leaf fibre. -/
theorem fibre_cbpFamily_odd (De Do : Data) (e : Direction 3) (l : Label) :
    (cbpFamily De Do).fibre e (some (true, l)) =
      ((Family.ofFinset Do.elbow.stock).fibre e (some l)).image
        (GlueLift.liftTile fun l => (true, l)) := by
  have h1 := Family.fibre_lift (fun l : Label => (true, l)) (parity_lift_injective true)
    (Family.ofFinset Do.elbow.stock) e (some l)
  have h2 := Family.fibre_lift_eq_empty (fun l : Label => (false, l))
    (Family.ofFinset De.stock) e (p := some (true, l)) (by
      rintro (_ | l₀) h
      · simp at h
      · simp at h)
  rw [cbpFamily, Family.fibre_union, Option.map_some] at *
  rw [h1, h2, Finset.empty_union]

/-! ## The four odd sides match the store pattern exactly once per shape -/

theorem storeMatches_unique_0 :
    ∀ b bp, storeMatches (Tile.Section4.Round3.PassDriverSelect.BF0o.data.slots b bp) = 1 := by
  decide +kernel

theorem storeMatches_unique_1 :
    ∀ b bp, storeMatches (Tile.Section4.Round3.PassDriverSelect.BF1o.data.slots b bp) = 1 := by
  decide +kernel

theorem storeMatches_unique_2 :
    ∀ b bp, storeMatches (Tile.Section4.Round3.PassDriverSelect.BF2o.data.slots b bp) = 1 := by
  decide +kernel

theorem storeMatches_unique_3 :
    ∀ b bp, storeMatches (Tile.Section4.Round3.PassDriverSelect.BF3o.data.slots b bp) = 1 := by
  decide +kernel

/-! ## The four elbowed odd sides are complete -/

theorem classBound_0 : classBoundB Tile.Section4.Round3.PassDriverSelect.BF0o.data.elbow = true := by
  decide +kernel

theorem classBound_1 : classBoundB Tile.Section4.Round3.PassDriverSelect.BF1o.data.elbow = true := by
  decide +kernel

theorem classBound_2 : classBoundB Tile.Section4.Round3.PassDriverSelect.BF2o.data.elbow = true := by
  decide +kernel

theorem classBound_3 : classBoundB Tile.Section4.Round3.PassDriverSelect.BF3o.data.elbow = true := by
  decide +kernel

theorem complete_elbow_0 : Tile.Section4.Round3.PassDriverSelect.BF0o.data.elbow.Complete :=
  complete_elbow _ (Data.complete_of_completeB _ BF0o.data_complete) classBound_0

theorem complete_elbow_1 : Tile.Section4.Round3.PassDriverSelect.BF1o.data.elbow.Complete :=
  complete_elbow _ (Data.complete_of_completeB _ BF1o.data_complete) classBound_1

theorem complete_elbow_2 : Tile.Section4.Round3.PassDriverSelect.BF2o.data.elbow.Complete :=
  complete_elbow _ (Data.complete_of_completeB _ BF2o.data_complete) classBound_2

theorem complete_elbow_3 : Tile.Section4.Round3.PassDriverSelect.BF3o.data.elbow.Complete :=
  complete_elbow _ (Data.complete_of_completeB _ BF3o.data_complete) classBound_3

/-- **The CBP families of the four sides** (native frame, pre-wire: the parity tag is the
only identification made here). -/
def cbp : Fin 4 → Family (Bool × Label)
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

/-- **The CBP family of side `d` in the recipe's frame**, over `(Bool × Label) × Fin 4`. -/
def cbpFrame (d : Fin 4) : Family CL :=
  ((cbp d).lift (FrameAction.tag0 (Bool × Label))).frame (FrameAction.standard (Bool × Label))
    (cbpFrameIndex d)

theorem stock_cbpFrame (d : Fin 4) :
    (cbpFrame d).stock = (cbp d).stock.image (Family.sideTile (Bool × Label) (cbpFrameIndex d)) := by
  first
  | exact Family.stock_frame_tag0 _ _
  | convert Family.stock_frame_tag0 (cbp d) (cbpFrameIndex d)

/-- The fibre of `CBP d` at a label of its own frame is the side image of the native fibre at
the pulled-back face. -/
theorem fibre_cbpFrame (d : Fin 4) (e : Direction 3) (l : Bool × Label) :
    (cbpFrame d).fibre e (some (l, cbpFrameIndex d)) =
      ((cbp d).fibre ((Tile.Section4.Round3.QT.rhoPow (cbpFrameIndex d).val).inverse.rotateDirection e)
        (some l)).image (Family.sideTile (Bool × Label) (cbpFrameIndex d)) := by
  first
  | exact Family.fibre_frame_tag0 _ _ _ _
  | convert Family.fibre_frame_tag0 (cbp d) (cbpFrameIndex d) e l

/-- The fibre of `CBP d` at a label of another frame is empty. -/
theorem fibre_cbpFrame_ne (d : Fin 4) (e : Direction 3) (l : Bool × Label) (j : Fin 4)
    (hj : j ≠ cbpFrameIndex d) : (cbpFrame d).fibre e (some (l, j)) = ∅ := by
  first
  | exact Family.fibre_frame_tag0_ne _ _ _ _ _ hj
  | convert Family.fibre_frame_tag0_ne (cbp d) (cbpFrameIndex d) e l j hj

end Tile.Section4.U4.CBPElbow

#print axioms Tile.Section4.U4.CBPElbow.fibre_cbpFrame
#print axioms Tile.Section4.U4.CBPElbow.storeMatches_unique_0
#print axioms Tile.Section4.U4.CBPElbow.stock_elbow
#print axioms Tile.Section4.U4.CBPElbow.complete_elbow_0
#print axioms Tile.Section4.U4.CBPElbow.fibre_cbpFamily_odd
#print axioms Tile.Section4.U4.CBPElbow.cbp
