/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralReaderReceivers
public import Tile.Section4.U4.DelayStructuralStoreReceivers
public import Tile.Checker.RouteTransport

@[expose] public section


/-! The first source-native DELAY station step. The carried/parent cut
supplies the occupancy used by this exact `RouteOK` component. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralReaderRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralReader
open Tile.Section4.U4.DelayStructuralInventory
open Tile.Section4.U4.DelayStructuralReaderReceivers
open Tile.Section4.U4.DelayStructuralStoreReceivers
open Tile.Section4.U4.DelayStructuralStore

/-- Convert one source face-fibre equation and its occupied side faces into
the canonical route check used by the actual pass driver. -/
private theorem localStep_of_fibre (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (occupied : Finset (Position 3))
    (current next : PhysicalMove 3 Label) (out : Direction 3)
    (glue : Label)
    (hpos : nbr current.1 out = next.1)
    (hvacant : next.1 ∉ occupied)
    (hface : current.2 out = some glue)
    (hfibre : delayFamily.fibre out.opposite (some glue) = {next.2})
    (hside : ∀ d, d ≠ out →
      nbr current.1 d ∈ occupied ∨ current.2 d = none) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨current, out, next⟩ := by
  refine ⟨hpos, hvacant, ?_, ?_⟩
  · simp only [indexedIncoming, hface, hpositive, ↓reduceIte]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet) (out.opposite, some glue) t]
    rw [hstock]
    simp only [Prod.fst, Prod.snd]
    rw [← Family.mem_fibre, hfibre]
  · intro d hne
    rcases hside d hne with hblocked | hblank
    · exact Or.inl hblocked
    · exact Or.inr (by simp [indexedIncoming, hblank])

theorem lu_ln_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hparent : pos (-1) 1 0 ∈ occupied)
    (hln : pos 0 1 1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .lu, readerTile μ p s b .lu), xp,
        (readerPos b .ln, readerTile μ p s b .ln)⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change nbr (pos (-1) 1 1) xp = pos 0 1 1
    decide
  · simpa [readerPos] using hln
  · change indexedIncoming S (canonicalIndex S.tileSet)
      (readerTile μ p s b .lu) xp = {readerTile μ p s b .ln}
    have hface : readerTile μ p s b .lu xp =
        some (.north μ (.ln p s 0)) := by simp [readerTile, xp, zm]
    have hop : xp.opposite = xm := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet) (xm, some (.north μ (.ln p s 0))) t]
    rw [hstock]
    simp only [Prod.fst, Prod.snd]
    rw [← Family.mem_fibre, delayFamily_reader_ln_fibre]
    simp [readerTile]
  · intro direction hne
    by_cases hz : direction = zm
    · left
      subst direction
      change nbr (pos (-1) 1 1) zm ∈ occupied
      have hgeom : nbr (pos (-1) 1 1) zm = pos (-1) 1 0 := by decide
      rw [hgeom]
      exact hparent
    · right
      simp [indexedIncoming, readerTile, hne, hz]

/-- The second reader edge uses the other serial LN label; its previous
source cell blocks the back direction. -/
theorem ln_pb_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos (-1) 1 1 ∈ occupied)
    (hpb : pos 1 1 1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .ln, readerTile μ p s b .ln), xp,
        (readerPos b .pb, readerTile μ p s b .pb)⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change nbr (pos 0 1 1) xp = pos 1 1 1
    decide
  · simpa [readerPos] using hpb
  · change indexedIncoming S (canonicalIndex S.tileSet)
      (readerTile μ p s b .ln) xp = {readerTile μ p s b .pb}
    have hface : readerTile μ p s b .ln xp =
        some (.north μ (.ln p s 1)) := by simp [readerTile, xp, xm]
    have hop : xp.opposite = xm := by decide
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte, hop]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet) (xm, some (.north μ (.ln p s 1))) t]
    rw [hstock]
    simp only [Prod.fst, Prod.snd]
    rw [← Family.mem_fibre, delayFamily_reader_pb_fibre]
    simp [readerTile]
  · intro direction hne
    by_cases hxm : direction = xm
    · left
      subst direction
      change nbr (pos 0 1 1) xm ∈ occupied
      have hgeom : nbr (pos 0 1 1) xm = pos (-1) 1 1 := by decide
      rw [hgeom]
      exact hprev
    · right
      simp [indexedIncoming, readerTile, hne, hxm]

/-- The first three actual reader moves are a checked prefix over the
joint DELAY inventory. The later reader, store and return route remains to
be assembled by the pass driver. -/
theorem reader_prefix3_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hparent : pos (-1) 1 0 ∈ occupied)
    (hln : pos 0 1 1 ∉ occupied)
    (hpb : pos 1 1 1 ∉ occupied) :
    RouteOK S (canonicalIndex S.tileSet) occupied
      [(readerPos b .lu, readerTile μ p s b .lu),
       (readerPos b .ln, readerTile μ p s b .ln),
       (readerPos b .pb, readerTile μ p s b .pb)] := by
  let lu : PhysicalMove 3 Label :=
    (readerPos b .lu, readerTile μ p s b .lu)
  let ln : PhysicalMove 3 Label :=
    (readerPos b .ln, readerTile μ p s b .ln)
  let pb : PhysicalMove 3 Label :=
    (readerPos b .pb, readerTile μ p s b .pb)
  have hluPos : lu.1 = pos (-1) 1 1 := rfl
  have hluMem : lu.1 ∈ insert lu.1 occupied := Finset.mem_insert_self _ _
  have hpb' : pos 1 1 1 ∉ insert lu.1 occupied := by
    simp [hluPos, hpb] <;> decide
  change (∃ out, LocalStepOK S (canonicalIndex S.tileSet) occupied
    ⟨lu, out, ln⟩) ∧
    (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
      (insert lu.1 occupied) ⟨ln, out, pb⟩) ∧ True
  exact ⟨⟨xp, lu_ln_localStep S hstock hpositive μ p s b occupied hparent hln⟩,
    ⟨⟨xp, ln_pb_localStep S hstock hpositive μ p s b (insert lu.1 occupied)
      (by simpa [hluPos] using hluMem) hpb'⟩, trivial⟩⟩

theorem pb_bl_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos 0 1 1 ∈ occupied)
    (hbl : pos 1 1 0 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .pb, readerTile μ p s b .pb), zm,
        (readerPos b .bl, readerTile μ p s b .bl)⟩ := by
  apply localStep_of_fibre S hstock hpositive occupied
    (readerPos b .pb, readerTile μ p s b .pb)
    (readerPos b .bl, readerTile μ p s b .bl) zm (.north μ (.bi p s))
  · change nbr (pos 1 1 1) zm = pos 1 1 0
    decide
  · simpa [readerPos] using hbl
  · simp [readerTile, zm, xm]
  · simpa [readerTile, show zm.opposite = zp by decide] using
      delayFamily_reader_bl_fibre μ p s
  · intro d hne
    by_cases hxm : d = xm
    · left
      subst d
      change nbr (pos 1 1 1) xm ∈ occupied
      have hgeom : nbr (pos 1 1 1) xm = pos 0 1 1 := by decide
      rw [hgeom]
      exact hprev
    · right
      simp [readerTile, hne, hxm]

theorem bl_en_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos 1 1 1 ∈ occupied)
    (hen : pos 2 1 0 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .bl, readerTile μ p s b .bl), xp,
        (readerPos b .en, readerTile μ p s b .en)⟩ := by
  apply localStep_of_fibre S hstock hpositive occupied
    (readerPos b .bl, readerTile μ p s b .bl)
    (readerPos b .en, readerTile μ p s b .en) xp (.north μ (.cp p s))
  · change nbr (pos 1 1 0) xp = pos 2 1 0
    decide
  · simpa [readerPos] using hen
  · simp [readerTile, xp, zp]
  · simpa [readerTile, show xp.opposite = xm by decide] using
      delayFamily_reader_en_fibre μ p s
  · intro d hne
    by_cases hzp : d = zp
    · left
      subst d
      change nbr (pos 1 1 0) zp ∈ occupied
      have hgeom : nbr (pos 1 1 0) zp = pos 1 1 1 := by decide
      rw [hgeom]
      exact hprev
    · right
      simp [indexedIncoming, readerTile, hne, hzp]

/-- The unchosen reader branch is occupied by the carried read guard. -/
theorem en_branch_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos 1 1 0 ∈ occupied)
    (hguard : pos 2 (if b then 0 else 2) 0 ∈ occupied)
    (hbranch : readerPos b .branch ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .en, readerTile μ p s b .en),
        (if b then yp else ym),
        (readerPos b .branch, readerTile μ p s b .branch)⟩ := by
  apply localStep_of_fibre S hstock hpositive occupied
    (readerPos b .en, readerTile μ p s b .en)
    (readerPos b .branch, readerTile μ p s b .branch)
    (if b then yp else ym) (.north μ (.branch p s b))
  · change nbr (pos 2 1 0) (if b then yp else ym) =
      pos 2 (branchY b) 0
    cases b <;> decide
  · exact hbranch
  · cases b <;> simp [readerTile, ym, yp, xm]
  · simpa [readerTile, show (if b then yp else ym).opposite =
      (if b then ym else yp) by cases b <;> decide] using
      delayFamily_reader_branch_fibre μ p s b
  · intro d hne
    by_cases hxm : d = xm
    · left
      subst d
      change nbr (pos 2 1 0) xm ∈ occupied
      have hgeom : nbr (pos 2 1 0) xm = pos 1 1 0 := by decide
      rw [hgeom]
      exact hprev
    · by_cases hother : d = (if b then ym else yp)
      · left
        subst d
        have hgeom : nbr (readerPos b .en) (if b then ym else yp) =
            pos 2 (if b then 0 else 2) 0 := by cases b <;> decide
        rw [hgeom]
        exact hguard
      · right
        cases b with
        | false =>
            have hne' : d ≠ ym := by simpa using hne
            have hother' : d ≠ yp := by simpa using hother
            simp [readerTile, hxm, hne', hother']
        | true =>
            have hne' : d ≠ yp := by simpa using hne
            have hother' : d ≠ ym := by simpa using hother
            simp [readerTile, hxm, hne', hother']

/-- The selected branch turns west into its return cell. -/
theorem branch_back_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : pos 2 1 0 ∈ occupied)
    (hback : readerPos b .branchBack ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .branch, readerTile μ p s b .branch), xm,
        (readerPos b .branchBack, readerTile μ p s b .branchBack)⟩ := by
  apply localStep_of_fibre S hstock hpositive occupied
    (readerPos b .branch, readerTile μ p s b .branch)
    (readerPos b .branchBack, readerTile μ p s b .branchBack)
    xm (.north μ (.q p s b))
  · change nbr (pos 2 (branchY b) 0) xm = pos 1 (branchY b) 0
    cases b <;> decide
  · exact hback
  · cases b <;> simp [readerTile, xm, ym, yp]
  · simpa [readerTile, show xm.opposite = xp by decide] using
      delayFamily_reader_branchBack_fibre μ p s b
  · intro d hne
    by_cases hother : d = (if b then ym else yp)
    · left
      subst d
      have hgeom : nbr (readerPos b .branch) (if b then ym else yp) =
          pos 2 1 0 := by cases b <;> decide
      rw [hgeom]
      exact hprev
    · right
      cases b with
      | false =>
          have hne' : d ≠ xm := by simpa using hne
          have hother' : d ≠ yp := by simpa using hother
          simp [readerTile, hne', hother']
      | true =>
          have hne' : d ≠ xm := by simpa using hne
          have hother' : d ≠ ym := by simpa using hother
          simp [readerTile, hne', hother']

/-- The return cell turns away from the selected branch. -/
theorem back_low_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : readerPos b .branch ∈ occupied)
    (hlow : readerPos b .branchLow ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .branchBack, readerTile μ p s b .branchBack),
        (if b then yp else ym),
        (readerPos b .branchLow, readerTile μ p s b .branchLow)⟩ := by
  apply localStep_of_fibre S hstock hpositive occupied
    (readerPos b .branchBack, readerTile μ p s b .branchBack)
    (readerPos b .branchLow, readerTile μ p s b .branchLow)
    (if b then yp else ym) (.north μ (.d p s b))
  · change nbr (pos 1 (branchY b) 0) (if b then yp else ym) =
      pos 1 (if b then 3 else -1) 0
    cases b <;> decide
  · exact hlow
  · cases b <;> simp [readerTile, xm, xp, ym, yp]
  · simpa [readerTile, show (if b then yp else ym).opposite =
      (if b then ym else yp) by cases b <;> decide] using
      delayFamily_reader_branchLow_fibre μ p s b
  · intro d hne
    by_cases hxp : d = xp
    · left
      subst d
      have hgeom : nbr (readerPos b .branchBack) xp =
          readerPos b .branch := by cases b <;> decide
      rw [hgeom]
      exact hprev
    · right
      cases b with
      | false =>
          have hne' : d ≠ ym := by simpa using hne
          simp [readerTile, hxp, hne']
      | true =>
          have hne' : d ≠ yp := by simpa using hne
          simp [readerTile, hxp, hne']

/-- The last reader cell enters the native store at its source start. -/
theorem low_store_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hprev : readerPos b .branchBack ∈ occupied)
    (hstart : pos 0 (sourceStartY b) 0 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .branchLow, readerTile μ p s b .branchLow), xm,
        (pos 0 (sourceStartY b) 0, startTile μ p s b)⟩ := by
  apply localStep_of_fibre S hstock hpositive occupied
    (readerPos b .branchLow, readerTile μ p s b .branchLow)
    (pos 0 (sourceStartY b) 0, startTile μ p s b)
    xm (.north μ (.sa p s b))
  · change nbr (pos 1 (if b then 3 else -1) 0) xm =
      pos 0 (sourceStartY b) 0
    cases b <;> decide
  · exact hstart
  · cases b <;> simp [readerTile, xm, ym, yp]
  · simpa [readerTile, show xm.opposite = xp by decide] using
      delayFamily_store_sa_fibre μ p s b
  · intro d hne
    by_cases hother : d = (if b then ym else yp)
    · left
      subst d
      have hgeom : nbr (readerPos b .branchLow) (if b then ym else yp) =
          readerPos b .branchBack := by cases b <;> decide
      rw [hgeom]
      exact hprev
    · right
      cases b with
      | false =>
          have hne' : d ≠ xm := by simpa using hne
          have hother' : d ≠ yp := by simpa using hother
          simp [readerTile, hne', hother']

      | true =>
          have hne' : d ≠ xm := by simpa using hne
          have hother' : d ≠ ym := by simpa using hother
          simp [readerTile, hne', hother']

/-- The actual reader sequence through the first native store tile. -/
def readerStoreRoute (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  [(readerPos b .lu, readerTile μ p s b .lu),
   (readerPos b .ln, readerTile μ p s b .ln),
   (readerPos b .pb, readerTile μ p s b .pb),
   (readerPos b .bl, readerTile μ p s b .bl),
   (readerPos b .en, readerTile μ p s b .en),
   (readerPos b .branch, readerTile μ p s b .branch),
   (readerPos b .branchBack, readerTile μ p s b .branchBack),
   (readerPos b .branchLow, readerTile μ p s b .branchLow),
   (pos 0 (sourceStartY b) 0, startTile μ p s b)]

/-- The exact reader entry route, including its native store start. -/
theorem readerStore_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (occupied : Finset (Position 3))
    (hparent : pos (-1) 1 0 ∈ occupied)
    (hguard : pos 2 (if b then 0 else 2) 0 ∈ occupied)
    (hreaderVac : ∀ r : Role, readerPos b r ∉ occupied)
    (hstartVac : pos 0 (sourceStartY b) 0 ∉ occupied) :
    RouteOK S (canonicalIndex S.tileSet) occupied
      (readerStoreRoute μ p s b) := by
  have hln := hreaderVac .ln
  have hpb := hreaderVac .pb
  have hbl := hreaderVac .bl
  have hen := hreaderVac .en
  have hbranch := hreaderVac .branch
  have hback := hreaderVac .branchBack
  have hlow := hreaderVac .branchLow
  simp only [readerStoreRoute, RouteOK]
  refine ⟨⟨xp, lu_ln_localStep S hstock hpositive μ p s b occupied hparent hln⟩,
    ⟨⟨xp, ln_pb_localStep S hstock hpositive μ p s b _ ?_ ?_⟩,
    ⟨⟨zm, pb_bl_localStep S hstock hpositive μ p s b _ ?_ ?_⟩,
    ⟨⟨xp, bl_en_localStep S hstock hpositive μ p s b _ ?_ ?_⟩,
    ⟨⟨if b then yp else ym,
      en_branch_localStep S hstock hpositive μ p s b _ ?_ ?_ ?_⟩,
    ⟨⟨xm, branch_back_localStep S hstock hpositive μ p s b _ ?_ ?_⟩,
    ⟨⟨if b then yp else ym,
      back_low_localStep S hstock hpositive μ p s b _ ?_ ?_⟩,
    ⟨⟨xm, low_store_localStep S hstock hpositive μ p s b _ ?_ ?_⟩,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals
    simp only [Finset.mem_insert]
    cases b <;> simp_all [readerPos, branchY, sourceStartY, pos]

#check readerStore_route
#print axioms readerStore_route

#check low_store_localStep
#print axioms low_store_localStep
#check lu_ln_localStep
#print axioms lu_ln_localStep
#check ln_pb_localStep
#print axioms ln_pb_localStep
#check reader_prefix3_route
#print axioms reader_prefix3_route
#check pb_bl_localStep
#print axioms pb_bl_localStep
#check bl_en_localStep
#print axioms bl_en_localStep
#check en_branch_localStep
#print axioms en_branch_localStep

end Tile.Section4.U4.DelayStructuralReaderRoute
