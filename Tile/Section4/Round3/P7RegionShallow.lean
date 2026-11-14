/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P7RegionOwned
public import Tile.Section4.Round3.R5LaneExtra
public import Tile.Section4.Round3.P7RegionBounds
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.PNat.Notation
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Mathlib.Data.Nat.Bits
import all Init.Data.Int.DivMod.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Mathlib.Data.Nat.BinaryRec
import all Mathlib.Order.Bounds.Defs
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Logic.Function.Iterate
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Hom.Defs
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Init.Classical
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.Nat.Log2
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Abs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Int.Order.Basic
import all Init.Util
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# The shallow part of the region P7 reads (chain height `y ≤ 8`)

At chain height `y ≤ 8` (receiver depth `≤ 122`) the sender's TDN_12 landing
and the intake share the receiver's band.  Against the delivery footprints of
`R5ServiceSeam` (the real TDN_12 landing `landCells`, even parity, which hands
off to the odd Q6SER), for every word of the row length `C + 2`:

* **Q6SER cells** (`q6_mem_intake`: every odd Q6SER schedule cell is an intake
  cell of its word) meet a landing cell only at a read guard
  (`q6_land_guard`, from `land_intake_guard`); the guards are the handoff's
  (the source analysis, `SpatialOwner.handoff`).
* **Chain cells** (the working reset `P`, `Q6RET`, `Q6SEAL`: `chainIdx`) meet no
  landing cell at all (`chain_not_land`, finite check `chainTdnOK` over the
  chain templates and the TDN piece templates with the slot constraints), no
  read guard (`chain_not_guard`) and no gate/reader cell (`chain_not_port`).
* **`drpStop`** is a landing cell of every delivery (`drpStop_mem_land`: the
  TDN_12 head marker `(-1,25,-3)` at slot `|w|`), not a guard
  (`drpStop_not_guard`): the sender's.

So the static owner assignment `laneOwner` (guard → handoff of `e`, landing →
sender `e.1`, otherwise the destination) gives every cell the intake writes a
destination or handoff owner (`q6_owner`, `chain_owner`), and `drpStop` the
sender (`drpStop_owner`).  The guard part is stated against the
`SpatialOwner` interface only (`carve`: the handoff block of `e` owns the
guards), independent of how stage 2 realises it.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P7RegionShallow

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Tile3 SpatialOwner Model)
open Tile.Section4.Round3.R5ServiceInstallLayout (destination)
open Tile.Section4.Round3.PassDriverTdnKSep (Kind kinds kCells slotOK mem_kinds)
open Tile.Section4.Round3.PassDriverTdnKPass (cAt consumerBase slot)
open Tile.Section4.Round3.R5ServiceSeam (recvCell recvCell_injective landCells intakeCells
  guardCells land_intake_guard cAt_consumer_coords cp_coords qGeo geo_odd isGuard)
open Tile.Section4.Round3.ProbeScheduleIdx (chainIdx IdxEntry)
open Tile.Section4.Round3.Q6serGen (CKind chainTmpl)
open Tile.Section4.Round3.R5LaneExtra (keyPos mem_chainRouteIdx mtail_parts qtail_parts
  wtail_parts)

/-! ## 1. Chain cells against the TDN landing -/

/-- The chain piece kinds. -/
def allK : List CKind := [.P, .F, .M, .HE, .Q, .TC, .W, .HS, .X]

theorem mem_allK (K : CKind) : K ∈ allK := by cases K <;> simp [allK]

/-- A chain template cell and a TDN template cell at the same consumer-frame
height and depth, with `x` congruent mod `32`. -/
def tdnMatch (t : ℤ × ℤ × ℤ × ℕ) (c : PassDriverTDNPieceGenerated.Cell) : Bool :=
  decide (t.2.1 = c.2.1 - 17 ∧ t.2.2.1 = c.2.2 + 7 ∧ (t.1 - c.1) % 32 = 0)

/-- The only matching pairs, by piece and TDN kind (each excluded by the
column and slot constraints in `chain_not_tdn`). -/
def pairSafe : CKind → Kind → (ℤ × ℤ × ℤ × ℕ) → PassDriverTDNPieceGenerated.Cell → Bool
  | .P, .segW, t, c => decide (t.1 - c.1 = -32)
  | .P, .st _, t, c => decide (t.1 = c.1)
  | .F, .head, t, c => decide (t.1 - c.1 = 32)
  | .M, .head, t, c => decide (t.1 - c.1 = 32)
  | _, _, _, _ => false

/-- **The finite chain/TDN check.** -/
def chainTdnOK : Bool :=
  allK.all fun K => (chainTmpl K).all fun t => [false, true].all fun p =>
    kinds.all fun κ => (kCells p κ).all fun c => !tdnMatch t c || pairSafe K κ t c

theorem chainTdnOK_true : chainTdnOK = true := by decide +kernel

/-- Chain cells at a read-guard height/depth or a port cell's, with the right
`x` residue: none. -/
def chainGuardOK : Bool :=
  allK.all fun K => (chainTmpl K).all fun t =>
    !decide ((t.2.1 = 0 ∨ t.2.1 = 2) ∧ t.2.2.1 = 0 ∧ (t.1 - 2) % 32 = 0) &&
      !decide (t.2.1 = 1 ∧ (t.2.2.1 = 0 ∨ t.2.2.1 = 1) ∧ (t.1 + 1) % 32 = 0)

theorem chainGuardOK_true : chainGuardOK = true := by decide +kernel

/-- A chain cell in piece coordinates. -/
theorem chain_cell (C M : ℕ) {x : IdxEntry} (hx : x ∈ chainIdx C M) :
    ∃ part : CKind × ℤ, ∃ t ∈ chainTmpl part.1, x.1 = (32 * part.2 + t.1, t.2.1, t.2.2.1) ∧
      (part.1 = .P → part.2 = C + 2) ∧ (part.1 = .F → part.2 = C + 1) ∧
      (part.1 = .M → 0 ≤ part.2) ∧ part.1 ≠ .X := by
  obtain ⟨part, hp, t, ht, he1⟩ := mem_chainRouteIdx _ x hx
  refine ⟨part, t, ht, he1, ?_⟩
  simp only [List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | rfl | hM | hQ | hW
  · exact ⟨fun _ => rfl, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨(fun h => nomatch h), fun _ => rfl, (fun h => nomatch h), (fun h => nomatch h)⟩
  · rcases mtail_parts C part hM with ⟨hk, hc⟩ | hk <;> rw [hk]
    · exact ⟨(fun h => nomatch h), (fun h => nomatch h), fun _ => hc, (fun h => nomatch h)⟩
    · exact ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩
  · rcases qtail_parts C 2 part hQ with hk | hk <;> rw [hk] <;>
      exact ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩
  · rcases wtail_parts M C part hW with hk | hk <;> rw [hk] <;>
      exact ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩

/-- **No chain cell is a TDN cell** of a row of length `C + 2` (any parity, any
piece at an admissible slot). -/
theorem chain_not_tdn (C M : ℕ) {x : IdxEntry} (hx : x ∈ chainIdx C M) (p : Bool) (κ : Kind)
    {c : PassDriverTDNPieceGenerated.Cell} (hc : c ∈ kCells p κ) (k : ℕ)
    (hk : slotOK (C + 1) k κ) :
    keyPos x.1 ≠ cAt (consumerBase (C + 1)) (slot c k) := by
  intro heq
  obtain ⟨part, t, ht, he1, hP, hF, hM, hX⟩ := chain_cell C M hx
  obtain ⟨hx0, hy0, hz0⟩ := cAt_consumer_coords (C + 1) k c
  have e0 := congrFun heq 0
  have e1 := congrFun heq 1
  have e2 := congrFun heq 2
  rw [hx0] at e0; rw [hy0] at e1; rw [hz0] at e2
  simp only [R5LaneExtra.keyPos_0, R5LaneExtra.keyPos_1, R5LaneExtra.keyPos_2, he1] at e0 e1 e2
  have hm : tdnMatch t c = true := by
    simp only [tdnMatch, decide_eq_true_eq]
    refine ⟨by omega, by omega, by omega⟩
  have hs : pairSafe part.1 κ t c = true := by
    have h := chainTdnOK_true
    simp only [chainTdnOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h part.1 (mem_allK _) t ht p (by cases p <;> simp) κ (mem_kinds κ) c hc with h | h
    · rw [hm] at h; cases h
    · exact h
  obtain ⟨K, col⟩ := part
  simp only at hP hF hM hs e0
  cases K <;> cases κ <;> simp only [pairSafe, decide_eq_true_eq, reduceCtorEq] at hs <;>
    simp only [slotOK] at hk <;> simp only [true_implies, reduceCtorEq, false_implies] at hP hF hM <;>
    omega

/-- **No chain cell is a landing cell** of the edge's delivery, for any word of
the row length and either parity. -/
theorem chain_not_land (n : ℕ) (e : Edge) (C M : ℕ) {x : IdxEntry} (hx : x ∈ chainIdx C M)
    (p : Bool) {v : List Bool} (hv : v.length = C + 2) :
    recvCell n e (keyPos x.1) ∉ landCells n e p v := by
  rintro ⟨b, w, rfl, κ, k, c, hc, ⟨hk, -⟩, hy⟩
  have hw : w.length = C + 1 := by simp only [List.length_cons] at hv; omega
  have h := recvCell_injective n e hy
  rw [hw] at h hk
  exact chain_not_tdn C M hx p κ hc k hk h

/-- **No chain cell is a read guard** of the edge. -/
theorem chain_not_guard (n : ℕ) (e : Edge) (C M : ℕ) {x : IdxEntry} (hx : x ∈ chainIdx C M)
    (L : ℕ) : recvCell n e (keyPos x.1) ∉ guardCells n e L := by
  rintro ⟨j, -, g, hg, hy⟩
  have h := recvCell_injective n e hy
  obtain ⟨part, t, ht, he1, -⟩ := chain_cell C M hx
  obtain ⟨hc0, hc1, hc2⟩ := cp_coords (j : ℤ) g
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  rw [hc0] at e0; rw [hc1] at e1; rw [hc2] at e2
  simp only [R5LaneExtra.keyPos_0, R5LaneExtra.keyPos_1, R5LaneExtra.keyPos_2, he1] at e0 e1 e2
  have hgv : g = ((2 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ g = ((2 : ℤ), (2 : ℤ), (0 : ℤ)) := by
    unfold isGuard at hg
    simpa using hg
  have hck := chainGuardOK_true
  simp only [chainGuardOK, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hck
  have := (hck part.1 (mem_allK _) t ht).1
  rcases hgv with rfl | rfl <;> simp only at e0 e1 e2 <;> exact this ⟨by omega, by omega, by omega⟩

/-- **No chain cell is a gate or reader cell** (`R5LaneR5.laneCell = recvCell`). -/
theorem chain_not_port (C M : ℕ) {x : IdxEntry} (hx : x ∈ chainIdx C M) :
    ¬ (keyPos x.1 0 = -1 ∧ keyPos x.1 1 = 1 ∧ (keyPos x.1 2 = 0 ∨ keyPos x.1 2 = 1)) := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨part, t, ht, he1, -⟩ := chain_cell C M hx
  simp only [R5LaneExtra.keyPos_0, R5LaneExtra.keyPos_1, R5LaneExtra.keyPos_2, he1] at h0 h1 h2
  have hck := chainGuardOK_true
  simp only [chainGuardOK, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hck
  exact (hck part.1 (mem_allK _) t ht).2 ⟨h1, h2, by omega⟩

/-! ## 2. Q6SER cells against the TDN landing -/

/-- **Every odd Q6SER schedule cell is an intake cell of its word.** -/
theorem q6_mem_intake (n : ℕ) (e : Edge) {S' : System 3 Q6serGen.Label} (C : ℕ) (b : Bool)
    (w : List Bool) (hlen : w.length = C + 1) {pl : S'.Placement}
    (hpl : pl ∈ Q6serChainMaterial.qSchedule S' C (b :: w)) :
    recvCell n e pl.position ∈ intakeCells n e true (b :: w) := by
  obtain ⟨t, ht, q, hq, hpos⟩ := Q6serChainMaterial.qSchedule_geometry hpl
  have hlt := PassDriverQ6ser.q6serDriver.stations_length_lt _ _ t ht
  obtain ⟨hg, hgb⟩ := geo_odd t.1 t.2.1
  simp only [List.length_cons] at hlt
  have hcol : ((C : ℤ) + 1 - t.2.2.length) = ((C + 1 - t.2.2.length : ℕ) : ℤ) := by omega
  rw [hcol] at hpos
  have hq6 := R5ServiceSeam.station_bit _ _ (b :: w) t ht
  simp only [List.length_cons, Nat.add_sub_cancel] at hq6
  refine ⟨C + 1 - t.2.2.length, by simp only [List.length_cons]; omega, _, hg, ?_, q,
    by simpa [qGeo, Q6serChainMaterial.qgCells] using hq, by rw [hpos]⟩
  rw [hgb, ← hq6, hlen]

/-- **A Q6SER cell on a landing cell is a read guard** (even landing, odd
intake, any two words of the row length). -/
theorem q6_land_guard (n : ℕ) (e : Edge) {S' : System 3 Q6serGen.Label} (C : ℕ) (b : Bool)
    (w : List Bool) (hlen : w.length = C + 1) {pl : S'.Placement}
    (hpl : pl ∈ Q6serChainMaterial.qSchedule S' C (b :: w)) {v : List Bool}
    (hv : v.length = C + 2) (h : recvCell n e pl.position ∈ landCells n e false v) :
    recvCell n e pl.position ∈ guardCells n e (C + 2) := by
  have h2 := q6_mem_intake n e C b w hlen hpl
  have hl : (b :: w).length = v.length := by simp [hlen, hv]
  have := land_intake_guard n e false hl h h2
  rwa [hv] at this

/-! ### Same-parity odd landing: a local table mismatch

The opposite-parity hypothesis in `land_intake_guard` matters. The odd TDN
station has a cell meeting odd Q6SER geometry 0 outside either read guard.
This witnesses the failure of the proposed parity-independent template check;
it does not assert that both entries occur in one reachable delivered-word run.
-/

/-- A concrete odd-TDN/odd-Q6 template overlap outside the guards. With row
last-column index 1, false-bit station slot 0 meets consumer column 1 at `(31,-1,2)`.
Every membership and coordinate here is checked against the actual tables. -/
theorem odd_sameParity_overlap :
    ((-1 : ℤ), (16 : ℤ), (-5 : ℤ)) ∈ kCells true (.st false) ∧
    ((-1 : ℤ), (-1 : ℤ), (2 : ℤ)) ∈ qGeo true 0 ∧
    slotOK 1 0 (.st false) ∧
    cAt (consumerBase 1) (slot ((-1 : ℤ), (16 : ℤ), (-5 : ℤ)) 0) =
      PassDriverChain.cp 1 ((-1 : ℤ), (-1 : ℤ), (2 : ℤ)) ∧
    isGuard ((-1 : ℤ), (-1 : ℤ), (2 : ℤ)) = false := by
  refine ⟨by decide +kernel, by decide +kernel, Nat.zero_le 1, ?_, by decide +kernel⟩
  ext i
  fin_cases i <;> rfl

/-- The same local mismatch persists under every edge placement: the coincident
cell is outside the full two-column guard interface. Translation and side
rotation do not repair the local table overlap. No assembly reachability is claimed. -/
theorem odd_sameParity_overlap_world (n : ℕ) (e : Edge) :
    recvCell n e (cAt (consumerBase 1) (slot ((-1 : ℤ), (16 : ℤ), (-5 : ℤ)) 0)) =
      recvCell n e (PassDriverChain.cp 1 ((-1 : ℤ), (-1 : ℤ), (2 : ℤ))) ∧
    recvCell n e (PassDriverChain.cp 1 ((-1 : ℤ), (-1 : ℤ), (2 : ℤ))) ∉
      guardCells n e 2 := by
  refine ⟨congrArg (recvCell n e) odd_sameParity_overlap.2.2.2.1, ?_⟩
  rintro ⟨j, _, q, hq, heq⟩
  have hy := congrFun (recvCell_injective n e heq) 1
  rw [(cp_coords 1 ((-1 : ℤ), (-1 : ℤ), (2 : ℤ))).2.1,
    (cp_coords j q).2.1] at hy
  simp only [isGuard, Bool.or_eq_true, decide_eq_true_eq] at hq
  rcases hq with rfl | rfl <;> norm_num at hy

/-! ## 3. `drpStop` -/

/-- `drpStop` is the TDN_12 head marker at slot `|w|`. -/
theorem drpStop_eq (L : ℕ) :
    Q6serChainMaterial.drpStop = cAt (consumerBase L) (slot ((-1 : ℤ), (25 : ℤ), (-3 : ℤ)) L) := by
  rw [PassDriverTdnKPass.cAt_consumer]
  simp only [Q6serChainMaterial.drpStop, sub_add_cancel]
  funext i
  fin_cases i <;> simp [Tile.Checker.TreeStock.pos, PassDriverTDNPieceGenerated.pos]

theorem marker_mem_head (p : Bool) : ((-1 : ℤ), (25 : ℤ), (-3 : ℤ)) ∈ kCells p .head := by
  have h : ([false, true].all fun p =>
      decide (((-1 : ℤ), (25 : ℤ), (-3 : ℤ)) ∈ kCells p .head)) = true := by
    decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h p (by cases p <;> simp)

/-- **`drpStop` is a landing cell of every delivery on `e`**: the sender's. -/
theorem drpStop_mem_land (n : ℕ) (e : Edge) (p b : Bool) (w : List Bool) :
    recvCell n e Q6serChainMaterial.drpStop ∈ landCells n e p (b :: w) :=
  ⟨b, w, rfl, .head, w.length, _, marker_mem_head p, ⟨rfl, fun _ h => by cases h⟩,
    by rw [drpStop_eq w.length]⟩

/-- `drpStop` is no read guard. -/
theorem drpStop_not_guard (n : ℕ) (e : Edge) (L : ℕ) :
    recvCell n e Q6serChainMaterial.drpStop ∉ guardCells n e L := by
  rintro ⟨j, -, g, hg, hy⟩
  have h := congrFun (recvCell_injective n e hy) 1
  obtain ⟨-, hc1, -⟩ := cp_coords (j : ℤ) g
  rw [hc1] at h
  have hgv : g = ((2 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ g = ((2 : ℤ), (2 : ℤ), (0 : ℤ)) := by
    unfold isGuard at hg
    simpa using hg
  rcases hgv with rfl | rfl <;>
    simp [Q6serChainMaterial.drpStop, Tile.Checker.TreeStock.pos] at h

/-! ## 4. The static owner assignment (SpatialOwner interface) -/

/-- The sender's landing cells on `e` for rows of length `L` (even parity). -/
def senderLand (n : ℕ) (e : Edge) (L : ℕ) : Set (Position 3) :=
  {y | ∃ v : List Bool, v.length = L ∧ y ∈ landCells n e false v}

open Classical in
/-- **The static owner of a lane cell** of edge `e`: a read guard belongs to
the handoff interface of `e`, a landing cell to the sender, every other cell
to the destination. -/
noncomputable def laneOwner (n : ℕ) (e : Edge) (L : ℕ) (q : Position 3) : SpatialOwner :=
  if recvCell n e q ∈ guardCells n e L then .handoff e
  else if recvCell n e q ∈ senderLand n e L then .block e.1
  else .block (destination e)

/-- **Q6SER cells are never the sender's.** -/
theorem q6_owner (n : ℕ) (e : Edge) {S' : System 3 Q6serGen.Label} (C : ℕ) (b : Bool)
    (w : List Bool) (hlen : w.length = C + 1) {pl : S'.Placement}
    (hpl : pl ∈ Q6serChainMaterial.qSchedule S' C (b :: w)) :
    laneOwner n e (C + 2) pl.position = .handoff e ∨
      laneOwner n e (C + 2) pl.position = .block (destination e) := by
  unfold laneOwner
  by_cases hg : recvCell n e pl.position ∈ guardCells n e (C + 2)
  · exact Or.inl (if_pos hg)
  · rw [if_neg hg]
    by_cases hl : recvCell n e pl.position ∈ senderLand n e (C + 2)
    · obtain ⟨v, hv, h⟩ := hl
      exact (hg (q6_land_guard n e C b w hlen hpl hv h)).elim
    · exact Or.inr (if_neg hl)

/-- **Chain cells belong to the destination.** -/
theorem chain_owner (n : ℕ) (e : Edge) (C M : ℕ) {x : IdxEntry} (hx : x ∈ chainIdx C M) :
    laneOwner n e (C + 2) (keyPos x.1) = .block (destination e) := by
  unfold laneOwner
  rw [if_neg (chain_not_guard n e C M hx _), if_neg]
  rintro ⟨v, hv, h⟩
  exact chain_not_land n e C M hx false hv h

/-- **`drpStop` belongs to the sender.** -/
theorem drpStop_owner (n : ℕ) (e : Edge) (C : ℕ) :
    laneOwner n e (C + 2) Q6serChainMaterial.drpStop = .block e.1 := by
  unfold laneOwner
  rw [if_neg (drpStop_not_guard n e _), if_pos]
  exact ⟨false :: List.replicate (C + 1) false, by simp,
    drpStop_mem_land n e false false (List.replicate (C + 1) false)⟩

/-- **The guard part against the `SpatialOwner` interface**: if the model's
handoff region of `e` owns the read guards (`carve`), every lane cell assigned
to the handoff lies in that region. -/
theorem handoff_owned {SL TT : Type} [DecidableEq SL] {U : System 3 SL} (M : Model U TT)
    (n : ℕ) (e : Edge) (L : ℕ) (carve : ∀ y ∈ guardCells n e L, y ∈ (M.handoffBlk e).own)
    {q : Position 3} (hq : laneOwner n e L q = .handoff e) :
    recvCell n e q ∈ (M.region (.handoff e)).own := by
  unfold laneOwner at hq
  by_cases hg : recvCell n e q ∈ guardCells n e L
  · exact carve _ hg
  · rw [if_neg hg] at hq
    split_ifs at hq

/-! ## 5. Lane-box bounds for the initial vacancies and the RET cells -/

section Boxes

open Tile.Section4.Round3.ProbeWord (val probeWord rowWord)
open Tile.Section4.Round3.P5DiagnosticInitialMaterial (initialVacNeed)
open Tile.Section4.Round3.P7RegionOwned (InLaneBox)

/-- The odd Q6SER geometries lie in `x ∈ [-98, 31]`, `y ∈ [-1, 25]`, `z ∈ [-18, 7]`. -/
def qGeoBoxOK : Bool :=
  (List.range 7).all fun g => (qGeo true g).all fun q =>
    decide (-98 ≤ q.1 ∧ q.1 ≤ 31 ∧ -1 ≤ q.2.1 ∧ q.2.1 ≤ 25 ∧ -18 ≤ q.2.2 ∧ q.2.2 ≤ 7)

theorem qGeoBoxOK_true : qGeoBoxOK = true := by decide +kernel

/-- **The Q6SER footprint and its halo lie in the lane box**: every cell within
distance one (per coordinate) of an odd Q6SER schedule cell of a word of length
`C + 2` is in `InLaneBox n C K`. -/
theorem q6_near_inBox {n C K : ℕ} (hC : (C : ℤ) ≤ RetentionR5Home.Lz n)
    (hK : (K : ℤ) ≤ RetentionR5Home.hz n) {S' : System 3 Q6serGen.Label} (b : Bool)
    (w : List Bool) (hlen : w.length = C + 1) {pl : S'.Placement}
    (hpl : pl ∈ Q6serChainMaterial.qSchedule S' C (b :: w)) {p : Position 3}
    (hp : ∀ i, |p i - pl.position i| ≤ 1) : InLaneBox n C K p := by
  obtain ⟨t, ht, q, hq, hpos⟩ := Q6serChainMaterial.qSchedule_geometry hpl
  have hlt := PassDriverQ6ser.q6serDriver.stations_length_lt _ _ t ht
  obtain ⟨hg, -⟩ := geo_odd t.1 t.2.1
  simp only [List.length_cons] at hlt
  have hq' : q ∈ qGeo true (Q6serGen.qgeoOf t.1 t.2.1) := by simpa [qGeo, Q6serChainMaterial.qgCells] using hq
  have hbox := qGeoBoxOK_true
  simp only [qGeoBoxOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hbox
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hbox _ hg q hq'
  obtain ⟨c0, c1, c2⟩ := cp_coords ((C : ℤ) + 1 - t.2.2.length) q
  have p0 := abs_le.mp (hp 0)
  have p1 := abs_le.mp (hp 1)
  have p2 := abs_le.mp (hp 2)
  rw [hpos] at p0 p1 p2
  rw [c0] at p0
  rw [c1] at p1
  rw [c2] at p2
  have hKn : (0 : ℤ) ≤ K := by positivity
  exact ⟨hC, hK, by omega, by omega, by omega, by omega, by omega, by omega⟩

end Boxes

end Tile.Section4.Round3.P7RegionShallow

#print axioms Tile.Section4.Round3.P7RegionShallow.chain_not_tdn
#print axioms Tile.Section4.Round3.P7RegionShallow.chain_not_land
#print axioms Tile.Section4.Round3.P7RegionShallow.chain_not_guard
#print axioms Tile.Section4.Round3.P7RegionShallow.chain_not_port
#print axioms Tile.Section4.Round3.P7RegionShallow.q6_mem_intake
#print axioms Tile.Section4.Round3.P7RegionShallow.q6_land_guard
#print axioms Tile.Section4.Round3.P7RegionShallow.drpStop_mem_land
#print axioms Tile.Section4.Round3.P7RegionShallow.drpStop_not_guard
#print axioms Tile.Section4.Round3.P7RegionShallow.q6_owner
#print axioms Tile.Section4.Round3.P7RegionShallow.chain_owner
#print axioms Tile.Section4.Round3.P7RegionShallow.drpStop_owner
#print axioms Tile.Section4.Round3.P7RegionShallow.handoff_owned
#print axioms Tile.Section4.Round3.P7RegionShallow.qGeoBoxOK_true
#print axioms Tile.Section4.Round3.P7RegionShallow.q6_near_inBox

#print axioms Tile.Section4.Round3.P7RegionShallow.odd_sameParity_overlap
#print axioms Tile.Section4.Round3.P7RegionShallow.odd_sameParity_overlap_world
