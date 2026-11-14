/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SeedStaticFacts
import all Tile.Section4.Round3.Q6serGen.Templates
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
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
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Init.Prelude
import all Init.Data.Bool
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Finset.Image
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Int.Basic
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Defs
import all Init.Data.Option.Basic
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
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Mathlib.Data.Nat.Bits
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
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Data.SProd
import all Mathlib.Algebra.Ring.Int.Defs
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Hom.Defs
import all Init.Data.Nat.Lemmas
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Mathlib.Data.Finset.Empty
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Mathlib.Algebra.Group.Basic
import all Init.Data.Nat.Log2
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Order.SuccPred.Basic
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Nat.SuccPred
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Defs
import all Init.Data.Nat.Basic
import all Init.Core

@[expose] public section


/-!
# The literal TDN_12 residue at the native key, marker, gate and guard cells

Three static facts of `R5SeedStaticFacts` about the native macroseed
`(fullM runtimeLabel n y₀ mask words).raw` (`R5SeedInputsNative.nativeSeed_raw`), proved for
every valid singleton code, every `n`, every mask and every word:

* `seedKeys` (**`R5SeedInputsNative.SeedKeys`**, soundness of the receipt table): a parity-`e`
  native publication receipt on an emitted side carries the seed payload.  Every key cell
  `keyCell j β` the receipt names is occupied, hence a residue cell of the branch serving the
  side (`MacroSeedR5Program.neighbourResidue_r5`), and the extracted residue tables occupy the
  key cell of bit `β` at gate-relative column `32 j + 2` (depth `114` for `1`, `116` for `0`)
  only when `β` is bit `j` of the branch word (`resCell_key`).
* `seedReceiptsPresent` (**`R5SeedStaticFacts.SeedReceiptsPresent`**, completeness): on every
  emitted side the literal receipt is in the seed.  The committed templates hold, in every
  column, the `DST_ST` key `(2, 17 | 19, 0)` of the column's bit, and in column `0` the head
  marker `(-1, 25, 4)` and the gate `(-1, 18, 0)` (`keyEntry_mem`, `markerEntry_mem`,
  `gateEntry_mem`); their face labels are exactly `keySource e β`, `markerSource e`,
  `gateSource e` (`keyEntry_tile`, `markerEntry_tile`, `gateEntry_tile`), and the branch's
  rotation and relabelling is the catalog frame action of the served side
  (`R5SeedInventory.runtime_tile_frame`), so the emitted tiles are `keyTile s e j β`,
  `markerTile s e`, `tdnGate s e`.  The cells: `res_move` (template coordinates
  `(x, y, z)` of branch `k` are the sender point `landing12 + (x + 1, y - 18, z)` on side
  `sideIdx k`), against `keyCell_eq`, `recvCell … drpStop` and `gate_move`.
* `nativeSeedReceiptTable`: the receipt table `NativeSeedReceiptTable … (nativeKP n)` outright
  (`R5SeedStaticFacts.nativeSeedReceiptTable_of`).
* `seedQ6Occupied` (**`R5SeedStaticFacts.SeedQ6Occupied`**): the occupied need of every fed
  intake's relocated Q6SER entry cut (launch parent `(-1,1,0)`, the read guard of each station's
  bit, its exit guard) is a residue template cell (`cutOcc_template`: chain-frame
  `(32 i + e.x, e.y - 17, e.z)`; the read guard is the key `keyEntry`, the nonfinal exit guard
  `(31,19,0)` of a non-last column, the final exit guard `(31,18,1)` of the last column, the
  parent the gate), and every residue template cell of an emitted branch is occupied
  (`res_occ`).
* `world_seed_soundSeed_residue`: board input 8 (`world_seed_soundSeed_static`) with `hT` and
  `SeedQ6Occupied` discharged.

No `sorry`, `axiom` or `native_decide`.  `decide +kernel` only on the eight committed column
templates (membership of five literal entries, as `MacroSeedR5Branch.head_mem`) and on the
small extracted residue tables `resCol` / `resEnd`; `decide` on the six-face literal tiles of
three template entries against their source tiles.  No decision over stock or generated
inventory tables, and none over a whole word.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SeedResidueKeys

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSeed
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Section4.Round3.MacroSeedR5Valid
open Tile.Section4.Round3.MacroSeedR5Glue (move moveCell movedM mapTile)
open Tile.Section4.Round3.MacroSeedR5Lane (resOrigin sideIdx)
open Tile.Section4.Round3.RetentionR5Commit (InCube at_ dirOf)
open Tile.Section4.Round3.RetentionR5Home (Lz hz vec)
open Tile.Section4.Round3.R5ServiceInstallLayout (gX gY rotSide)

/-! ## 1. Template coordinates of a branch -/

/-- **Branch `k`'s residue in the sender frame**: the template point `resOrigin n + (a, b, c)`,
moved by branch `k`, is the point `landing12 + (a + 1, b - 18, c)` of the sender's chain-0
frame placed on side `sideIdx k` (the gate `(-1, 18, 0)` lands on the gate landing). -/
theorem res_move (n : ℕ) (y₀ : Position 2) (k : Fin 4) (a b c : ℤ) :
    move (qt k) (vOff n y₀) (resOrigin n + SeedColumns.pos a b c) =
      RetentionR5Home.place n (R5ServiceInstallLayout.slice.embed y₀) (sideIdx k).val
        (-32 * Lz n - 18 + (a + 1), 17 * hz n + 285 + (b - 18), c) := by
  have hH := RetentionR5Home.halfScale_eq n
  unfold RetentionR5Home.place
  rw [R5ServiceInstallLayout.rot_eq_rotSide]
  funext i
  fin_cases k <;> fin_cases i <;>
    simp [MacroSeedR5Glue.move, vOff, MacroSeedR5Decode.placeR5, ReprR5.frameShift,
      Blocks.origin, resOrigin, MacroSeedR5Census.pos, SeedColumns.pos, qt,
      QuarterTurn.rotatePosition, MacroSeedR5Lane.sideIdx, R5ServiceInstallLayout.rotSide,
      RetentionR5Home.vec, Position.translate,
      PassDriverRaceGenerated.pos, R5ServiceInstallLayout.slice,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring_nf <;> omega

/-- Receiving across side `s` shifts the unrotated `y` by one block. -/
theorem recv_rotSide_gen (n : ℕ) (s : Side) (x y z : ℤ) :
    RetentionR5Commit.recv (ScaleR5.scaleR5 n) s (rotSide s (x, y, z)) =
      rotSide s (x, y - ScaleR5.scaleR5 n, z) := by
  fin_cases s <;> simp only [RetentionR5Commit.recv, rotSide, dirOf, Prod.mk.injEq] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring


open Tile.Section4.Round3.SeedColumns (Entry)
open Tile.Section4.Round3.MacroSeedR5Branch (branchTemplates)

/-! ## 2. The committed template entries (finite checks) -/

/-- The `DST_ST` key entry of a column reading `b` (`(2, 17, 0)` for `1`, `(2, 19, 0)` for `0`). -/
def keyEntry (b : Bool) : Entry :=
  if b then ⟨2, 17, 0, 0, 323, 0, 0, 0, 258, false, 5, false⟩
  else ⟨2, 19, 0, 0, 300, 0, 0, 0, 256, false, 5, false⟩
/-- The head-marker entry of column `0` (head role 33). -/
def markerEntry : Entry := ⟨-1, 25, 4, 93, 94, 0, 0, 0, 0, true, 1, false⟩
/-- The gate entry of column `0` (class-`B` anchor). -/
def gateEntry : Entry := ⟨-1, 18, 0, 0, 0, 0, 0, 111, 269, true, 6, false⟩
/-- The nonfinal exit-guard entry of a non-last column. -/
def exitEntry : Entry := ⟨31, 19, 0, 179, 0, 0, 0, 180, 0, true, 4, false⟩
/-- The final exit-guard entry of the last column. -/
def finalEntry : Entry := ⟨31, 18, 1, 133, 134, 0, 0, 0, 0, true, 1, false⟩

theorem keyEntry_mem : ∀ b f l : Bool, keyEntry b ∈ branchTemplates b f l := by decide +kernel
theorem markerEntry_mem : ∀ b l : Bool, markerEntry ∈ branchTemplates b true l := by decide +kernel
theorem gateEntry_mem : ∀ b l : Bool, gateEntry ∈ branchTemplates b true l := by decide +kernel
theorem exitEntry_mem : ∀ b f : Bool, exitEntry ∈ branchTemplates b f false := by decide +kernel
theorem finalEntry_mem : ∀ b f : Bool, finalEntry ∈ branchTemplates b f true := by decide +kernel

open Tile.Section4.U4.R5SeedInventory (labelName runtimeLabel RuntimeOnly)
/-- The key entry's labels are the literal final-pass `DST_ST` key at parity `e`. -/
theorem keyEntry_tile (b : Bool) :
    mapTile labelName (keyEntry b).tile = R5NativeKeyParams.keySource false b := by
  cases b <;> decide
theorem markerEntry_tile :
    mapTile labelName markerEntry.tile = R5NativeKeyParams.markerSource false := by
  decide
theorem gateEntry_tile :
    mapTile labelName gateEntry.tile = R5NativeKeyData.gateSource false := by
  decide

/-- Runtime-only face codes: blank, or a runtime label (`≥ 6`, code `≥ 7`). -/
def runtimeB (e : Entry) : Bool :=
  [e.c0, e.c1, e.c2, e.c3, e.c4, e.c5].all fun c => c == 0 || decide (7 ≤ c)

theorem runtimeOnly_of {e : Entry} (h : runtimeB e = true) : RuntimeOnly e.tile := by
  intro d a hd
  simp only [runtimeB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hc : e.code (SeedColumns.dirIndex d) = 0 ∨ 7 ≤ e.code (SeedColumns.dirIndex d) := by
    generalize SeedColumns.dirIndex d = k
    rcases k with _ | _ | _ | _ | _ | k
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2
  simp only [Entry.tile] at hd
  generalize e.code (SeedColumns.dirIndex d) = c at hc hd
  rcases c with _ | c
  · simp [SeedColumns.decodePort] at hd
  · have hd' : c = a := by simpa [SeedColumns.decodePort] using hd
    subst hd'
    rcases hc with hc | hc
    · exact absurd hc (Nat.succ_ne_zero c)
    · exact Nat.le_of_succ_le_succ hc

theorem keyEntry_runtime (b : Bool) : runtimeB (keyEntry b) = true := by cases b <;> decide
theorem markerEntry_runtime : runtimeB markerEntry = true := by decide
theorem gateEntry_runtime : runtimeB gateEntry = true := by decide

/-- `res_move` as a centred offset of the destination block of edge `(y₀, sideIdx k)`. -/
theorem res_move_at (n : ℕ) (y₀ : Position 2) (k : Fin 4) (a b c : ℤ) :
    move (qt k) (vOff n y₀) (resOrigin n + SeedColumns.pos a b c) =
      at_ n (R5ServiceInstallLayout.slice.embed (R5ServiceInstallLayout.destination (y₀, sideIdx k)))
        (rotSide (sideIdx k) (gX n + a + 1, gY n + b - 18, c)) := by
  rw [res_move, RetentionR5Commit.place_eq_at, RetentionR5Commit.at_recv n _ (sideIdx k),
    R5ServiceInstallLayout.embed_destination, R5ServiceInstallLayout.rot_eq_rotSide,
    recv_rotSide_gen]
  have hs := RetentionR5Home.scale_eq n
  congr 2
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only [gX, gY] <;> omega

section Fullm

variable {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool} {words : Fin 4 → List Bool}
  (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n)
include hlen

/-- A residue template cell of an emitted branch holds its moved, relabelled tile. -/
theorem res_tile_at {k : Fin 4} (hm : mask k = true) {i : ℕ} (hi : i < (words k).length)
    {e : Entry} (he : e ∈ SeedColumns.colTemplate branchTemplates (words k) i) :
    (fullM runtimeLabel n y₀ mask words).raw
        (move (qt k) (vOff n y₀) (SeedColumns.cellPos (resOrigin n) i e)) =
      some (mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) e.tile)) := by
  have hc : SeedColumns.colCell (resOrigin n) i e ∈ pieceM n (words k) :=
    List.mem_append_right _ (SeedColumns.mem_seedManifest.mpr ⟨i, hi, e, he, rfl⟩)
  exact Manifest.raw_apply_of_mem_of_position_nodup
    (mem_fullM_side (ι := runtimeLabel) (y₀ := y₀) (words := words) hm hc) (fullM_nodup hlen)


/-- A residue template cell of an emitted branch is occupied, in the receiver-frame form. -/
theorem res_occ {k : Fin 4} (hm : mask k = true) {i : ℕ} (hi : i < (words k).length)
    {e : Entry} (he : e ∈ SeedColumns.colTemplate branchTemplates (words k) i) :
    (fullM runtimeLabel n y₀ mask words).raw
        (at_ n (R5ServiceInstallLayout.slice.embed (R5ServiceInstallLayout.destination (y₀, sideIdx k)))
          (rotSide (sideIdx k) (gX n + (32 * (i : ℤ) + e.x) + 1, gY n + e.y - 18, e.z))) ≠
      none := by
  rw [← res_move_at]
  change (fullM runtimeLabel n y₀ mask words).raw
    (move (qt k) (vOff n y₀) (SeedColumns.cellPos (resOrigin n) i e)) ≠ none
  rw [res_tile_at hlen hm hi he]
  exact Option.some_ne_none _

/-- **The key of column `j` of an emitted branch** is the literal native key tile
`keyTile (sideIdx k) e j β` of the column's bit `β`, at the native key cell. -/
theorem res_key {k : Fin 4} (hm : mask k = true) {j : ℕ} (hj : j < (words k).length) :
    (fullM runtimeLabel n y₀ mask words).raw
        (RetentionR5Home.place n (R5ServiceInstallLayout.slice.embed y₀) (sideIdx k).val
          (R5NativeKeyParams.keyCell n j ((words k).getD j false))) =
      some (R5NativeKeyParams.keyTile (sideIdx k) false j ((words k).getD j false)) := by
  have he : keyEntry ((words k).getD j false) ∈
      SeedColumns.colTemplate branchTemplates (words k) j := keyEntry_mem _ _ _
  have hpos : RetentionR5Home.place n (R5ServiceInstallLayout.slice.embed y₀) (sideIdx k).val
        (R5NativeKeyParams.keyCell n j ((words k).getD j false)) =
      move (qt k) (vOff n y₀)
        (SeedColumns.cellPos (resOrigin n) j (keyEntry ((words k).getD j false))) := by
    rw [show SeedColumns.cellPos (resOrigin n) j (keyEntry ((words k).getD j false)) =
      resOrigin n + SeedColumns.pos (32 * (j : ℤ) + (keyEntry ((words k).getD j false)).x)
        (keyEntry ((words k).getD j false)).y (keyEntry ((words k).getD j false)).z from rfl,
      res_move, R5NativeKeyParams.keyCell_eq]
    congr 1
    generalize (words k).getD j false = β
    cases β <;> refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [keyEntry] <;> ring
  rw [hpos, res_tile_at hlen hm hj he,
    Tile.Section4.U4.R5SeedInventory.runtime_tile_frame k _ (runtimeOnly_of (keyEntry_runtime _)), keyEntry_tile]
  rfl

/-- **The gate of an emitted branch** is the literal native gate `tdnGate (sideIdx k) e`. -/
theorem res_gate {k : Fin 4} (hm : mask k = true) :
    (fullM runtimeLabel n y₀ mask words).raw
        (R5ServiceInstallLayout.gateCell n y₀ (sideIdx k)) =
      some (R5NativeKeyData.tdnGate (sideIdx k) false) := by
  have h0 : 0 < (words k).length := List.length_pos_iff.mpr (w_ne_nil n (words k) (hlen k))
  have he : gateEntry ∈ SeedColumns.colTemplate branchTemplates (words k) 0 := gateEntry_mem _ _
  have hpos : SeedColumns.gateCell (resOrigin n) = SeedColumns.cellPos (resOrigin n) 0 gateEntry := by
    simp [SeedColumns.gateCell, SeedColumns.cellPos, gateEntry]
  rw [← R5SeedInputsNative.gate_move, hpos, res_tile_at hlen hm h0 he,
    Tile.Section4.U4.R5SeedInventory.runtime_tile_frame k _ (runtimeOnly_of gateEntry_runtime), gateEntry_tile]
  rfl

/-- **The head marker of an emitted branch** is the literal native marker
`markerTile (sideIdx k) e`, at the marker cell `recvCell n (y₀, sideIdx k) drpStop`. -/
theorem res_marker {k : Fin 4} (hm : mask k = true) :
    (fullM runtimeLabel n y₀ mask words).raw
        (R5ServiceSeam.recvCell n (y₀, sideIdx k) Q6serChainMaterial.drpStop) =
      some (R5NativeKeyParams.markerTile (sideIdx k) false) := by
  have h0 : 0 < (words k).length := List.length_pos_iff.mpr (w_ne_nil n (words k) (hlen k))
  have he : markerEntry ∈ SeedColumns.colTemplate branchTemplates (words k) 0 :=
    markerEntry_mem _ _
  have hpos : R5ServiceSeam.recvCell n (y₀, sideIdx k) Q6serChainMaterial.drpStop =
      move (qt k) (vOff n y₀) (SeedColumns.cellPos (resOrigin n) 0 markerEntry) := by
    rw [show SeedColumns.cellPos (resOrigin n) 0 markerEntry =
      resOrigin n + SeedColumns.pos (32 * ((0 : ℕ) : ℤ) + markerEntry.x) markerEntry.y
        markerEntry.z from rfl, res_move_at]
    unfold R5ServiceSeam.recvCell
    congr 2
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (simp [Q6serChainMaterial.drpStop, markerEntry, Checker.TreeStock.pos]; try ring)
  rw [hpos, res_tile_at hlen hm h0 he,
    Tile.Section4.U4.R5SeedInventory.runtime_tile_frame k _ (runtimeOnly_of markerEntry_runtime), markerEntry_tile]
  rfl

end Fullm

/-! ## 3. The emitted manifest at the residue cells -/

open Tile.Section4.Round3.R5SeedLaneVacant (ResCell resCol resEnd NeighbourResidue)

theorem resCol_x : ∀ b f : Bool, ∀ ρ ∈ resCol b f, -3 ≤ ρ.1 ∧ ρ.1 ≤ 3 := by decide +kernel

theorem resCol_key : ∀ b f : Bool, ∀ ρ ∈ resCol b f, ρ.1 = 2 → ρ.2.2 = 0 →
    (ρ.2.1 = 114 ∨ ρ.2.1 = 116) → ρ.2.1 = if b then 114 else 116 := by decide +kernel

theorem resEnd_x : ∀ ρ ∈ resEnd, -2 ≤ ρ.1 := by decide +kernel

/-- **A residue cell at a key position fixes the column's bit**: at gate-relative column
coordinate `32 j + 2`, height `0`, the residue occupies depth `114` iff bit `j` is `1` and
depth `116` iff it is `0`. -/
theorem resCell_key {w : List Bool} {j : ℕ} (hj : j < w.length) {u d : ℤ}
    (hu : u = 32 * (j : ℤ) + 2) (hd : d = 114 ∨ d = 116) (h : ResCell w u d 0) :
    d = if w.getD j false then 114 else 116 := by
  subst hu
  rcases h with ⟨j', hj', hm⟩ | hm
  · have hx := resCol_x _ _ _ hm
    simp only at hx
    have hjj : j' = j := by omega
    subst hjj
    have hk := resCol_key _ _ _ hm (by simp) rfl hd
    simp only at hk
    rw [List.getD_eq_getElem _ _ hj]
    exact hk
  · have hx := resEnd_x _ hm
    simp only at hx
    omega

/-- A sender-frame point, placed on side `s` of `y₀`, as a centred offset of the
destination block. -/
theorem place_at_dest (n : ℕ) (y₀ : Macro) (s : Side) (x y z : ℤ) :
    RetentionR5Home.place n (R5ServiceInstallLayout.slice.embed y₀) s.val (x, y, z) =
      at_ n (R5ServiceInstallLayout.slice.embed y₀ + vec (dirOf s))
        (rotSide s (x, y - ScaleR5.scaleR5 n, z)) := by
  rw [RetentionR5Commit.place_eq_at, RetentionR5Commit.at_recv n _ s,
    R5ServiceInstallLayout.rot_eq_rotSide, recv_rotSide_gen]

/-! ## 5. The occupied Q6SER entry need, in template coordinates -/

section Cut

open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverQ6serTable (oddTable)

/-- Coordinates of a carried/parent cell of the Q6SER driver at `qFrame C`. -/
theorem q6_coords (C k : ℕ) (g : Position 3) :
    let q := Position.translate ((oddTable.driver.offset (Q6serRetFrame.qFrame C)).origin k)
      (Position.translate (Q6serRetFrame.qFrame C) g)
    q 0 = g 0 + 32 * ((C : ℤ) + 1) - 32 * (k : ℤ) ∧ q 1 = g 1 ∧ q 2 = g 2 := by
  have hshift : oddTable.driver.shift = Checker.TreeStock.pos (-32) 0 0 := rfl
  simp only [Driver.offset_origin, Position.translate_apply, Driver.origin_apply, hshift,
    Q6serRetFrame.qFrame, Checker.TreeStock.pos]
  simp
  ring

/-- **Every occupied cell of the Q6SER entry cut is a residue template cell**: for the word
`W = true :: w` of `C + 2` symbols, each carried guard (read guard of the station's bit, exit
guard) and the launch parent of the driver at `qFrame C` is, in chain-frame coordinates,
`(32 i + e.x, e.y - 17, e.z)` for a template entry `e` of column `i` of `W`. -/
theorem cutOcc_template {C : ℕ} {w : List Bool} (hwl : w.length = C + 1) {q : Position 3}
    (hq : q ∈ (oddTable.driver.offset (Q6serRetFrame.qFrame C)).cutOccupied Q6serGen.qInitial true w) :
    ∃ i < (true :: w).length, ∃ e ∈ SeedColumns.colTemplate branchTemplates (true :: w) i,
      q 0 = 32 * (i : ℤ) + e.x ∧ q 1 = e.y - 17 ∧ q 2 = e.z := by
  unfold Driver.cutOccupied at hq
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨t, ht, hq⟩ := PassDriverDeclared.mem_listUnion.mp hq
    obtain ⟨pre, hpre⟩ := Driver.mem_stations _ _ _ _ ht
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hq
    change g' ∈ Finset.image (Position.translate (Q6serRetFrame.qFrame C))
      ({Q6serGen.readGuard t.2.1, PassDriverQ6serTable.Table.exitGuard t.2.2.isEmpty} :
        Finset (Position 3)) at hg'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
    obtain ⟨h0, h1, h2⟩ := q6_coords C t.2.2.length g
    have hlenW : (true :: w).length = pre.length + 1 + t.2.2.length := by
      rw [hpre]; simp; omega
    have hi : pre.length < (true :: w).length := by omega
    have hbit : (true :: w).getD pre.length false = t.2.1 := by
      rw [hpre, List.getD_eq_getElem _ _ (by simp)]
      simp
    have hk : (t.2.2.length : ℤ) = (C : ℤ) + 1 - pre.length := by
      have : (true :: w).length = C + 2 := by simp [hwl]
      omega
    rcases Finset.mem_insert.mp hg with rfl | hg
    · refine ⟨pre.length, hi, keyEntry t.2.1, ?_, ?_, ?_, ?_⟩
      · show keyEntry t.2.1 ∈ branchTemplates ((true :: w).getD pre.length false) _ _
        rw [hbit]; exact keyEntry_mem _ _ _
      all_goals
        first
        | (rw [h0]; cases t.2.1 <;> simp [keyEntry, Q6serGen.readGuard, Checker.TreeStock.pos] <;> omega)
        | (rw [h1]; cases t.2.1 <;> simp [keyEntry, Q6serGen.readGuard, Checker.TreeStock.pos])
        | (rw [h2]; cases t.2.1 <;> simp [keyEntry, Q6serGen.readGuard, Checker.TreeStock.pos])
    · rw [Finset.mem_singleton] at hg
      subst hg
      by_cases hfin : t.2.2 = []
      · have hlast : (pre.length + 1 == (true :: w).length) = true := by
          rw [hlenW, hfin]; simp
        refine ⟨pre.length, hi, finalEntry, ?_, ?_, ?_, ?_⟩
        · show finalEntry ∈ branchTemplates _ _ (pre.length + 1 == (true :: w).length)
          rw [hlast]; exact finalEntry_mem _ _
        · rw [h0]; simp [hfin, finalEntry, PassDriverQ6serTable.Table.exitGuard,
            Checker.TreeStock.pos] at hk ⊢; omega
        · rw [h1]; simp [hfin, finalEntry, PassDriverQ6serTable.Table.exitGuard,
            Checker.TreeStock.pos]
        · rw [h2]; simp [hfin, finalEntry, PassDriverQ6serTable.Table.exitGuard,
            Checker.TreeStock.pos]
      · have hnl : (pre.length + 1 == (true :: w).length) = false := by
          have : t.2.2.length ≠ 0 := fun h => hfin (List.eq_nil_of_length_eq_zero h)
          rw [hlenW]; simp; omega
        have hne : t.2.2.isEmpty = false := by simpa using hfin
        refine ⟨pre.length, hi, exitEntry, ?_, ?_, ?_, ?_⟩
        · show exitEntry ∈ branchTemplates _ _ (pre.length + 1 == (true :: w).length)
          rw [hnl]; exact exitEntry_mem _ _
        · rw [h0]; simp [hne, exitEntry, PassDriverQ6serTable.Table.exitGuard,
            Checker.TreeStock.pos]; omega
        · rw [h1]; simp [hne, exitEntry, PassDriverQ6serTable.Table.exitGuard,
            Checker.TreeStock.pos]
        · rw [h2]; simp [hne, exitEntry, PassDriverQ6serTable.Table.exitGuard,
            Checker.TreeStock.pos]
  · obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hq
    change g' ∈ Finset.image (Position.translate (Q6serRetFrame.qFrame C))
      ({Checker.TreeStock.pos (-1) 1 0} : Finset (Position 3)) at hg'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
    rw [Finset.mem_singleton] at hg
    subst hg
    obtain ⟨h0, h1, h2⟩ := q6_coords C w.length (Checker.TreeStock.pos (-1) 1 0)
    refine ⟨0, by simp, gateEntry, gateEntry_mem _ _, ?_, ?_, ?_⟩
    · rw [h0, hwl]; simp [gateEntry, Checker.TreeStock.pos]
    · rw [h1]; simp [gateEntry, Checker.TreeStock.pos]
    · rw [h2]; simp [gateEntry, Checker.TreeStock.pos]

end Cut

/-! ## 6. The native seed -/

section Native
open Tile.Section4.Round3.R5ServiceGate (Receipt)
open Tile.Section4.Round3.R5ServiceModel (pubReceipt bit)

open Tile.Section4.Round3.R5ServiceModel (bit)
open Tile.Section4.Round3.R5NativeKeysClaims (nD)
open Tile.Section4.Round3.R5SeedInputsNative (nK nativeSeed_raw)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

/-- The branch word serving side `s` is the seed word of record `i₀ + 1` on segment `s`. -/
theorem words_sideIdx (s : Side) :
    (R5CodeBuilderSeedInput.ofSingleton code hseed).words hcode (sideIdx s) =
      MacroSeedR5Word.seedWord code hcode code.tiles.length
        ((R5CodeBuilderSeedInput.ofSingleton code hseed).tileId + 1) s := by
  show R5SeedInput.r5SeedWords code hcode code.tiles.length _ (sideIdx s) = _
  rw [R5SeedInput.r5SeedWords_sideIdx]


end Native

/-! ## 7. Board input 8 with the residue facts discharged -/


end Tile.Section4.Round3.R5SeedResidueKeys
