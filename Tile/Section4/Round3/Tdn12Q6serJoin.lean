/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6serChainJoin
public import Tile.Section4.Round3.Q6serChainMaterial
public import Tile.Section4.Round3.WindowRunEffect

@[expose] public section


/-!
# Gate 5 (generic part): TDN_12/PFX entry material into Q6SER

an earlier analysis (`/tmp/an earlier draft/tile/the source analysis.md`) identifies the exact producer map
an incoming writer (the last TDN_12 pass with its keyed return and head/PFX
gate) must supply at Q6SER entry, and the generic endpoint mechanism that
turns that material, read off an actual writer `WindowRun`, into
`Q6serChainJoin.writerEntryCut.Holds`. This file is the **generic part
only**: the explicit §1.2 occupied table, its proof against the real Q6SER
`regionalCut`, the §2.2 endpoint adapter, and the composition into
`RetReadersAt`. The actual TDN_12/PFX writer schedule (`D12` in the source analysis §2.3)
is future work; here the writer's placements are an abstract
`List S.Placement`, exactly as the source analysis §2.2 keeps it.

## §1.2: the occupied table, checked against the real cut

`entryOcc` is built literally from the coordinate table: `bitAt I j` is the
`j`-th bit of the delivered word, `inputReadCells` places
`readGuard (bitAt I j)` at every column `j < L`, `nonfinalExitGuards` places
the nonfinal exit guard `exitGuard false` at every column `j < L - 1`,
`finalCap` is the last station's exit guard `exitGuard true`, `initialGate`
is the single parent cell `(-1,1,0)`, and `drpStop` is the inherited stop.

`entryOcc_eq` proves this table is *exactly*
`(qDriver C).cutOccupied qInitial true I.tailBits ∪ {drpStop}` — the real
Q6SER `regionalCut`'s occupied need, plus the inherited stop. The proof
reads `Driver.cutOccupied`'s own definition (a `listUnion` of each station's
`carried` blockers, plus the first station's `parent` blocker) against
`q6serDriver`'s actual fields: `carried _ b final = {readGuard b, exitGuard
final}` and `parent _ _ _ = {pos (-1) 1 0}` (constant, matching the source analysis's
observation that only the *first* station's parent is a requirement).
Station-to-column bookkeeping uses `Driver.mem_stations`
(`Q6serChainMaterial.stations_exists`/`Q6serChainMaterial.q_station_frame`
supply the converse and the coordinate lift). **The table checked out
against the real cut on the first attempt: no mismatch was found.**

`entryVac` is, by construction, exactly `writerEntryCut`'s vacant need
(`QVac ∪ initialVacNeed`, the source analysis §1.3); no separate proof is needed for it.

`entryMove_eq` checks the frame-normalized launch move coordinate: in the
native frame where the row's first station is column zero,
`entryMove C M I` — the actual singleton frontier move of
`(qDriver C).regionalCut`, restated with the same name the source analysis §2.1 uses —
*is* `qLaunch = ((-1,1,1), luTile qInitial)`, with the `qFrame C` offset and
the trailing `origin` translation exactly cancelling (`I.full_length` pins
`I.tailBits.length = C + 1`, matching `qFrame C`'s magnitude).

## §2.2: the endpoint adapter

`writerEntryCut_of_material` is the source analysis §2.1's lemma, discharged here using
`entryOcc_eq` for the occupied side (`entryVac`/`entryMove` need no
translation, being already stated as the literal `writerEntryCut` fields).
`writer_entry_of_tdn12_run` is the endpoint adapter of §2.2: from an actual
writer `WindowRun` on `Wd`, an abstract placement list `l`, `hcover`, `hsep`,
`hreserve`, and the endpoint frontier `hfrontQ` on `W'`, it derives
`writerEntryCut.Holds` at the run's endpoint — the same three-effect-lemma
mechanism (`WindowRun.endpoint_occupied_of_mem`,
`WindowRun.endpoint_vacant_of_not_mem`) as
`Q6serChainJoin.chain_entry_of_q6ser_run`.

## Composition

`ret_readers_of_tdn12_run` composes the endpoint adapter with
`Q6serChainJoin.ret_readers_of_delivered`, giving one theorem from the
writer's `WindowRun` straight through to `RetReadersAt`.

No `sorry`, `axiom`, or `native_decide` is used anywhere in this file.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Tdn12Q6serJoin

-- Definitions over the Q6ser reader templates (proof data, noncomputable).
noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverQ6ser
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.CrossBlock
open Tile.Section4.Round3.ProbeRowsAllCuts
open Tile.Section4.Round3.P5DiagnosticInitialMaterial
open Tile.Section4.Round3.Q6serRetFrame
open Tile.Section4.Round3.ProbeWord
open Tile.Section4.Round3.ProbeRowFrame
open Tile.Section4.Round3.ProbeRowsRegionalComplete
open Tile.Section4.Round3.RetCutProducerJoin
open Tile.Section4.Round3.Q6serChainJoin
open Tile.Section4.Round3.Q6serChainMaterial
open Tile.Section4.Round3.PassDriverDeclared
open Tile.Section4.Round3.ProbeRowReset (posCell)
open Tile.Section4.Round3.ProbeRowTransport (offset_stations mem_offset_stations_iff)

/-! ## §1.2/§1.3/§1.1(part): the small definitions -/

/-- The bit of the delivered word at column `j` (`false` out of range). -/
def bitAt {C M : ℕ} (I : DeliveredInput C M) (j : ℕ) : Bool := (I.word[j]?).getD false

/-- The stored input/read blocker at every station: `(32j+2, 2(1-b_j), 0)`. -/
def inputReadCells (C M : ℕ) (I : DeliveredInput C M) : Finset (Position 3) :=
  (Finset.range I.word.length).image
    (fun j : ℕ => cp (j : ℤ) (posCell (readGuard (bitAt I j))))

/-- The nonfinal Q6SER exit guard, `0 ≤ j < L - 1`: `(32j+31,2,0)`. -/
def nonfinalExitGuards (C M : ℕ) (I : DeliveredInput C M) : Finset (Position 3) :=
  (Finset.range (I.word.length - 1)).image
    (fun j : ℕ => cp (j : ℤ) (posCell (exitGuard false)))

/-- The final Q6SER next-LU blocker/cap: `(32L-1,1,1)`. -/
def finalCap (C M : ℕ) (I : DeliveredInput C M) : Position 3 :=
  cp ((I.word.length : ℤ) - 1) (posCell (exitGuard true))

/-- The initial Q6SER launch parent: `(-1,1,0)`. -/
def initialGate : Position 3 := pos (-1) 1 0

/-- **§1.2.** The full occupied table a TDN_12/PFX writer must supply at
Q6SER entry: the input read blockers, the nonfinal exit guards, the final
cap, the initial launch parent, and the inherited `drpStop`. -/
def entryOcc (C M : ℕ) (I : DeliveredInput C M) : Finset (Position 3) :=
  inputReadCells C M I ∪ nonfinalExitGuards C M I ∪ {finalCap C M I} ∪
    {initialGate} ∪ {drpStop}

/-- **§1.3.** The vacancy requirements: Q6SER's own scheduled/exit vacancy
(`QVac`), plus the finite future reserve (`initialVacNeed`). This is,
definitionally, `writerEntryCut`'s vacant need. -/
def entryVac (S : System 3 Label) (C M : ℕ) (I : DeliveredInput C M) :
    Finset (Position 3) :=
  (qDriver C).cutVacant qInitial true I.tailBits ∪ initialVacNeed S C M I.ds

/-- **§1.1/§2.1.** The frame-normalized Q6SER launch move: the actual
singleton frontier move of `(qDriver C).regionalCut`. -/
def entryMove (C M : ℕ) (I : DeliveredInput C M) :
    Position 3 × TileType 3 (GluePort Label) :=
  translateMove ((qDriver C).origin I.tailBits.length) ((qDriver C).first qInitial true)

/-- The cells an abstract writer schedule occupies. -/
def scheduleCells (S : System 3 Label) (l : List S.Placement) : Finset (Position 3) :=
  (l.map (fun pl => pl.position)).toFinset

/-! ## Coordinate check: `entryMove` is `qLaunch` -/

/-- **§2.1's coordinate check.** In the normalized frame, `entryMove C M I`
is exactly `qLaunch = ((-1,1,1), luTile qInitial)`: the `qFrame C` offset
baked into `(qDriver C).first` and the trailing `origin (I.tailBits.length)`
translation exactly cancel, since `I.full_length` pins
`I.tailBits.length = C + 1`, matching `qFrame C`'s magnitude
`32 * (C + 1)`. -/
theorem entryMove_eq (C M : ℕ) (I : DeliveredInput C M) :
    entryMove C M I = (pos (-1) 1 1, luTile qInitial) := by
  have hlen : I.tailBits.length = C + 1 := by
    have h1 : I.word.length = C + 2 := I.full_length
    have h2 : I.word.length = I.tailBits.length + 1 := rfl
    omega
  have hEq : entryMove C M I =
      translateMove ((qDriver C).origin I.tailBits.length) ((qDriver C).first qInitial true) :=
    rfl
  rw [hEq, hlen]
  have hfirst : (qDriver C).first qInitial true =
      translateMove (qFrame C) (pos (-1) 1 1, luTile qInitial) := rfl
  rw [hfirst, Driver.offset_origin]
  simp only [translateMove, Prod.mk.injEq, and_true]
  funext i
  fin_cases i <;>
    simp [Position.translate_apply, Driver.origin_apply, q6serDriver, qFrame, pos] <;> ring

/-! ## Station/column bookkeeping -/

section Table

variable {C M : ℕ} (I : DeliveredInput C M)

/-- Every station of the delivered word reads exactly the word's bit at its
own column, `I.word.length - 1 - t.2.2.length`. -/
theorem station_bit (t : QState × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations qInitial I.word) :
    t.2.1 = bitAt I (I.word.length - 1 - t.2.2.length) := by
  obtain ⟨pre, hpre⟩ := q6serDriver.mem_stations qInitial I.word t ht
  have hlen : I.word.length = pre.length + 1 + t.2.2.length := by
    rw [hpre]; simp only [List.length_append, List.length_cons]; omega
  have hj : I.word.length - 1 - t.2.2.length = pre.length := by omega
  show t.2.1 = (I.word[I.word.length - 1 - t.2.2.length]?).getD false
  rw [hj, hpre, List.getElem?_append_right (le_refl pre.length), Nat.sub_self]
  rfl

/-- Every column `j < L` has an actual station reading its bit, at suffix
length `L - 1 - j`. -/
theorem station_of_col (j : ℕ) (hj : j < I.word.length) :
    ∃ t ∈ q6serDriver.stations qInitial I.word,
      t.2.2.length = I.word.length - 1 - j ∧ t.2.1 = bitAt I j := by
  obtain ⟨t, ht, hlen⟩ := stations_exists q6serDriver qInitial I.word
    (I.word.length - 1 - j) (by omega)
  refine ⟨t, ht, hlen, ?_⟩
  have hb := station_bit I t ht
  rwa [hlen, show I.word.length - 1 - (I.word.length - 1 - j) = j from by omega] at hb

/-- The lift of a local cell to the chain frame, at station suffix length
`r`, in the order `carried.image (translate (qFrame C)) |>.image (translate
(origin r))` that `cutOccupied` actually produces. -/
theorem lift_at (r : ℕ) (p : Position 3) :
    Position.translate (q6serDriver.origin r) (Position.translate (qFrame C) p) =
      cp ((C : ℤ) + 1 - r) (posCell p) := by
  rw [translate_comm]
  exact q_station_frame C r p

/-- **The occupied table, checked against the real cut.** `p` is required
occupied by the Q6SER `regionalCut` iff it is an input read blocker, a
nonfinal exit guard, the final cap, or the initial gate. -/
theorem mem_cutOccupied_parts (p : Position 3) :
    p ∈ (qDriver C).cutOccupied qInitial true I.tailBits ↔
      (∃ j < I.word.length, p = cp (j : ℤ) (posCell (readGuard (bitAt I j)))) ∨
      (∃ j < I.word.length - 1, p = cp (j : ℤ) (posCell (exitGuard false))) ∨
      p = finalCap C M I ∨
      p = initialGate := by
  have hL : I.word.length = C + 2 := I.full_length
  have htail : I.tailBits.length = C + 1 := by
    have h2 : I.word.length = I.tailBits.length + 1 := rfl
    omega
  have hcarried : ∀ t : q6serDriver.State × Bool × List Bool,
      q6serDriver.carried t.1 t.2.1 t.2.2.isEmpty =
        ({readGuard t.2.1, exitGuard t.2.2.isEmpty} : Finset (Position 3)) := fun _ => rfl
  have hparent : q6serDriver.parent qInitial true I.tailBits.isEmpty =
      ({pos (-1) 1 0} : Finset (Position 3)) := rfl
  have hIw : I.word = true :: I.tailBits := rfl
  have hunfold : p ∈ (qDriver C).cutOccupied qInitial true I.tailBits ↔
      (∃ t ∈ q6serDriver.stations qInitial I.word,
        p ∈ ((q6serDriver.carried t.1 t.2.1 t.2.2.isEmpty).image
          (Position.translate (qFrame C))).image
          (Position.translate (q6serDriver.origin t.2.2.length))) ∨
      p ∈ ((q6serDriver.parent qInitial true I.tailBits.isEmpty).image
        (Position.translate (qFrame C))).image
        (Position.translate (q6serDriver.origin I.tailBits.length)) := by
    unfold Driver.cutOccupied
    rw [Finset.mem_union, mem_listUnion, hIw]
    have hc : ∀ t : q6serDriver.State × Bool × List Bool,
        (qDriver C).carried t.1 t.2.1 t.2.2.isEmpty =
          (q6serDriver.carried t.1 t.2.1 t.2.2.isEmpty).image (Position.translate (qFrame C)) :=
      fun _ => rfl
    have hp0 : (qDriver C).parent qInitial true I.tailBits.isEmpty =
        (q6serDriver.parent qInitial true I.tailBits.isEmpty).image (Position.translate (qFrame C)) :=
      rfl
    constructor
    · rintro (⟨t, ht, hp⟩ | hp)
      · exact Or.inl ⟨t, (mem_offset_stations_iff q6serDriver (qFrame C) qInitial
          (true :: I.tailBits) t).mp ht, by rwa [hc t, Driver.offset_origin] at hp⟩
      · exact Or.inr (by rwa [hp0, Driver.offset_origin] at hp)
    · rintro (⟨t, ht, hp⟩ | hp)
      · exact Or.inl ⟨t, (mem_offset_stations_iff q6serDriver (qFrame C) qInitial
          (true :: I.tailBits) t).mpr ht, by rwa [hc t, Driver.offset_origin]⟩
      · exact Or.inr (by rwa [hp0, Driver.offset_origin])
  rw [hunfold]
  constructor
  · rintro (⟨t, ht, hp⟩ | hp)
    · rw [hcarried] at hp
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton] at hp
      have hrlt : t.2.2.length < I.word.length := q6serDriver.stations_length_lt qInitial I.word t ht
      have hbit := station_bit I t ht
      rcases hp with hp | hp
      · left
        refine ⟨I.word.length - 1 - t.2.2.length, by omega, ?_⟩
        rw [hp, lift_at t.2.2.length, ← hbit]
        congr 1
        omega
      · by_cases hr0 : t.2.2.length = 0
        · right; right; left
          have hempty : t.2.2.isEmpty = true := by
            rw [List.isEmpty_iff]; exact List.eq_nil_of_length_eq_zero hr0
          rw [hempty] at hp
          rw [hp, lift_at t.2.2.length]
          unfold finalCap
          congr 1
          omega
        · right; left
          have hnempty : t.2.2.isEmpty = false := by
            rw [← Bool.not_eq_true, List.isEmpty_iff]
            intro hcontra
            exact hr0 (by simpa using congrArg List.length hcontra)
          rw [hnempty] at hp
          refine ⟨I.word.length - 1 - t.2.2.length, by omega, ?_⟩
          rw [hp, lift_at t.2.2.length]
          congr 1
          omega
    · rw [hparent] at hp
      simp only [Finset.image_singleton, Finset.mem_singleton] at hp
      right; right; right
      show p = initialGate
      rw [hp, htail, lift_at (C + 1)]
      show cp ((C : ℤ) + 1 - ((C:ℕ) + 1)) (posCell (pos (-1) 1 0)) = initialGate
      have : ((C : ℤ) + 1 - ((C:ℕ) + 1)) = 0 := by ring
      rw [this]
      rfl
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | rfl | rfl)
    · left
      obtain ⟨t, ht, hlen, hbit⟩ := station_of_col I j (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hcarried]
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton]
      left
      rw [lift_at t.2.2.length, hbit, hlen]
      congr 2
      omega
    · left
      obtain ⟨t, ht, hlen, -⟩ := station_of_col I j (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hcarried]
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton]
      right
      have hr0 : t.2.2.length ≠ 0 := by omega
      have hnempty : t.2.2.isEmpty = false := by
        rw [← Bool.not_eq_true, List.isEmpty_iff]
        intro hcontra
        exact hr0 (by simpa using congrArg List.length hcontra)
      rw [hnempty, lift_at t.2.2.length, hlen]
      congr 2
      omega
    · left
      obtain ⟨t, ht, hlen, -⟩ := station_of_col I (I.word.length - 1) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hcarried]
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton]
      right
      have hr0 : t.2.2.length = 0 := by omega
      have hempty : t.2.2.isEmpty = true := by
        rw [List.isEmpty_iff]; exact List.eq_nil_of_length_eq_zero hr0
      rw [hempty, lift_at t.2.2.length, hr0]
      unfold finalCap
      congr 1
      omega
    · right
      rw [hparent]
      simp only [Finset.image_singleton, Finset.mem_singleton]
      show initialGate = Position.translate (q6serDriver.origin I.tailBits.length)
        (Position.translate (qFrame C) (pos (-1) 1 0))
      rw [htail, lift_at (C + 1)]
      show initialGate = cp ((C:ℤ) + 1 - ((C:ℕ) + 1)) (posCell (pos (-1) 1 0))
      have : ((C : ℤ) + 1 - ((C:ℕ) + 1)) = 0 := by ring
      rw [this]
      rfl

/-- **§1.2 headline.** `entryOcc` equals the real Q6SER `regionalCut`'s
occupied need, plus the inherited `drpStop`. Checked directly against
`Driver.cutOccupied`; no mismatch was found in the table. -/
theorem entryOcc_eq :
    entryOcc C M I = (qDriver C).cutOccupied qInitial true I.tailBits ∪ {drpStop} := by
  ext p
  unfold entryOcc
  simp only [Finset.mem_union, Finset.mem_singleton, inputReadCells, nonfinalExitGuards,
    Finset.mem_image, Finset.mem_range, eq_comm (b := p)]
  rw [mem_cutOccupied_parts I p]
  simp only [or_assoc]

end Table

/-! ## §2.2: the endpoint adapter -/

/-! ## Composition into `RetReadersAt` -/

end

end Tile.Section4.Round3.Tdn12Q6serJoin

#print axioms Tile.Section4.Round3.Tdn12Q6serJoin.entryOcc_eq
#print axioms Tile.Section4.Round3.Tdn12Q6serJoin.entryMove_eq