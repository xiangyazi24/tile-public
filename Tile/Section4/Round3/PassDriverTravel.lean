/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriver
public import Tile.Section4.Round3.TravelV2Gen.Checks

@[expose] public section


/-!
# The TRAVEL v2 pass as a pass driver (P11, one R1 pass)

TRAVEL (ROUND3 §1.6 修订 4, §6.12; R4 R4-4) is an R1 pass: one station per bit of the
row, each station the concrete restart-fixture body with its continuation labels
refined by the state of the minimised bit-level TRAVEL v2 driver (`trv.py`
`build(variant="v2")`, 516 states).  At the end of the row the decision fork of the
last station exposes, at the station-local cell `(31, 2, 0)`, the head of the keyed
route of the key the driver ends in: `TRVcD`/`TRVcT` (continue), `TRVnD`/`TRVnT` (next
TRAVEL stage), `TRVdlyD`/`TRVdlyT` (the DELAY stage), `TRVtdn` (TRANSFER_DOWN).

**The stock** is the complete F_0 family of `fam.py` (`f0_parts`: TRAVEL stations and
keyed routes, DELAY stations and routes in both pass modes, the TRANSFER_DOWN bridge and
stub, the entry gates; 309,509 types over 310,602 labels) plus the all-blank occupancy
guard.  Every receiver fact below is a fact about this whole family stock, checked by
the kernel through the packed index of `Tile.Checker.PackedStock`.  The other families
`F_1 … F_3` and the old stocks of the full census union are not part of this stock.

**This module** packages the data as a `PassDriver.Driver` per generation parity,
discharges the finite `Obligations` from the kernel-checked template facts
(`TravelV2Gen.Checks.tpl_all`) and the stock checks (`stock_checks`), and derives:

* `travel_pass_forced`: for every word and every pass cut, one forced prefix whose
  placements are the station schedule of the word and whose endpoint frontier is exactly
  the declared handoff;
* `travel_pass_exit`: that handoff is the head of the route of the key the driver run
  ends in, one of the seven TRAVEL keys.

The hypotheses are exactly those of `Driver.pass_forced`: the system's stock, glue and
temperature, the liveness of the row's last state, and the `PassCut` at the start.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverTravel

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.PackedTable Tile.Checker.PackedStock Tile.Checker.PackedRoute
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.TravelV2Gen

/-- The labels of the F_0 stock. -/
abbrev Label := Fin L

/-- Every label has strength one. -/
def physics : GluePhysics Label where
  strength := fun _ => 1

/-- The generation parity of a pass (`trv.py` `pi = "e"`, `"o"`). -/
inductive Parity
  | even
  | odd
  deriving DecidableEq

/-- The table index of a parity. -/
def Parity.idx : Parity → ℕ
  | .even => 0
  | .odd => 1

theorem Parity.idx_lt (p : Parity) : p.idx < 2 := by cases p <;> decide

/-- A bit as `0` or `1`. -/
def bnat (b : Bool) : ℕ := cond b 1 0

theorem bnat_lt (b : Bool) : bnat b < 2 := by cases b <;> decide

theorem NS_eq : NS = 516 := (rfl)

/-! ## The driver -/

theorem stepN_lt (s : Fin NS) (b : Bool) : stepN s.val (bnat b) < NS := by
  have h := driver_all (2 * s.val + bnat b) (by have := s.isLt; have := bnat_lt b; omega)
  simp only [driverOK, Bool.and_eq_true, blt_iff] at h
  exact h.1

set_option maxHeartbeats 200000 in
set_option maxRecDepth 512 in
/-- The transition of the TRAVEL v2 driver, bounded independently of table certificates. -/
noncomputable def step (s : Fin NS) (b : Bool) : Fin NS :=
  ⟨stepN s.val (bnat b) % NS, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 512 in
/-- On installed states, the bounded transition retains the original raw table value. -/
theorem step_val_eq (s : Fin NS) (b : Bool) :
    (step s b).val = stepN s.val (bnat b) :=
  Nat.mod_eq_of_lt (stepN_lt s b)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 512 in
/-- The bounded transition equals the original installed transition, including its type. -/
theorem step_eq_legacy (s : Fin NS) (b : Bool) :
    step s b = (⟨stepN s.val (bnat b), stepN_lt s b⟩ : Fin NS) := by
  apply Fin.ext
  exact step_val_eq s b

/-- The live key code of a state (`0`: no live key). -/
noncomputable def keyCode (s : Fin NS) : ℕ := keyTab.get s.val

/-- The template index of `(parity, state, bit)`. -/
def tIdx (p : Parity) (s : Fin NS) (b : Bool) : ℕ := (p.idx * NS + s.val) * 2 + bnat b

theorem tIdx_lt (p : Parity) (s : Fin NS) (b : Bool) : tIdx p s b < 2064 := by
  have := p.idx_lt; have := s.isLt; have := bnat_lt b
  simp only [tIdx, NS_eq] at *
  omega

theorem tIdx_p (p : Parity) (s : Fin NS) (b : Bool) :
    Nat.div (tIdx p s b) (Nat.mul 2 NS) = p.idx := by
  have := p.idx_lt; have := s.isLt; have := bnat_lt b
  simp only [tIdx, NS_eq, raw_div, raw_mul] at *
  omega

theorem tIdx_s (p : Parity) (s : Fin NS) (b : Bool) :
    Nat.mod (Nat.div (tIdx p s b) 2) NS = s.val := by
  have := p.idx_lt; have := s.isLt; have := bnat_lt b
  simp only [tIdx, NS_eq, raw_div, raw_mod] at *
  omega

theorem tIdx_b (p : Parity) (s : Fin NS) (b : Bool) : Nat.mod (tIdx p s b) 2 = bnat b := by
  have := p.idx_lt; have := s.isLt; have := bnat_lt b
  simp only [tIdx, NS_eq, raw_mod] at *
  omega

/-- The shift from a station to the previous one: 32 cells west. -/
def shift : Position 3 := ![-32, 0, 0]

/-- **The TRAVEL v2 pass at one parity as a pass driver.** -/
noncomputable def travelDriver (p : Parity) : Driver 3 Label where
  State := Fin NS
  step := step
  shift := shift
  template := fun s b => (tplEnts (tIdx p s b)).map (decode stock)
  first := fun s _ => decode stock (kLU, luRow p.idx s.val)
  exit := fun s b final =>
    cond final (decode stock (kFinal, resetRow p.idx (keyCode (step s b))))
      (decode stock (kNext, luRow p.idx (step s b).val))
  carried := fun _ b final => {keyPos (kRead (bnat b)), keyPos (cond final kNext kFinal)}
  parent := fun _ _ _ => {keyPos kParent}
  live := fun s b => !(Nat.beq (keyCode (step s b)) 0)

/-! ## Unpacking the template check -/

/-- The facts of one checked template. -/
structure TplFacts (p : Parity) (s : Fin NS) (b : Bool) : Prop where
  long : 1 < (tplEnts (tIdx p s b)).length
  route : routeCheck stock (baseMask (bnat b)) (tplEnts (tIdx p s b)) = true
  head : headOK (tplEnts (tIdx p s b)) (luRow p.idx s.val) = true
  fork : ((tplEnts (tIdx p s b)).getLastD (0, 0)).1 = kFork
  cells : ∀ e ∈ tplEnts (tIdx p s b), keyOK e.1 = true
  nonfinal : stepCheck stock (foldMask (setOcc (baseMask (bnat b)) kFinal)
      (tplEnts (tIdx p s b)).dropLast) ((tplEnts (tIdx p s b)).getLastD (0, 0))
      (kNext, luRow p.idx (step s b).val) = true
  final : keyCode (step s b) = 0 ∨ stepCheck stock (foldMask (setOcc (baseMask (bnat b)) kNext)
      (tplEnts (tIdx p s b)).dropLast) ((tplEnts (tIdx p s b)).getLastD (0, 0))
      (kFinal, resetRow p.idx (keyCode (step s b))) = true

set_option maxHeartbeats 200000 in
set_option maxRecDepth 512 in
theorem tplFacts (p : Parity) (s : Fin NS) (b : Bool) : TplFacts p s b := by
  have h := tpl_all (tIdx p s b) (tIdx_lt p s b)
  simp only [tplOK, tIdx_p, tIdx_s, tIdx_b, Bool.and_eq_true, Bool.or_eq_true, blt_iff,
    beq_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
  · simpa only [step_val_eq] using h6
  · simpa only [keyCode, step_val_eq] using h7

/-! ## Positions -/

/-- The LU of a station is the next-LU cell of the previous station, one pitch back. -/
theorem keyPos_kNext_shift : keyPos kLU = Position.translate shift (keyPos kNext) := by
  funext a; fin_cases a <;> decide

/-- The parent blocker of a station is the fork of the previous station, one pitch back. -/
theorem keyPos_kFork_shift : keyPos kParent = Position.translate shift (keyPos kFork) := by
  funext a; fin_cases a <;> decide

theorem shift_two : shift 2 = 0 := by decide

theorem occ_zero (k : ℕ) : occ 0 k = false := by
  cases h : occ 0 k
  · rfl
  · rw [occ_iff] at h; simp at h

theorem occ_base (b k : ℕ) : occ (baseMask b) k = true ↔ k = kParent ∨ k = kRead b := by
  simp only [baseMask, occ_setOcc, occ_zero, Bool.false_eq_true, false_or]

/-- The occupied mask of a full station check represents the carried and parent
blockers exactly. -/
theorem represents_blockers (b : Bool) (final : Bool) :
    Represents (setOcc (baseMask (bnat b)) (cond final kNext kFinal))
      ({keyPos (kRead (bnat b)), keyPos (cond final kNext kFinal)} ∪ {keyPos kParent}) := by
  intro k
  rw [occ_setOcc, occ_base]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    keyPos_injective.eq_iff]
  tauto

theorem getLastD_eq (ents : List (ℕ × ℕ)) (h : ents ≠ []) :
    ents.getLastD (0, 0) = ents.getLast h := by
  cases ents using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton l a => simp

theorem getLast_decomp (ents : List (ℕ × ℕ)) (h : ents ≠ []) :
    ents = ents.dropLast ++ [ents.getLastD (0, 0)] := by
  rw [getLastD_eq ents h]
  exact (List.dropLast_append_getLast h).symm

/-- The full station route (template followed by its exit) passes the Boolean check
with the carried and parent blockers occupied. -/
theorem full_route (p : Parity) (s : Fin NS) (b : Bool) (final : Bool)
    (hlive : final = true → keyCode (step s b) ≠ 0) :
    routeCheck stock (setOcc (baseMask (bnat b)) (cond final kNext kFinal))
      (tplEnts (tIdx p s b) ++
        [cond final (kFinal, resetRow p.idx (keyCode (step s b)))
          (kNext, luRow p.idx (step s b).val)]) = true := by
  have F := tplFacts p s b
  set ents := tplEnts (tIdx p s b) with hents
  have hne : ents ≠ [] := by intro h; have := F.long; rw [← hents, h] at this; simp at this
  have hdec := getLast_decomp ents hne
  have hmono : routeCheck stock (setOcc (baseMask (bnat b)) (cond final kNext kFinal)) ents = true := by
    refine routeCheck_mono ents _ _ ?_ ?_ F.route
    · intro k hk; rw [occ_setOcc]; exact Or.inl hk
    · intro k hk
      rw [occ_setOcc] at hk
      rcases hk with hk | rfl
      · exact Or.inl hk
      · right
        intro e he heq
        have := F.cells e he
        simp only [keyOK, Bool.and_eq_true, not_beq_iff] at this
        obtain ⟨⟨⟨⟨-, -⟩, -⟩, hN⟩, hF⟩ := this
        cases final
        · exact hF heq
        · exact hN heq
  rw [hdec, List.append_assoc, List.singleton_append, routeCheck_snoc]
  rw [hdec] at hmono
  simp only [hmono, Bool.true_and]
  cases final with
  | false => exact F.nonfinal
  | true =>
      rcases F.final with h0 | h
      · exact absurd h0 (hlive rfl)
      · exact h

/-! ## The obligations -/

theorem live_iff (p : Parity) (s : Fin NS) (b : Bool) :
    (travelDriver p).live s b = true ↔ keyCode (step s b) ≠ 0 := by
  change (!(Nat.beq (keyCode (step s b)) 0)) = true ↔ _
  exact not_beq_iff _ _

/-- The extent of the TRAVEL templates: the slab `-1 ≤ x ≤ 31`, shift `-32`. -/
noncomputable def travelExtent (p : Parity) : (travelDriver p).Extent where
  axis := 0
  lo := -1
  hi := 31
  Lo := fun q => q 2 ≤ 2 ∧ q ≠ keyPos kParent
  Hi := fun q => q = keyPos kFork ∨ 6 ≤ q 2
  lo_lt_hi := by norm_num
  shift_axis := by show shift 0 = (-1 : ℤ) - 31; decide
  extent := by
    intro s b q hq
    change q ∈ (tplEnts (tIdx p s b)).map (decode stock) at hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    have := (tplFacts p s b).cells e he
    simp only [keyOK, Bool.and_eq_true, ble_iff, raw_div] at this
    simp only [decode, keyPos_apply0]
    omega
  lo_face := by
    intro s b q hq hlo
    change q ∈ (tplEnts (tIdx p s b)).map (decode stock) at hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    have := (tplFacts p s b).cells e he
    simp only [keyOK, Bool.and_eq_true, Bool.or_eq_true, ble_iff, raw_div, raw_mod,
      not_beq_iff] at this
    simp only [decode, keyPos_apply0, keyPos_apply2] at hlo ⊢
    have h0 : e.1 / 4096 = 0 := by omega
    obtain ⟨⟨⟨⟨-, h2⟩, -⟩, -⟩, -⟩ := this
    rcases h2 with h2 | ⟨h2a, h2b⟩
    · exact absurd h0 h2
    · exact ⟨by omega, fun h => h2b (keyPos_injective h)⟩
  hi_face := by
    intro s b q hq hhi
    change q ∈ (tplEnts (tIdx p s b)).map (decode stock) at hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    have := (tplFacts p s b).cells e he
    simp only [keyOK, Bool.and_eq_true, Bool.or_eq_true, ble_iff, raw_div, raw_mod,
      not_beq_iff, beq_iff] at this
    simp only [decode, keyPos_apply0, keyPos_apply2] at hhi ⊢
    have h32 : e.1 / 4096 = 32 := by omega
    obtain ⟨⟨⟨⟨-, -⟩, h3⟩, -⟩, -⟩ := this
    rcases h3 with (h3 | h3) | h3
    · exact absurd h32 h3
    · exact Or.inl (by rw [h3])
    · exact Or.inr (by omega)
  faces_apart := by
    rintro q (rfl | h6) ⟨h1, h2⟩
    · exact h2 keyPos_kFork_shift.symm
    · change Position.translate shift q 2 ≤ 2 at h1
      rw [Position.translate_apply, shift_two] at h1
      omega
  exit_extent := by
    intro s b _
    change -1 ≤ keyPos kFinal 0 ∧ keyPos kFinal 0 ≤ 31
    rw [keyPos_apply0]; decide
  exit_lo := by
    intro s b _ h
    exfalso
    change keyPos kFinal 0 = -1 at h
    rw [keyPos_apply0] at h; revert h; decide

/-- A station route with its exit, as decoded table entries. -/
theorem station_entries (p : Parity) (s : Fin NS) (b : Bool) (final : Bool) :
    (travelDriver p).template s b ++ [(travelDriver p).exit s b final] =
      (tplEnts (tIdx p s b) ++
        [cond final (kFinal, resetRow p.idx (keyCode (step s b)))
          (kNext, luRow p.idx (step s b).val)]).map (decode stock) := by
  rw [List.map_append]
  cases final <;> rfl

/-! ## The pass theorem -/

/-! ## The exit key -/

/-- The seven TRAVEL keys (`trv.py` `VARIANTS["v2"]["keys"]`), in table order. -/
inductive TravelKey
  | contDec
  | contTerm
  | nextDec
  | nextTerm
  | delayDec
  | delayTerm
  | transferDown
  deriving DecidableEq

/-- The table code of a key (`keyTab`). -/
def TravelKey.code : TravelKey → ℕ
  | .contDec => 1
  | .contTerm => 2
  | .nextDec => 3
  | .nextTerm => 4
  | .delayDec => 5
  | .delayTerm => 6
  | .transferDown => 7

/-- The key of a code. -/
def keyOfCode : ℕ → Option TravelKey
  | 1 => some .contDec
  | 2 => some .contTerm
  | 3 => some .nextDec
  | 4 => some .nextTerm
  | 5 => some .delayDec
  | 6 => some .delayTerm
  | 7 => some .transferDown
  | _ => none

/-- What the handoff launches: the next pass of the same stage (continue), the first
pass of the next TRAVEL stage, the first DELAY pass, or the TRANSFER_DOWN bridge. -/
inductive ExitKind
  | continueStage
  | nextStage
  | delay
  | transferDown
  deriving DecidableEq

def TravelKey.kind : TravelKey → ExitKind
  | .contDec | .contTerm => .continueStage
  | .nextDec | .nextTerm => .nextStage
  | .delayDec | .delayTerm => .delay
  | .transferDown => .transferDown

/-- The state the driver is in after reading a word. -/
noncomputable def run : Fin NS → List Bool → Fin NS
  | s, [] => s
  | s, b :: w => run (step s b) w

/-- The head of the route of a key at a parity: the tile at `(31, 2, 0)`. -/
noncomputable def headMove (p : Parity) (k : TravelKey) : Position 3 × PhysicalTile 3 Label :=
  decode stock (kFinal, resetRow p.idx k.code)

theorem keyCode_le (s : Fin NS) : keyCode s ≤ 7 := by
  have h := driver_all (2 * s.val) (by have := s.isLt; omega)
  simp only [driverOK, Bool.and_eq_true, ble_iff, raw_div] at h
  simpa [keyCode, show 2 * s.val / 2 = s.val by omega] using h.2

theorem keyOfCode_some (c : ℕ) (h0 : c ≠ 0) (h7 : c ≤ 7) :
    ∃ k, keyOfCode c = some k ∧ k.code = c := by
  interval_cases c
  · exact absurd rfl h0
  all_goals exact ⟨_, rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem lastStation_run (p : Parity) :
    ∀ (w : List Bool) (s : Fin NS) (b : Bool),
      step ((travelDriver p).lastStation s b w).1 ((travelDriver p).lastStation s b w).2 =
        run s (b :: w) := by
  intro w
  induction w with
  | nil => intro s b; rfl
  | cons b' w ih =>
      intro s b
      rw [Driver.lastStation_cons, ih]
      rfl

end Tile.Section4.Round3.PassDriverTravel
