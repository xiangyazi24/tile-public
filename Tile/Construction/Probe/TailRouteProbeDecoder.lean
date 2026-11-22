/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ProbeTailRouteProbeGeom
public import Tile.Construction.Chain.ProbeTailRouteCore
public import Tile.Construction.Prefix.ProbeFamily

@[expose] public section


/-!
# The receiver decoder of the typed PROBE station stock (P5T, step 4)

Every tile of the typed PROBE station source (`Tile.Construction.Prefix.ProbeFamily.stationFamily`,
all parities, all 47 countdown states, both bits) has one input face, and its input label names
the tile.  This module writes that down:

* `rcv l`: the tile that receives label `l` (`none` for the external reset start labels and
  for labels that no tile receives), `rface l`: the face it receives on;
* normal forms of the shifted store, run, terminal, return and LO-tail tiles
  (`run_eq`, `term_first_eq`, `ret_eq`, `lo_native_eq`, ...);
* `D f l := if f = rface l then rcv l else none` and **`D_ok : DecoderOK stationFamily.stock D`**:
  every stock tile is decoded from its input label, and every other labelled face of it
  carries a label received on the opposite face (or received by nothing).

All statements are symbolic in the parity, the state, the bit and the indices; the only closed
checks are the source polyline facts of `Tile.Construction.Prefix.ProbeTailRouteProbeGeom`.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.TailRouteProbeDecoder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Chain.ProbeTailRouteCore Tile.Construction.Prefix.ProbeTailRouteProbeGeom
open Tile.Construction.Probe.TailRouteReset (ne_opposite)
open Tile.Construction.Prefix.ProbeState (State step)
open Tile.Construction.Prefix.ProbeReader (Parity Label NorthPort GuidePort Transition
  transition rawTile readerPiece readerPos)
open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile
  bridgeStartTile northCornerTile northRunTile northRunCount sourceStartY sourceStoreY storeX
  evenTerminal oddTerminal rawStorePiece)
open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints returnTile evenLoTail
  oddLoTail)
open Tile.Construction.Prefix.ProbeStationShift (northShift storeBridge
  shiftedStoreTile shiftedStorePiece returnBridge crossesDown crossesIn shiftedReturnTile
  shiftedReturnPiece shiftedLoTail)
open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece incoming outgoing)
open Tile.Construction.Prefix.ProbeStation (nativeLoTile resetKey forkTile
  stationPiece nativePiece)

abbrev T3 := PhysicalTile 3 Label

/-! ## 1. Normal forms -/

/-- The written bit of a transition label. -/
def wOf (tr : Transition) : Bool := (step tr.current tr.readBit).1

/-- The next state of a transition label. -/
def qOf (tr : Transition) : State := (step tr.current tr.readBit).2

/-- The north run length of a transition label. -/
def kOf (tr : Transition) : ℕ := northRunCount tr.readBit (wOf tr)

/-- A tile with three labelled faces. -/
def tile3 (d₁ : Direction 3) (g₁ : Label) (d₂ : Direction 3) (g₂ : Label)
    (d₃ : Direction 3) (g₃ : Label) : T3 := fun e =>
  if e = d₁ then some g₁ else if e = d₂ then some g₂ else if e = d₃ then some g₃ else none

/-- Run tile `i` of the shifted store (the last one feeds the store bridge). -/
def runNF (tr : Transition) (i : ℕ) : T3 :=
  tile2 ym (.north (.northPath tr i)) yp
    (if i + 1 = kOf tr then .north (.bridge tr 0 false) else .north (.northPath tr (i + 1)))

/-- The store bridge. -/
def bridge0NF (tr : Transition) : T3 :=
  tile2 ym (.north (.bridge tr 0 false)) yp (.north (.bridge tr 0 true))

/-- The first terminal tile, entered from the store bridge. -/
def termNF (tr : Transition) : T3 :=
  if tr.parity then tile2 ym (.north (.bridge tr 0 true)) zm (.north (.oddRepair tr 0))
  else tile2 ym (.north (.bridge tr 0 true)) xp (.north (.evenJog tr 0))

/-- Return tile `i` after the north17 shift. -/
def retNF (tr : Transition) (i : ℕ) : T3 :=
  tile2 (rin tr.parity (wOf tr) i)
    (if i = cDown tr.parity (wOf tr) + 1 then .north (.bridge tr 1 true)
     else .north (.returnPath tr i))
    (rout tr.parity (wOf tr) i)
    (if i = cDown tr.parity (wOf tr) then .north (.bridge tr 1 false)
     else if i + 1 < rlen tr.parity (wOf tr) then .north (.returnPath tr (i + 1))
     else .north (.lo tr.parity (qOf tr) 0))

/-- The returning bridge. -/
def bridge1NF (tr : Transition) : T3 :=
  tile2 yp (.north (.bridge tr 1 false)) ym (.north (.bridge tr 1 true))

/-- The LO-tail tile receiving `lo p q k` (`k < 3`); the last one joins the guide. -/
def loNF (p : Parity) (q : State) (k : ℕ) : T3 :=
  tile2 xm (.north (.lo p q k)) xp
    (if k = 2 ∨ (p = true ∧ k = 0) then .guide p q .entrance else .north (.lo p q (k + 1)))

/-- The decision fork of the station with next state `n`. -/
def forkT (p : Parity) (n : State) : T3 :=
  tile3 xm (.guide p n .fork) zp (.north (.lo p n 3)) yp (.resetStart p (resetKey n))

/-- The odd repair tiles. -/
def repNF (tr : Transition) : ℕ → Option T3
  | 0 => some (tile2 zp (.north (.oddRepair tr 0)) xp (.north (.oddRepair tr 1)))
  | 1 => some (tile2 xm (.north (.oddRepair tr 1)) xp (.north (.oddRepair tr 2)))
  | 2 => some (tile2 xm (.north (.oddRepair tr 2)) xp (.north (.oddRepair tr 3)))
  | 3 => some (tile2 xm (.north (.oddRepair tr 3)) zm (.north (.oddRepair tr 4)))
  | 4 => some (tile2 zp (.north (.oddRepair tr 4)) xp (.north (.returnPath tr 0)))
  | _ => none

/-! ## 2. The decoder -/

/-- **The receiving tile of a label.** -/
def rcv : Label → Option T3
  | .north (.lo p q k) =>
      if k < 3 then some (loNF p q k) else if k = 3 then some (rawTile p q false .lu) else none
  | .north (.ln p s e) =>
      some (if e.val = 0 then rawTile p s false .ln else rawTile p s false .pb)
  | .north (.bi p s) => some (rawTile p s false .bl)
  | .north (.cp p s) => some (rawTile p s false .en)
  | .north (.branch p s b) => some (rawTile p s b .branch)
  | .north (.q p s b) => some (rawTile p s b .branchBack)
  | .north (.d p s b) => some (rawTile p s b .branchLow)
  | .north (.sa p s b) => some (startTile p s b)
  | .north (.store tr .saSa2) => some (startSecondTile tr.parity tr.current tr.readBit)
  | .north (.store tr .saSb) => some (bridgeStartTile tr.parity tr.current tr.readBit)
  | .north (.store tr .sbSc) => some (northCornerTile tr.parity tr.current tr.readBit)
  | .north (.northPath tr j) => if j < kOf tr then some (runNF tr j) else none
  | .north (.evenJog tr e) =>
      some (if e.val = 0 then tile2 xm (.north (.evenJog tr 0)) xp (.north (.evenJog tr 1))
        else tile2 xm (.north (.evenJog tr 1)) zm (.north (.evenDrop tr 0)))
  | .north (.evenDrop tr e) =>
      some (if e.val = 0 then tile2 zp (.north (.evenDrop tr 0)) zm (.north (.evenDrop tr 1))
        else tile2 zp (.north (.evenDrop tr 1)) xp (.north (.returnPath tr 0)))
  | .north (.oddRepair tr j) => repNF tr j
  | .north (.returnPath tr j) =>
      if j < rlen tr.parity (wOf tr) then some (retNF tr j) else none
  | .north (.bridge tr n o) =>
      some (if n.val = 0 then (if o then termNF tr else bridge0NF tr)
        else (if o then retNF tr (cDown tr.parity (wOf tr) + 1) else bridge1NF tr))
  | .guide p n .entrance => some (guideTile p n 0)
  | .guide p n (.edge j) => some (guideTile p n ⟨j.val + 1, by omega⟩)
  | .guide p n .fork => some (forkT p n)
  | .resetStart _ _ => none

/-- **The face on which a label is received.** -/
def rface : Label → Direction 3
  | .north (.lo _ _ k) => if k = 3 then zm else xm
  | .north (.ln _ _ _) => xm
  | .north (.bi _ _) => zp
  | .north (.cp _ _) => xm
  | .north (.branch _ _ b) => if b then ym else yp
  | .north (.q _ _ _) => xp
  | .north (.d _ _ b) => if b then ym else yp
  | .north (.sa _ _ _) => xp
  | .north (.store _ .saSa2) => xp
  | .north (.store _ _) => zm
  | .north (.northPath _ _) => ym
  | .north (.evenJog _ _) => xm
  | .north (.evenDrop _ _) => zp
  | .north (.oddRepair _ j) => if j = 0 ∨ j = 4 then zp else xm
  | .north (.returnPath tr j) => rin tr.parity (wOf tr) j
  | .north (.bridge _ n _) => if n.val = 0 then ym else yp
  | .guide _ _ (.edge j) => gin ⟨j.val + 1, by omega⟩
  | .guide _ _ _ => xm
  | .resetStart _ _ => zm

/-- **The PROBE station decoder.** -/
def D (f : Direction 3) (l : Label) : Option T3 := if f = rface l then rcv l else none

/-! ## 3. Decoded tiles -/

/-- A tile is decoded consistently on all its faces. -/
def Spec (x : T3) : Prop := ∀ f l, x f = some l → D f l = none ∨ D f l = some x

theorem spec_tile2 {d₁ d₂ : Direction 3} {g₁ g₂ : Label} (hne : d₁ ≠ d₂)
    (hin : rcv g₁ = some (tile2 d₁ g₁ d₂ g₂)) (hf : rface g₁ = d₁)
    (hout : rface g₂ ≠ d₂ ∨ rcv g₂ = none) : Spec (tile2 d₁ g₁ d₂ g₂) := by
  intro f l h
  simp only [tile2] at h
  by_cases h1 : f = d₁
  · subst h1
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    right
    simp [D, hf, hin]
  · by_cases h2 : f = d₂
    · subst h2
      simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h
      left
      rcases hout with h | h
      · simp [D, Ne.symm h]
      · simp [D, h]
    · simp [h1, h2] at h

theorem spec_tile3 {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : Label} (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃)
    (hin : rcv g₁ = some (tile3 d₁ g₁ d₂ g₂ d₃ g₃)) (hf : rface g₁ = d₁)
    (hout2 : rface g₂ ≠ d₂ ∨ rcv g₂ = none) (hout3 : rface g₃ ≠ d₃ ∨ rcv g₃ = none) :
    Spec (tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro f l h
  simp only [tile3] at h
  by_cases h1 : f = d₁
  · subst h1
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    right
    simp [D, hf, hin]
  · by_cases h2 : f = d₂
    · subst h2
      simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h
      left
      rcases hout2 with h | h
      · simp [D, Ne.symm h]
      · simp [D, h]
    · by_cases h3 : f = d₃
      · subst h3
        simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
        subst h
        left
        rcases hout3 with h | h
        · simp [D, Ne.symm h]
        · simp [D, h]
      · simp [h1, h2, h3] at h

/-! ### Reader -/

section Reader
variable (p : Parity) (s : State) (b : Bool)

theorem spec_lu : Spec (rawTile p s b .lu) := by
  show Spec (tile2 zm _ xp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_ln : Spec (rawTile p s b .ln) := by
  show Spec (tile2 xm _ xp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_pb : Spec (rawTile p s b .pb) := by
  show Spec (tile2 xm _ zm _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_bl : Spec (rawTile p s b .bl) := by
  show Spec (tile2 zp _ xp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_en : Spec (rawTile p s b .en) := by
  show Spec (tile3 xm _ ym _ yp _)
  exact spec_tile3 (by decide) (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    (Or.inl (by simp [rface]; decide))

theorem spec_branch : Spec (rawTile p s b .branch) := by
  show Spec (tile2 (if b then ym else yp) _ xm _)
  exact spec_tile2 (by cases b <;> decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_branchBack : Spec (rawTile p s b .branchBack) := by
  show Spec (tile2 xp _ (if b then yp else ym) _)
  exact spec_tile2 (by cases b <;> decide) rfl rfl
    (Or.inl (by cases b <;> simp [rface] <;> decide))

theorem spec_branchLow : Spec (rawTile p s b .branchLow) := by
  show Spec (tile2 (if b then ym else yp) _ xm _)
  exact spec_tile2 (by cases b <;> decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_reader (q : Position 3) (x : T3) (h : (q, x) ∈ readerPiece p s b) : Spec x := by
  simp only [readerPiece, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
    ⟨-, rfl⟩
  · exact spec_lu p s b
  · exact spec_ln p s b
  · exact spec_pb p s b
  · exact spec_bl p s b
  · exact spec_en p s b
  · exact spec_branch p s b
  · exact spec_branchBack p s b
  · exact spec_branchLow p s b

end Reader

/-! ### Store -/

theorem pos_eq_iff (a b c a' b' c' : ℤ) : pos a b c = pos a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0, by simpa [pos] using congrFun h 1,
      by simpa [pos] using congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem start_lt (b w : Bool) : sourceStartY b + 1 < sourceStoreY w := by
  cases b <;> cases w <;> decide

theorem run_count (b w : Bool) :
    sourceStartY b + (northRunCount b w : ℤ) = sourceStoreY w - 1 := by
  cases b <;> cases w <;> decide

/-- Off the two cells next to the store bridge, the north17 shift keeps a store tile. -/
theorem shifted_eq_self (p : Parity) (s : State) (b : Bool) (q : Position 3) (t : T3)
    (h1 : q ≠ pos (storeX p) (sourceStoreY (step s b).1 - 1) 2)
    (h2 : q ≠ pos (storeX p) (sourceStoreY (step s b).1) 2) :
    shiftedStoreTile p s b q t = t := by
  funext e
  simp [shiftedStoreTile, h1, h2]

section Store
variable (p : Parity) (s : State) (b : Bool)

theorem spec_start : Spec (startTile p s b) := by
  cases p
  · show Spec (tile2 xp _ zp _)
    exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
  · show Spec (tile2 xp _ xm _)
    exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_startSecond : Spec (startSecondTile p s b) := by
  show Spec (tile2 xp _ zp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_bridgeStart : Spec (bridgeStartTile p s b) := by
  show Spec (tile2 zm _ zp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_corner : Spec (northCornerTile p s b) := by
  show Spec (tile2 zm _ yp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

/-- **Normal form of a shifted run tile.** -/
theorem run_eq (i : Fin (northRunCount b (step s b).1)) :
    shiftedStoreTile p s b
      (pos (storeX p) (sourceStartY b + 1 + (i.val : ℤ)) 2) (northRunTile p s b i) =
      runNF (transition p s b) i.val := by
  have hk := run_count b (step s b).1
  have hi := i.isLt
  funext e
  simp only [shiftedStoreTile, runNF, northRunTile, tile2, pos_eq_iff, kOf, wOf, transition]
  by_cases hl : i.val + 1 = northRunCount b (step s b).1
  · have h1 : sourceStartY b + 1 + (i.val : ℤ) = sourceStoreY (step s b).1 - 1 := by
      have : ((i.val + 1 : ℕ) : ℤ) = (northRunCount b (step s b).1 : ℤ) := by rw [hl]
      push_cast at this
      omega
    simp only [h1, true_and, and_self, hl, ↓reduceIte]
    by_cases he : e = yp
    · subst he; simp [show (yp : Direction 3) ≠ ym by decide]
    · simp [he]
  · have h1 : ¬ (sourceStartY b + 1 + (i.val : ℤ) = sourceStoreY (step s b).1 - 1) := by
      intro h
      apply hl
      have : (i.val : ℤ) + 1 = (northRunCount b (step s b).1 : ℤ) := by omega
      exact_mod_cast this
    have h2 : ¬ (sourceStartY b + 1 + (i.val : ℤ) = sourceStoreY (step s b).1) := by
      have : (i.val : ℤ) < northRunCount b (step s b).1 := by exact_mod_cast hi
      omega
    simp [h1, h2, hl]

theorem spec_run (i : ℕ) (hi : i < kOf (transition p s b)) : Spec (runNF (transition p s b) i) := by
  unfold runNF
  refine spec_tile2 (by decide) ?_ rfl (Or.inl ?_)
  · simp only [rcv, hi, ↓reduceIte]
    rfl
  · split_ifs <;> simp [rface] <;> decide

theorem spec_bridge0 : Spec (bridge0NF (transition p s b)) :=
  spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_term : Spec (termNF (transition p s b)) := by
  unfold termNF
  cases p
  · exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
  · exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

/-- The first terminal tile after the north17 shift. -/
theorem term_first_eq (d : Direction 3) (g : Label) (x : ℤ) (hx : storeX p = x) :
    shiftedStoreTile p s b (pos x (sourceStoreY (step s b).1) 2)
      (tile2 ym (.north (.northPath (transition p s b)
        (northRunCount b (step s b).1))) d g) =
      tile2 ym (.north (.bridge (transition p s b) 0 true)) d g := by
  subst hx
  funext e
  simp only [shiftedStoreTile, tile2, pos_eq_iff]
  have : ¬ sourceStoreY (step s b).1 = sourceStoreY (step s b).1 - 1 := by omega
  by_cases he : e = ym
  · subst he; simp [this]
  · simp [this, he]

end Store

/-! ### Return -/

section Return
variable (p : Parity) (s : State) (b : Bool)

theorem rface_ret (tr : Transition) (j : ℕ) :
    rface (.north (.returnPath tr j)) = rin tr.parity (wOf tr) j := rfl

theorem rface_bridge1 (tr : Transition) (o : Bool) : rface (.north (.bridge tr 1 o)) = yp := rfl

theorem rface_lo0 (p : Parity) (q : State) : rface (.north (.lo p q 0)) = xm := rfl

theorem rcv_ret (tr : Transition) (j : ℕ) (h : j < rlen tr.parity (wOf tr)) :
    rcv (.north (.returnPath tr j)) = some (retNF tr j) := by
  simp [rcv, h]

/-- The return normal form at a station, with its parity and written bit. -/
theorem retNF_tr (i : ℕ) : retNF (transition p s b) i =
    tile2 (rin p (step s b).1 i)
      (if i = cDown p (step s b).1 + 1 then .north (.bridge (transition p s b) 1 true)
       else .north (.returnPath (transition p s b) i))
      (rout p (step s b).1 i)
      (if i = cDown p (step s b).1 then .north (.bridge (transition p s b) 1 false)
       else if i + 1 < rlen p (step s b).1 then .north (.returnPath (transition p s b) (i + 1))
       else .north (.lo p (step s b).2 0)) := rfl

theorem toward_rin (w : Bool) (i : ℕ) :
    Tile.Construction.Prefix.ProbeNativeReturn.toward (rpt p w i) (rprev p w i) = rin p w i := rfl

theorem toward_rout (w : Bool) (i : ℕ) :
    Tile.Construction.Prefix.ProbeNativeReturn.toward (rpt p w i) (rnext p w i) = rout p w i := rfl

omit p s b in
/-- The face bookkeeping of a shifted return tile, on abstract faces and labels. -/
theorem ret_ite {α : Type} (e rI rO : Direction 3) (dC dI : Prop) [Decidable dC] [Decidable dI]
    (hio : rI ≠ rO) (hC : dC → rO = ym) (hI : dI → rI = yp) (hCI : ¬ (dC ∧ dI))
    (A B X Y : α) :
    (if dC ∧ e = ym then some A else if dI ∧ e = yp then some B
      else if e = rI then some X else if e = rO then some Y else none) =
    (if e = rI then some (if dI then B else X)
      else if e = rO then some (if dC then A else Y) else none) := by
  have hyy : (ym : Direction 3) ≠ yp := by decide
  by_cases hc : dC <;> by_cases hi : dI <;> by_cases h1 : e = rI <;> by_cases h2 : e = rO <;>
    simp_all

/-- **Normal form of a shifted return tile.** -/
theorem ret_eq (i : Fin (returnPoints p (step s b).1).length) :
    shiftedReturnTile p s b i = retNF (transition p s b) i.val := by
  have hlt : i.val < rlen p (step s b).1 := i.isLt
  have hio := ret_in_ne_out p (step s b).1 i.val hlt
  rw [retNF_tr]
  funext e
  simp only [shiftedReturnTile, returnTile, tile2, crossesDown_iff, crossesIn_iff,
    rpt_eq, rprev_eq, rnext_eq, toward_rin, toward_rout, decide_eq_true_eq]
  have hrl : (returnPoints p (step s b).1).length = rlen p (step s b).1 := rfl
  simp only [hrl]
  apply ret_ite e _ _ _ _ hio
  · intro h
    rw [h]
    exact rout_cDown p _
  · intro h
    rw [h]
    exact rin_cIn p _
  · omega

theorem spec_ret (i : ℕ) (hi : i < rlen p (step s b).1)
    (hcin : i ≠ cDown p (step s b).1 + 1) : Spec (retNF (transition p s b) i) := by
  have hio := ret_in_ne_out p (step s b).1 i hi
  rw [retNF_tr]
  simp only [hcin, ↓reduceIte]
  refine spec_tile2 hio ?_ rfl (Or.inl ?_)
  · rw [rcv_ret _ _ hi, retNF_tr]
    simp only [hcin, ↓reduceIte]
  · split_ifs with h1 h2
    · rw [rface_bridge1, h1, rout_cDown]
      decide
    · rw [rface_ret]
      exact (show rin p (step s b).1 (i + 1) ≠ rout p (step s b).1 i by
        rw [ret_in_succ p _ i h2]; exact (ne_opposite _).symm)
    · rw [rface_lo0]
      have : i = rlen p (step s b).1 - 1 := by omega
      rw [this, rout_last]
      decide

theorem spec_ret_in (hcin : cDown p (step s b).1 + 1 < rlen p (step s b).1) :
    Spec (retNF (transition p s b) (cDown p (step s b).1 + 1)) := by
  have hio := ret_in_ne_out p (step s b).1 _ hcin
  have hc : ¬ (cDown p (step s b).1 + 1 = cDown p (step s b).1) := by omega
  rw [retNF_tr]
  simp only [hc, ↓reduceIte]
  refine spec_tile2 hio ?_ ?_ (Or.inl ?_)
  · show some (retNF (transition p s b) (cDown p (step s b).1 + 1)) = _
    rw [retNF_tr]
    simp only [hc, ↓reduceIte]
  · rw [rface_bridge1, rin_cIn]
  · split_ifs with h2
    · rw [rface_ret]
      exact (show rin p (step s b).1 (cDown p (step s b).1 + 1 + 1) ≠
          rout p (step s b).1 (cDown p (step s b).1 + 1) by
        rw [ret_in_succ p _ _ h2]; exact (ne_opposite _).symm)
    · exfalso
      have := cDown_lt p (step s b).1
      omega

theorem spec_bridge1 : Spec (bridge1NF (transition p s b)) := by
  refine spec_tile2 (by decide) rfl rfl (Or.inl ?_)
  rw [rface_bridge1]
  decide

end Return

/-! ### LO tail, guide, fork -/

theorem spec_lo (p : Parity) (q : State) (k : ℕ) (hk : k < 3) : Spec (loNF p q k) := by
  unfold loNF
  refine spec_tile2 (by decide) ?_ ?_ (Or.inl ?_)
  · simp [rcv, hk, loNF]
  · simp only [rface]
    have : k ≠ 3 := by omega
    simp [this]
  · split_ifs with h
    · simp [rface]; decide
    · simp only [rface]
      split_ifs <;> decide

theorem guide_eq (p : Parity) (n : State) (i : Fin 63) :
    guideTile p n i = tile2 (gin i) (.guide p n (incoming i)) (gout i) (.guide p n (outgoing i)) :=
  rfl

theorem spec_guide (p : Parity) (n : State) (i : Fin 63) : Spec (guideTile p n i) := by
  rw [guide_eq]
  refine spec_tile2 (guide_in_ne_out i) ?_ ?_ (Or.inl ?_)
  · by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0
      subst this
      rfl
    · have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin 63) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
      have hinc : incoming i = .edge ⟨i.val - 1, by omega⟩ := by simp [incoming, h0]
      rw [hinc]
      show some (guideTile p n ⟨i.val - 1 + 1, _⟩) = _
      rw [hi, guide_eq, hinc]
  · by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0
      subst this
      exact gin_zero.symm
    · have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin 63) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
      simp only [incoming, h0, ↓reduceIte]
      show gin ⟨i.val - 1 + 1, _⟩ = gin i
      rw [hi]
  · by_cases hl : i.val + 1 < 63
    · simp only [outgoing, hl, ↓reduceDIte, rface]
      exact (show gin ⟨i.val + 1, hl⟩ ≠ gout i by
        rw [guide_in_succ i hl]; exact (ne_opposite _).symm)
    · have : i = 62 := Fin.ext (by have := i.isLt; omega)
      subst this
      show xm ≠ gout 62
      rw [gout_last]
      decide

theorem spec_fork (p : Parity) (n : State) : Spec (forkT p n) :=
  spec_tile3 (by decide) (by decide) rfl rfl (Or.inl (by simp [rface]; decide)) (Or.inr rfl)

/-! ## 4. The whole station stock -/

section Station
variable (p : Parity) (s : State) (b : Bool)

theorem store_y_gt (w : Bool) : 1 < sourceStoreY w := by cases w <;> decide

theorem northShift_low (y x y' z : ℤ) (h : y' < y) : northShift y (pos x y' z) = pos x y' z := by
  have : ¬ y ≤ y' := by omega
  simp [northShift, pos, this]

theorem spec_raw_store (q0 : Position 3) (t : T3) (hm : (q0, t) ∈ rawStorePiece p s b) :
    Spec (shiftedStoreTile p s b q0 t) := by
  have hlt := start_lt b (step s b).1
  cases p
  · simp only [rawStorePiece, evenTerminal, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | (⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_start false s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_bridgeStart false s b
    · rw [shifted_eq_self _ _ _ _ _ (by rw [Ne, pos_eq_iff]; omega)
        (by rw [Ne, pos_eq_iff]; omega)]
      exact spec_corner false s b
    · rw [run_eq]
      exact spec_run false s b i i.isLt
    · rw [term_first_eq false s b _ _ 0 rfl]
      exact spec_term false s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by rw [rface_ret, rin_zero]; decide))
  · simp only [rawStorePiece, oddTerminal, ↓reduceIte,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | (⟨i, rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_start true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_startSecond true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_bridgeStart true s b
    · rw [shifted_eq_self _ _ _ _ _ (by rw [Ne, pos_eq_iff]; omega)
        (by rw [Ne, pos_eq_iff]; omega)]
      exact spec_corner true s b
    · rw [run_eq]
      exact spec_run true s b i i.isLt
    · rw [term_first_eq true s b _ _ (-1) rfl]
      exact spec_term true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by rw [rface_ret, rin_zero]; decide))

theorem spec_store (q : Position 3) (x : T3) (h : (q, x) ∈ shiftedStorePiece p s b) : Spec x := by
  simp only [shiftedStorePiece, List.mem_flatMap] at h
  obtain ⟨⟨q0, t⟩, hm, hx⟩ := h
  have hx' : x = (storeBridge p s b).2 ∨ x = shiftedStoreTile p s b q0 t := by
    split_ifs at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · exact Or.inl (congrArg Prod.snd hx)
      · exact Or.inr (congrArg Prod.snd hx)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact Or.inr (congrArg Prod.snd hx)
  rcases hx' with rfl | rfl
  · exact spec_bridge0 p s b
  · exact spec_raw_store p s b q0 t hm

theorem spec_return (q : Position 3) (x : T3) (h : (q, x) ∈ shiftedReturnPiece p s b) :
    Spec x := by
  simp only [shiftedReturnPiece, List.mem_flatMap, List.mem_finRange, true_and] at h
  obtain ⟨i, hx⟩ := h
  have hlt : i.val < rlen p (step s b).1 := i.isLt
  by_cases hc : crossesDown p (step s b).1 i = true
  · simp only [hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hci : i.val = cDown p (step s b).1 := by
      rw [crossesDown_iff] at hc; simpa using hc
    rcases hx with hx | hx
    · rw [Prod.mk.injEq] at hx
      rw [hx.2, ret_eq]
      exact spec_ret p s b i.val hlt (by omega)
    · rw [Prod.mk.injEq] at hx
      rw [hx.2]
      exact spec_bridge1 p s b
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rw [Prod.mk.injEq] at hx
    rw [hx.2, ret_eq]
    by_cases hci : i.val = cDown p (step s b).1 + 1
    · rw [hci]
      exact spec_ret_in p s b (by omega)
    · exact spec_ret p s b i.val hlt hci

theorem spec_lotail (q : Position 3) (x : T3)
    (h : (q, x) ∈ (shiftedLoTail p s b).map fun (q, t) => (q, nativeLoTile p s b q t)) :
    Spec x := by
  have hy := store_y_gt (step s b).1
  cases p
  · simp only [shiftedLoTail, evenLoTail, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 5 1 0)
          (tile2 xm (.north (.lo false (step s b).2 0)) xp (.north (.lo false (step s b).2 1))) =
          loNF false (step s b).2 0 := by
        funext e
        simp [nativeLoTile, loNF, pos_eq_iff]
      rw [this]
      exact spec_lo false _ 0 (by decide)
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 6 1 0)
          (tile2 xm (.north (.lo false (step s b).2 1)) xp (.north (.lo false (step s b).2 2))) =
          loNF false (step s b).2 1 := by
        funext e
        simp [nativeLoTile, loNF, pos_eq_iff]
      rw [this]
      exact spec_lo false _ 1 (by decide)
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 7 1 0)
          (tile2 xm (.north (.lo false (step s b).2 2)) zp (.north (.lo false (step s b).2 3))) =
          loNF false (step s b).2 2 := by
        funext e
        by_cases h1 : e = xm
        · subst h1; simp [nativeLoTile, loNF, tile2]; decide
        · by_cases h2 : e = xp
          · subst h2; simp [nativeLoTile, loNF, tile2, show (xp : Direction 3) ≠ zp by decide,
              show (xp : Direction 3) ≠ xm by decide]
          · by_cases h3 : e = zp
            · subst h3; simp [nativeLoTile, loNF, tile2, show (zp : Direction 3) ≠ xp by decide,
                show (zp : Direction 3) ≠ xm by decide]
            · simp [nativeLoTile, loNF, tile2, h1, h2, h3]
      rw [this]
      exact spec_lo false _ 2 (by decide)
  · simp only [shiftedLoTail, oddLoTail, ↓reduceIte, List.map_cons,
      List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨-, rfl⟩ := h
    rw [northShift_low _ _ _ _ (by omega)]
    have : nativeLoTile true s b (pos 7 1 0)
        (tile2 xm (.north (.lo true (step s b).2 0)) zp (.north (.lo true (step s b).2 3))) =
        loNF true (step s b).2 0 := by
      funext e
      by_cases h1 : e = xm
      · subst h1; simp [nativeLoTile, loNF, tile2]; decide
      · by_cases h2 : e = xp
        · subst h2; simp [nativeLoTile, loNF, tile2, show (xp : Direction 3) ≠ zp by decide,
            show (xp : Direction 3) ≠ xm by decide]
        · by_cases h3 : e = zp
          · subst h3; simp [nativeLoTile, loNF, tile2, show (zp : Direction 3) ≠ xp by decide,
              show (zp : Direction 3) ≠ xm by decide]
          · simp [nativeLoTile, loNF, tile2, h1, h2, h3]
    rw [this]
    exact spec_lo true _ 0 (by decide)

/-- **Every tile of a typed PROBE station is decoded consistently.** -/
theorem spec_station (q : Position 3) (x : T3) (h : (q, x) ∈ stationPiece p s b) : Spec x := by
  simp only [stationPiece, nativePiece, List.mem_append, List.mem_singleton] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact spec_reader p s b q x h
  · exact spec_store p s b q x h
  · exact spec_return p s b q x h
  · exact spec_lotail p s b q x h
  · simp only [guidePiece, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h
    obtain ⟨i, -, rfl⟩ := h
    exact spec_guide p _ i
  · rw [Prod.mk.injEq] at h
    rw [h.2]
    exact spec_fork p (step s b).2

end Station

/-- **The PROBE station decoder is consistent on the typed station stock.** -/
theorem D_ok : DecoderOK Tile.Construction.Prefix.ProbeFamily.stationFamily.stock D := by
  intro x hx f l hf
  obtain ⟨p, s, b, q, hm⟩ := (Tile.Construction.Prefix.ProbeFamily.mem_stationFamily_stock_iff x).mp
      hx
  exact spec_station p s b q x hm f l hf

end Tile.Construction.Probe.TailRouteProbeDecoder

#print axioms Tile.Construction.Probe.TailRouteProbeDecoder.spec_reader
#print axioms Tile.Construction.Probe.TailRouteProbeDecoder.run_eq
#print axioms Tile.Construction.Probe.TailRouteProbeDecoder.ret_eq
#print axioms Tile.Construction.Probe.TailRouteProbeDecoder.spec_ret
#print axioms Tile.Construction.Probe.TailRouteProbeDecoder.spec_guide
#print axioms Tile.Construction.Probe.TailRouteProbeDecoder.D_ok
