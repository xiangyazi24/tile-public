/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P5TRouteProbeDecoder

@[expose] public section


/-!
# The typed PROBE station as a chain of decoded bonds (P5T, step 4)

This module prepares the route certificate of the typed PROBE station
`Q6StructuralProbeStation.stationPiece p s b`:

* `Recv v f l` (the tile `v` is the decoded receiver of `l`, on face `f`) and `fib`: one decoded
  bond is the whole forward receiver fibre in every source system over the typed station
  stock (via `P5TRouteProbeDecoder.D_ok`);
* `serial_step`, `serial_join2`, `seg2_serial`: serial chains of two-label tiles;
* normal forms of the station pieces after the north17 shift: `store_eq` (start, run, store
  bridge, terminal), `return_eq` (return path, returning bridge), `lotail_eq` (LO tail joined to
  the guide).

Everything is symbolic in the parity, the state and the bit.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P5TRouteProbeChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.P5TRouteCore Tile.Section4.Round3.P5TRouteProbeGeom
open Tile.Section4.Round3.P5TRouteProbeDecoder
open Tile.Section4.Round3.P5TRouteReset (ne_opposite)
open Tile.Section4.Round3.Q6StructuralProbeState (State step)
open Tile.Section4.Round3.Q6StructuralProbeReader (Parity Label NorthPort GuidePort Transition
  transition rawTile readerPiece readerPos)
open Tile.Section4.Round3.Q6StructuralProbeStore (tile2 startTile startSecondTile
  bridgeStartTile northCornerTile northRunTile northRunCount sourceStartY sourceStoreY storeX
  evenTerminal oddTerminal rawStorePiece)
open Tile.Section4.Round3.Q6StructuralProbeNativeReturn (returnPoints returnPoint returnTile
  evenLoTail oddLoTail)
open Tile.Section4.Round3.Q6StructuralProbeStationShift (northShift storeBridge
  shiftedStoreTile shiftedStorePiece returnBridge crossesDown crossesIn shiftedReturnTile
  shiftedReturnPiece shiftedLoTail)
open Tile.Section4.Round3.Q6StructuralProbeGuide (guideTile guidePiece incoming outgoing)
open Tile.Section4.Round3.Q6StructuralProbeStation (nativeLoTile resetKey forkTile
  stationPiece nativePiece)

abbrev Move := PhysicalMove 3 Label

/-- The typed station stock. -/
abbrev TS : Finset T3 := Q6StructuralProbeFamily.stationFamily.stock

/-! ## 1. Decoded bonds and serial chains -/

/-- `v` is the decoded receiver of `l`, which it carries on face `f`. -/
def Recv (v : T3) (f : Direction 3) (l : Label) : Prop :=
  rcv l = some v ∧ rface l = f ∧ v f = some l

theorem recv_tile2 {d₁ d₂ : Direction 3} {g₁ g₂ : Label}
    (h : rcv g₁ = some (tile2 d₁ g₁ d₂ g₂)) (hf : rface g₁ = d₁) :
    Recv (tile2 d₁ g₁ d₂ g₂) d₁ g₁ :=
  ⟨h, hf, by simp [tile2]⟩

theorem tile2_out {d₁ d₂ : Direction 3} {g₁ g₂ : Label} (h : d₁ ≠ d₂) :
    tile2 d₁ g₁ d₂ g₂ d₂ = some g₂ := by
  simp [tile2, Ne.symm h]

theorem mem_TS (p : Parity) (s : State) (b : Bool) (m : Move) (h : m ∈ stationPiece p s b) :
    m.2 ∈ TS :=
  (Q6StructuralProbeFamily.mem_stationFamily_stock_iff m.2).mpr ⟨p, s, b, m.1, h⟩

/-- Serial chains join at a common move, the junction entered opposite the last direction. -/
theorem serial_join2 {L : Type} [DecidableEq L] (S : System 3 L) (idx : PortIndex 3 L)
    (G : Finset (Position 3)) :
    ∀ (xs : List (PhysicalMove 3 L)) (m : PhysicalMove 3 L) (ys : List (PhysicalMove 3 L))
      (ds es : List (Direction 3)) (inF : Option (Direction 3)) (o : Direction 3),
      ds.length = xs.length → ds.getLast? = some o →
      SerialOK S idx G inF (xs ++ [m]) ds →
      SerialOK S idx G (some o.opposite) (m :: ys) es →
      SerialOK S idx G inF (xs ++ m :: ys) (ds ++ es)
  | [], _, _, _, _, _, _, hl, ho, _, _ => by simp at hl; subst hl; simp at ho
  | [_], _, _, [], _, _, _, hl, _, _, _ => by simp at hl
  | [_], _, _, [d], _, _, _, _, ho, h1, h2 => by
      simp only [List.getLast?_singleton, Option.some.injEq] at ho
      subst ho
      obtain ⟨hnbr, hin, hlat, _⟩ := h1
      exact ⟨hnbr, hin, hlat, h2⟩
  | [_], _, _, _ :: _ :: _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _ :: _, _, _, [], _, _, _, hl, _, _, _ => by simp at hl
  | a :: b :: xs, m, ys, d :: ds, es, inF, o, hl, ho, h1, h2 => by
      obtain ⟨hnbr, hin, hlat, hrest⟩ := h1
      refine ⟨hnbr, hin, hlat, ?_⟩
      have hne : ds ≠ [] := by
        intro h; subst h; simp at hl
      have ho' : ds.getLast? = some o := by
        cases ds with
        | nil => exact absurd rfl hne
        | cons e es' => simpa only [List.getLast?_cons_cons] using ho
      exact serial_join2 S idx G (b :: xs) m ys ds es (some d.opposite) o
        (by simpa using hl) ho' hrest h2

theorem getLast?_range_map (n : ℕ) (hn : 0 < n) (f : ℕ → Direction 3) :
    ((List.range n).map f).getLast? = some (f (n - 1)) := by
  rw [List.getLast?_map, List.getLast?_range]
  simp [show n ≠ 0 by omega]

section Chain

variable (S : System 3 Label) (hstock : S.tileSet = TS) (hstr : ∀ l, 0 < S.glue.strength l)
include hstock hstr

/-- **One decoded bond is the forward receiver fibre.** -/
theorem fib (u v : T3) (o : Direction 3) (l : Label) (hu : u o = some l)
    (hR : Recv v o.opposite l) (hv : v ∈ TS) :
    indexedIncoming S (canonicalIndex S.tileSet) u o = {v} :=
  indexed_eq_singleton S TS hstock hstr D D_ok u v o l hu hv hR.2.2
    (by simp [D, hR.1, hR.2.1])

/-- One serial step out of a two-label tile entered on its input face. -/
theorem serial_step (G : Finset (Position 3)) {inF : Option (Direction 3)} {a c : Move}
    {rest : List Move} {o : Direction 3} {os : List (Direction 3)} {din : Direction 3}
    {lin lout : Label}
    (ha : a.2 = tile2 din lin o lout) (hin : inF = some din) (hne : din ≠ o)
    (hadj : nbr a.1 o = c.1) (hR : Recv c.2 o.opposite lout) (hv : c.2 ∈ TS)
    (hrest : SerialOK S (canonicalIndex S.tileSet) G (some o.opposite) (c :: rest) os) :
    SerialOK S (canonicalIndex S.tileSet) G inF (a :: c :: rest) (o :: os) := by
  refine ⟨hadj, fib S hstock hstr a.2 c.2 o lout (by rw [ha]; exact tile2_out hne) hR hv,
    fun e he => ?_, hrest⟩
  rw [ha]
  by_cases h1 : e = din
  · left; rw [hin, h1]
  · right; left; simp [tile2, h1, he]

/-- **A segment of two-label tiles, given by index functions, followed by one move.** -/
theorem seg2_serial (G : Finset (Position 3)) (n : ℕ) (hn : 0 < n) (P : ℕ → Position 3)
    (din dout : ℕ → Direction 3) (lin lout : ℕ → Label)
    (Lm : List Move) (hL : Lm.length = n)
    (hget : ∀ i (h : i < Lm.length), Lm[i] = (P i, tile2 (din i) (lin i) (dout i) (lout i)))
    (m : Move) (hT : ∀ x ∈ Lm ++ [m], x.2 ∈ TS)
    (hne : ∀ i, i < n → din i ≠ dout i)
    (hadj : ∀ i, i + 1 < n → nbr (P i) (dout i) = P (i + 1))
    (hlink : ∀ i, i + 1 < n → din (i + 1) = (dout i).opposite ∧ lin (i + 1) = lout i)
    (hrcv : ∀ i, i + 1 < n →
      rcv (lin (i + 1)) = some (tile2 (din (i + 1)) (lin (i + 1)) (dout (i + 1)) (lout (i + 1))) ∧
      rface (lin (i + 1)) = din (i + 1))
    (hadjm : nbr (P (n - 1)) (dout (n - 1)) = m.1)
    (hRm : Recv m.2 (dout (n - 1)).opposite (lout (n - 1))) :
    SerialOK S (canonicalIndex S.tileSet) G (some (din 0)) (Lm ++ [m])
      ((List.range n).map dout) := by
  have hmemL : ∀ i (h : i < n), (tile2 (din i) (lin i) (dout i) (lout i)) ∈ TS := by
    intro i h
    have := hT Lm[i] (List.mem_append_left _ (List.getElem_mem (by omega)))
    rwa [hget i (by omega)] at this
  apply serialOK_of_fun S _ G n hn P (fun i => tile2 (din i) (lin i) (dout i) (lout i)) dout
    (din 0) Lm hL hget m hadj
  · intro i hi
    obtain ⟨hl1, hl2⟩ := hlink i hi
    obtain ⟨hr1, hr2⟩ := hrcv i hi
    apply fib S hstock hstr _ _ (dout i) (lout i) (tile2_out (hne i (by omega)))
    · rw [← hl1, ← hl2]
      exact recv_tile2 hr1 hr2
    · exact hmemL (i + 1) hi
  · intro i hi e he
    by_cases h1 : e = din i
    · rcases Nat.eq_zero_or_pos i with h0 | h0
      · left; exact ⟨h0, by rw [h1, h0]⟩
      · right; left
        refine ⟨h0, ?_⟩
        rw [h1]
        have := (hlink (i - 1) (by omega)).1
        rwa [show i - 1 + 1 = i by omega] at this
    · right; right; left
      simp [tile2, h1, he]
  · exact hadjm
  · exact fib S hstock hstr _ _ _ _ (tile2_out (hne (n - 1) (by omega))) hRm
      (hT m (List.mem_append_right _ (List.mem_singleton_self m)))

end Chain

/-! ## 2. Normal forms of the station pieces -/

theorem flatMap_eq_map {α β : Type} (l : List α) (f : α → List β) (g : α → β)
    (h : ∀ a ∈ l, f a = [g a]) : l.flatMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, h a List.mem_cons_self, List.map_cons,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      rfl

theorem map_finRange_val {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f := by
  apply List.ext_getElem <;> simp

section Pieces
variable (p : Parity) (s : State) (b : Bool)

/-- Start of the store (three or four tiles), unchanged by the shift. -/
def startL : List Move :=
  if p then
    [(pos 0 (sourceStartY b) 0, startTile p s b),
     (pos (-1) (sourceStartY b) 0, startSecondTile p s b),
     (pos (-1) (sourceStartY b) 1, bridgeStartTile p s b),
     (pos (-1) (sourceStartY b) 2, northCornerTile p s b)]
  else
    [(pos 0 (sourceStartY b) 0, startTile p s b),
     (pos 0 (sourceStartY b) 1, bridgeStartTile p s b),
     (pos 0 (sourceStartY b) 2, northCornerTile p s b)]

/-- Cell of run tile `i`. -/
def runP (i : ℕ) : Position 3 := pos (storeX p) (sourceStartY b + 1 + (i : ℤ)) 2

/-- The north run. -/
def runL : List Move :=
  (List.range (kOf (transition p s b))).map fun i => (runP p b i, runNF (transition p s b) i)

/-- The terminal, shifted one step north. -/
def termL : List Move :=
  if p then
    [(pos (-1) (sourceStoreY (step s b).1 + 1) 2, termNF (transition p s b)),
     (pos (-1) (sourceStoreY (step s b).1 + 1) 1,
        tile2 zp (.north (.oddRepair (transition p s b) 0)) xp
          (.north (.oddRepair (transition p s b) 1))),
     (pos 0 (sourceStoreY (step s b).1 + 1) 1,
        tile2 xm (.north (.oddRepair (transition p s b) 1)) xp
          (.north (.oddRepair (transition p s b) 2))),
     (pos 1 (sourceStoreY (step s b).1 + 1) 1,
        tile2 xm (.north (.oddRepair (transition p s b) 2)) xp
          (.north (.oddRepair (transition p s b) 3))),
     (pos 2 (sourceStoreY (step s b).1 + 1) 1,
        tile2 xm (.north (.oddRepair (transition p s b) 3)) zm
          (.north (.oddRepair (transition p s b) 4))),
     (pos 2 (sourceStoreY (step s b).1 + 1) 0,
        tile2 zp (.north (.oddRepair (transition p s b) 4)) xp
          (.north (.returnPath (transition p s b) 0)))]
  else
    [(pos 0 (sourceStoreY (step s b).1 + 1) 2, termNF (transition p s b)),
     (pos 1 (sourceStoreY (step s b).1 + 1) 2,
        tile2 xm (.north (.evenJog (transition p s b) 0)) xp
          (.north (.evenJog (transition p s b) 1))),
     (pos 2 (sourceStoreY (step s b).1 + 1) 2,
        tile2 xm (.north (.evenJog (transition p s b) 1)) zm
          (.north (.evenDrop (transition p s b) 0))),
     (pos 2 (sourceStoreY (step s b).1 + 1) 1,
        tile2 zp (.north (.evenDrop (transition p s b) 0)) zm
          (.north (.evenDrop (transition p s b) 1))),
     (pos 2 (sourceStoreY (step s b).1 + 1) 0,
        tile2 zp (.north (.evenDrop (transition p s b) 1)) xp
          (.north (.returnPath (transition p s b) 0)))]

theorem northShift_at (y x z : ℤ) : northShift y (pos x y z) = pos x (y + 1) z := by
  simp [northShift, pos]

/-- **Normal form of the shifted store.** -/
theorem store_eq :
    shiftedStorePiece p s b = startL p s b ++ runL p s b ++ storeBridge p s b :: termL p s b := by
  have hlt := start_lt b (step s b).1
  have hk := run_count b (step s b).1
  have hrun : ((List.finRange (northRunCount b (step s b).1)).map fun i =>
      (pos (storeX p) (sourceStartY b + 1 + (i.val : ℤ)) 2, northRunTile p s b i)).flatMap
        (fun (qt : Position 3 × T3) =>
          if qt.1 = pos (storeX p) (sourceStoreY (step s b).1) 2 then
            [storeBridge p s b, (northShift (sourceStoreY (step s b).1) qt.1,
              shiftedStoreTile p s b qt.1 qt.2)]
          else [(northShift (sourceStoreY (step s b).1) qt.1,
              shiftedStoreTile p s b qt.1 qt.2)]) = runL p s b := by
    rw [List.flatMap_map, flatMap_eq_map _ _
      (fun i : Fin (northRunCount b (step s b).1) =>
        (runP p b i.val, runNF (transition p s b) i.val))]
    · exact map_finRange_val _ (fun i => (runP p b i, runNF (transition p s b) i))
    · intro i _
      have hi := i.isLt
      have hne : ¬ pos (storeX p) (sourceStartY b + 1 + (i.val : ℤ)) 2 =
          pos (storeX p) (sourceStoreY (step s b).1) 2 := by
        rw [pos_eq_iff]
        have : (i.val : ℤ) < northRunCount b (step s b).1 := by exact_mod_cast hi
        omega
      simp only [hne, ↓reduceIte, List.cons.injEq, and_true]
      rw [northShift_low _ _ _ _ (by
        have : (i.val : ℤ) < northRunCount b (step s b).1 := by exact_mod_cast hi
        omega), run_eq]
      rfl
  unfold shiftedStorePiece rawStorePiece
  simp only []
  rw [List.flatMap_append, List.flatMap_append, hrun]
  have hlt' : sourceStartY b < sourceStoreY (step s b).1 := by omega
  have hne1 : sourceStartY b ≠ sourceStoreY (step s b).1 - 1 := by omega
  have hne2 : sourceStartY b ≠ sourceStoreY (step s b).1 := by omega
  have hyy : ¬ sourceStoreY (step s b).1 = sourceStoreY (step s b).1 - 1 := by omega
  cases p
  · simp [evenTerminal, startL, termL, pos_eq_iff, storeX, hne1, hne2, hyy, northShift_at,
      northShift_low _ _ _ _ hlt', shifted_eq_self, term_first_eq false s b _ _ 0 rfl]
    rfl
  · simp [oddTerminal, startL, termL, pos_eq_iff, storeX, hne1, hne2, hyy, northShift_at,
      northShift_low _ _ _ _ hlt', shifted_eq_self, term_first_eq true s b _ _ (-1) rfl]
    rfl

/-- Return tile `i` with its shifted cell. -/
def retMove (i : ℕ) : Move := (rcell p (step s b).1 i, retNF (transition p s b) i)

/-- The return path up to the crossing tile. -/
def retA : List Move := (List.range (cDown p (step s b).1 + 1)).map (retMove p s b)

/-- The return path after the returning bridge. -/
def retB : List Move :=
  (List.range (rlen p (step s b).1 - (cDown p (step s b).1 + 1))).map
    fun j => retMove p s b (cDown p (step s b).1 + 1 + j)

theorem returnBridge_eq :
    returnBridge p s b = (bridgeCell p (step s b).1, bridge1NF (transition p s b)) := rfl

/-- **Normal form of the shifted return path.** -/
theorem return_eq : shiftedReturnPiece p s b = retA p s b ++ returnBridge p s b :: retB p s b := by
  have hc := cDown_lt p (step s b).1
  let G : ℕ → List Move := fun i =>
    if i = cDown p (step s b).1 then [retMove p s b i, returnBridge p s b] else [retMove p s b i]
  have h1 : shiftedReturnPiece p s b = (List.range (rlen p (step s b).1)).flatMap G := by
    have hfin : List.range (rlen p (step s b).1) =
        (List.finRange (returnPoints p (step s b).1).length).map (fun i => i.val) := by
      apply List.ext_getElem <;> simp [rlen]
    rw [hfin, List.flatMap_map]
    unfold shiftedReturnPiece
    apply List.flatMap_congr
    intro i _
    simp only [G, crossesDown_iff, decide_eq_true_eq, rpt_eq]
    have hcell : northShift (sourceStoreY (step s b).1)
        (pos (rpt p (step s b).1 i).1 (rpt p (step s b).1 i).2.1 (rpt p (step s b).1 i).2.2) =
        rcell p (step s b).1 i.val := northShift_cp _ _
    rw [hcell, ret_eq]
    rfl
  have hA : (List.range (cDown p (step s b).1 + 1)).flatMap G =
      retA p s b ++ [returnBridge p s b] := by
    rw [List.range_succ, List.flatMap_append,
      flatMap_eq_map (List.range (cDown p (step s b).1)) G (retMove p s b) (by
        intro i hi
        have : i ≠ cDown p (step s b).1 := by rw [List.mem_range] at hi; omega
        simp [G, this])]
    simp [G, retA, List.range_succ]
  have hB : ((List.range (rlen p (step s b).1 - (cDown p (step s b).1 + 1))).map
      (fun j => cDown p (step s b).1 + 1 + j)).flatMap G = retB p s b := by
    rw [List.flatMap_map, flatMap_eq_map (List.range (rlen p (step s b).1 -
        (cDown p (step s b).1 + 1))) _ (fun j => retMove p s b (cDown p (step s b).1 + 1 + j))
      (by
        intro j _
        have : cDown p (step s b).1 + 1 + j ≠ cDown p (step s b).1 := by omega
        simp [G, this])]
    rfl
  have hsplit : List.range (rlen p (step s b).1) = List.range (cDown p (step s b).1 + 1) ++
      (List.range (rlen p (step s b).1 - (cDown p (step s b).1 + 1))).map
        (fun j => cDown p (step s b).1 + 1 + j) := by
    rw [← List.range_add]
    congr 1
    omega
  rw [h1, hsplit, List.flatMap_append, hA, hB]
  simp

/-- The LO tail, joined to the guide. -/
def loL : List Move :=
  if p then [(pos 7 1 0, loNF p (step s b).2 0)]
  else [(pos 5 1 0, loNF p (step s b).2 0), (pos 6 1 0, loNF p (step s b).2 1),
    (pos 7 1 0, loNF p (step s b).2 2)]

theorem native_other (q : Position 3) (t : T3) (h : q ≠ pos 7 1 0) :
    nativeLoTile p s b q t = t := by
  funext e
  simp [nativeLoTile, h]

theorem native_seven (g g' : Label) :
    nativeLoTile p s b (pos 7 1 0) (tile2 xm g zp g') =
      tile2 xm g xp (.guide p (step s b).2 .entrance) := by
  have hxz : (xp : Direction 3) ≠ zp := by decide
  have hxx : (xp : Direction 3) ≠ xm := by decide
  have hzx : (zp : Direction 3) ≠ xm := by decide
  have hzx' : (zp : Direction 3) ≠ xp := by decide
  funext e
  by_cases h1 : e = xm
  · subst h1; simp [nativeLoTile, tile2, Ne.symm hzx, Ne.symm hxx]
  · by_cases h2 : e = xp
    · subst h2; simp [nativeLoTile, tile2, hxz, hxx]
    · by_cases h3 : e = zp
      · subst h3; simp [nativeLoTile, tile2, hzx, hzx']
      · simp [nativeLoTile, tile2, h1, h2, h3]

/-- **Normal form of the LO tail.** -/
theorem lotail_eq :
    ((shiftedLoTail p s b).map fun (q, t) => (q, nativeLoTile p s b q t)) = loL p s b := by
  have hy := store_y_gt (step s b).1
  cases p
  · simp only [shiftedLoTail, evenLoTail, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, loL]
    rw [northShift_low _ _ _ _ (by omega), northShift_low _ _ _ _ (by omega),
      northShift_low _ _ _ _ (by omega), native_other _ _ _ _ _ (by simp [pos_eq_iff]),
      native_other _ _ _ _ _ (by simp [pos_eq_iff]), native_seven]
    rfl
  · simp only [shiftedLoTail, oddLoTail, ↓reduceIte, List.map_cons, List.map_nil, loL]
    rw [northShift_low _ _ _ _ (by omega), native_seven]
    rfl

/-- **The station in normal form.** -/
theorem station_eq : stationPiece p s b =
    readerPiece p s b ++ (startL p s b ++ (runL p s b ++ (storeBridge p s b :: (termL p s b ++
      (retA p s b ++ (returnBridge p s b :: (retB p s b ++ (loL p s b ++
        (guidePiece p (step s b).2 ++ [(pos 31 1 0, forkTile p s b)]))))))))) := by
  rw [stationPiece, nativePiece, store_eq, return_eq, lotail_eq]
  simp only [List.append_assoc, List.cons_append]

end Pieces

end Tile.Section4.Round3.P5TRouteProbeChain
