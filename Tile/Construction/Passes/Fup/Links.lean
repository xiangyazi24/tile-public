/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Intake.DeliveryLinkTypes
public import Tile.Construction.Passes.Out.OutgoingDispatch
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-!
# Positive links of the FUP part of a dispatch trunk

The FUP part of the dispatch trunk of a root
(`Tile.Construction.Passes.Out.OutgoingSource.Dispatch`): for every pass `pass : Fin 9`, the placed
moves (`placed P = P.moves.map (P.frame.place ·.1, ·.2)`) of

  `fupStation` columns `0, …, L-1`, `fupPrefix`, `fupSegment` segments `0, …, L-1`, `fupHead`

(the source order fixed by `PieceJoin.fupNext / fupReset / fupFirstSegment / fupSegment / fupHead`)
form one serial chain (`fup_pass_serial`), and the head of each pass links to the first tile of
the next pass (`fup_pass_seam`, `PieceJoin.fupPass`); all nine passes form one serial chain
(`fup_trunk_serial`).

Every link comes from the installed whole-stock route checks of the FUP pieces
(`Tile.Construction.Passes.Fup.All.stationTable_route`,
`Tile.Construction.Passes.Fup.Route.prefix_check / seg_check / head_check`,
`Tile.Construction.Passes.Fup.HandoffCheck.handoff_check`): a passing `rawRouteCheck` step says the
next tile is the unique stock receiver of the current tile's face toward it, hence (through the
checked port index) the two facing faces carry one label (`check_link`).  The exit entry of each
checked piece is the first entry of the next piece in its own offset (literal cells and the origin
recursions).  The FUP tile `fupTile side t` carries the frozen frame
`Tile.Construction.Passes.Fup.String.outerFrame side`, which is the turn `cbpFrameIndex side` of
every dispatch frame (`Root.frame_eq`, `shift` keeps the turn), so `frame_sLink` transports each raw
link to the placed tiles.

No table, stock or entry list is decided here; only the installed checks are consumed.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)
open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt
    rawRouteCheck)

/-! ## 1. Raw links from the route check -/

/-- A positioned raw FUP tile. -/
abbrev RawMove := Position 3 × Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile

/-- A raw face match: `a` lies on face `e` of `b`, the two facing faces carry one label. -/
def RLink (a b : RawMove) : Prop :=
  ∃ e : Direction 3, Position.translate e.step b.1 = a.1 ∧
    ∃ l, b.2 e = some l ∧ a.2 e.opposite = some l

/-- A numeric entry decoded and translated by `v`. -/
def rawAt (v : Position 3) (e : Entry) : RawMove :=
  (Position.translate v (cellPos e.cell), inventoryTileAt e.row)

/-- **One checked route step is a face match**, at every offset. -/
theorem check_link {occ : List Cell} {a b : Entry} {rest : List Entry}
    (h : rawRouteCheck occ (a :: b :: rest) = true) (v : Position 3) :
    RLink (rawAt v a) (rawAt v b) := by
  simp only [rawRouteCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hstep, -⟩, hrecv⟩, -⟩, -⟩ := h
  have hmem : inventoryTileAt b.row ∈
      Tile.Construction.Passes.Fup.PieceGenerated.receivers (inventoryTileAt a.row)
        (Tile.Construction.Passes.Fup.PieceGenerated.cellDir a.cell b.cell) := by
    rw [Tile.Construction.Passes.Fup.PieceGenerated.receivers_indices, hrecv]
    simp
  unfold Tile.Construction.Passes.Fup.PieceGenerated.receivers at hmem
  cases ha : inventoryTileAt a.row (Tile.Construction.Passes.Fup.PieceGenerated.cellDir a.cell
      b.cell) with
  | none => rw [ha] at hmem; simp at hmem
  | some l =>
    rw [ha] at hmem
    dsimp only at hmem
    rw [← Tile.Construction.Passes.Fup.PieceGenerated.portIndex_lookup,
      Tile.Checker.FiniteSingletonTrace.PortIndex.mem_lookup_iff _
        Tile.Construction.Passes.Fup.PieceGenerated.tileSet
            Tile.Construction.Passes.Fup.PieceGenerated.portIndex_check] at hmem
    refine ⟨(Tile.Construction.Passes.Fup.PieceGenerated.cellDir a.cell b.cell).opposite, ?_, l,
        hmem.2, ?_⟩
    · have hb : cellPos b.cell =
          nbr (cellPos a.cell) (Tile.Construction.Passes.Fup.PieceGenerated.cellDir a.cell
              b.cell) := by
        rw [Tile.Construction.Passes.Fup.PieceGenerated.cellPos_nbr, hstep]
      show Position.translate _ (Position.translate v (cellPos b.cell)) =
        Position.translate v (cellPos a.cell)
      rw [hb]
      simp only [nbr, Position.translate, Direction.step_opposite]
      abel
    · show inventoryTileAt a.row
          (Tile.Construction.Passes.Fup.PieceGenerated.cellDir a.cell b.cell).opposite.opposite =
              some l
      rw [Direction.opposite_opposite]; exact ha

theorem check_tail {occ : List Cell} {a b : Entry} {rest : List Entry}
    (h : rawRouteCheck occ (a :: b :: rest) = true) :
    rawRouteCheck (a.cell :: occ) (b :: rest) = true := by
  simp only [rawRouteCheck, Bool.and_eq_true] at h
  exact h.2

/-- A raw chain starting at `x`. -/
def RCh : RawMove → List RawMove → Prop
  | _, [] => True
  | x, y :: l => RLink x y ∧ RCh y l

/-- **A checked route is a raw chain**, at every offset. -/
theorem check_ch (v : Position 3) : ∀ {occ : List Cell} {a : Entry} {rest : List Entry},
    rawRouteCheck occ (a :: rest) = true → RCh (rawAt v a) (rest.map (rawAt v))
  | _, _, [], _ => trivial
  | _, _, _ :: _, h => ⟨check_link h v, check_ch v (check_tail h)⟩

/-- Every suffix of a checked route is checked (with a longer blocker list). -/
theorem check_suffix : ∀ {occ : List Cell} (l : List Entry) {m : List Entry},
    m ≠ [] → rawRouteCheck occ (l ++ m) = true → ∃ occ', rawRouteCheck occ' m = true
  | occ, [], _, _, h => ⟨occ, h⟩
  | occ, a :: l, m, hm, h => by
    obtain ⟨b, rest, hbr⟩ : ∃ b rest, l ++ m = b :: rest := by
      cases hl : l ++ m with
      | nil => exact absurd (List.append_eq_nil_iff.mp hl).2 hm
      | cons b rest => exact ⟨b, rest, rfl⟩
    have h' : rawRouteCheck occ (a :: b :: rest) = true := by
      rw [← hbr]; simpa using h
    have ht := check_tail h'
    rw [← hbr] at ht
    exact check_suffix l hm ht

/-- The last step of a checked route is a face match. -/
theorem check_last_link {occ : List Cell} (l : List Entry) {a b : Entry}
    (h : rawRouteCheck occ (l ++ [a, b]) = true) (v : Position 3) :
    RLink (rawAt v a) (rawAt v b) := by
  obtain ⟨occ', h'⟩ := check_suffix l (by simp) h
  exact check_link h' v

/-! ## 2. Placed FUP tiles -/

/-- A raw FUP move placed by a native frame, spelled for side `side`. -/
def phi (side : Fin 4) (f : NativeFrame) (m : RawMove) : Move :=
  (f.place m.1, fupTile side m.2)

theorem cbpFrameIndex_eq_outerFrame (side : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side =
        Tile.Construction.Passes.Fup.String.outerFrame side := by
  fin_cases side <;> rfl

/-- **Frame transport**: a raw link of FUP tiles is a positive link of the placed tiles,
for a native frame with the FUP outer frame as its turn. -/
theorem sLink_phi {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fup.String.outerFrame side)
    {a b : RawMove} (h : RLink a b) : SLink (phi side f a) (phi side f b) := by
  obtain ⟨e, hpos, l, hb, ha⟩ := h
  have hlink := Tile.Construction.Intake.DeliveryLinks.frame_sLink f a.1 b.1
    (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side) a.2)
    (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side) b.2) e hpos
        (Tile.Construction.Passes.Fup.String.labelName side l)
    (by simp [GlueLift.liftTile_apply, hb]) (by simp [GlueLift.liftTile_apply, ha])
  unfold phi fupTile
  rw [← hf]
  exact hlink

/-! ## 3. Chains of positive links -/

/-- A chain of positive links starting at `x`. -/
def Ch : Move → List Move → Prop
  | _, [] => True
  | x, y :: l => SLink x y ∧ Ch y l

theorem ch_phi {side : Fin 4} {f : NativeFrame} (hf : f.turn =
    Tile.Construction.Passes.Fup.String.outerFrame side) :
    ∀ {x : RawMove} {l : List RawMove}, RCh x l → Ch (phi side f x) (l.map (phi side f))
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨sLink_phi hf h.1, ch_phi hf h.2⟩

theorem serial_cons_iff : ∀ (x : Move) (l : List Move), Serial (x :: l) ↔ Ch x l
  | x, [] => ⟨fun _ => trivial, fun _ => Tile.Construction.Intake.DeliveryLinks.serial_singleton x⟩
  | x, y :: l => by
    have ih := serial_cons_iff y l
    constructor
    · intro h
      refine ⟨h 0 (by simp), ih.mp ?_⟩
      intro i hi
      exact h (i + 1) (by simp at hi ⊢; omega)
    · rintro ⟨hxy, hch⟩ i hi
      cases i with
      | zero => exact hxy
      | succ i =>
        have := ih.mpr hch i (by simp at hi ⊢; omega)
        simpa using this

theorem ch_glue : ∀ {x y : Move} {l m : List Move}, Ch x (l ++ [y]) → Ch y m → Ch x (l ++ y :: m)
  | _, _, [], _, h, hm => ⟨h.1, hm⟩
  | _, _, _ :: _, _, h, hm => ⟨h.1, ch_glue h.2 hm⟩

/-- `l` followed by `y` is a serial chain (`y` is the exit of `l`). -/
def PathTo : List Move → Move → Prop
  | [], _ => True
  | x :: t, y => Ch x (t ++ [y])

theorem path_glue {l m : List Move} {y z : Move} (hl : PathTo l y) (hm : PathTo m z)
    (hh : m.head? = some y) : PathTo (l ++ m) z := by
  cases m with
  | nil => simp at hh
  | cons y' m =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases l with
    | nil => simpa using hm
    | cons x t =>
      show Ch x ((t ++ y' :: m) ++ [z])
      rw [List.append_assoc, List.cons_append]
      exact ch_glue hl hm

theorem serial_of_path {l m : List Move} {y : Move} (hl : PathTo l y) (hm : Serial m)
    (hh : m.head? = some y) : Serial (l ++ m) := by
  cases m with
  | nil => simp at hh
  | cons y' m =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases l with
    | nil => simpa using hm
    | cons x t =>
      rw [List.cons_append, serial_cons_iff]
      exact ch_glue hl ((serial_cons_iff y' m).mp hm)

theorem head?_append_of {l m : List Move} {y : Move} (h : l.head? = some y) :
    (l ++ m).head? = some y := by
  cases l with
  | nil => simp at h
  | cons x t => simpa using h

/-- Serial pieces along `Fin (n+1)`, each ending at the first tile of the next. -/
theorem path_flatMap_succ : ∀ (n : Nat) (g : Fin (n+1) → List Move) (x : Fin (n+1) → Move),
    (∀ c, PathTo (g c) (x c)) → (∀ c : Fin n, (g c.succ).head? = some (x c.castSucc)) →
    PathTo ((List.finRange (n+1)).flatMap g) (x (Fin.last n))
  | 0, g, x, h1, _ => by
    simpa [List.finRange_succ] using h1 0
  | n + 1, g, x, h1, h2 => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have ih := path_flatMap_succ n (fun c => g c.succ) (fun c => x c.succ) (fun c => h1 c.succ)
      (fun c => by
        have h := h2 c.succ
        have hc : c.succ.castSucc = c.castSucc.succ := Fin.ext (by simp)
        rw [hc] at h
        exact h)
    have hlast : (Fin.last n).succ = Fin.last (n+1) := Fin.ext (by simp)
    rw [hlast] at ih
    refine path_glue (h1 0) ih ?_
    have h := h2 0
    have h0 : (0 : Fin (n+1)).castSucc = 0 := Fin.ext (by simp)
    rw [h0] at h
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    exact head?_append_of h

/-- Serial pieces along `Fin n` (`0 < n`). -/
theorem path_flatMap {n : Nat} (hn : 0 < n) (g : Fin n → List Move) (x : Fin n → Move)
    (h1 : ∀ c, PathTo (g c) (x c))
    (h2 : ∀ c d : Fin n, d.val = c.val + 1 → (g d).head? = some (x c)) :
    PathTo ((List.finRange n).flatMap g) (x ⟨n-1, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have h := path_flatMap_succ m g x h1 (fun c => h2 c.castSucc c.succ (by simp))
  have hl : (Fin.last m) = ⟨m + 1 - 1, by omega⟩ := Fin.ext (by simp)
  rwa [hl] at h

theorem head?_flatMap {n : Nat} (hn : 0 < n) (g : Fin n → List Move) {y : Move}
    (h : (g ⟨0, hn⟩).head? = some y) : ((List.finRange n).flatMap g).head? = some y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  rw [List.finRange_succ, List.flatMap_cons]
  have h0 : (⟨0, hn⟩ : Fin (m+1)) = 0 := Fin.ext (by simp)
  rw [h0] at h
  exact head?_append_of h

/-- A checked piece followed by its exit, at offset `v`, placed by `f`. -/
theorem path_of_check {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fup.String.outerFrame side)
    {occ : List Cell} {tbl : List Entry} {ex : Entry} (v : Position 3)
    (h : rawRouteCheck occ (tbl ++ [ex]) = true) :
    PathTo ((tbl.map (rawAt v)).map (phi side f)) (phi side f (rawAt v ex)) := by
  cases tbl with
  | nil => trivial
  | cons a t =>
    have hc := ch_phi hf (check_ch v (show rawRouteCheck occ (a :: (t ++ [ex])) = true from h))
    simpa [PathTo, List.map_append] using hc

theorem serial_of_check {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fup.String.outerFrame side)
    {occ : List Cell} {tbl : List Entry} (v : Position 3) (h : rawRouteCheck occ tbl = true) :
    Serial ((tbl.map (rawAt v)).map (phi side f)) := by
  cases tbl with
  | nil => exact Tile.Construction.Intake.DeliveryLinks.serial_nil
  | cons a t =>
    rw [List.map_cons, List.map_cons, serial_cons_iff]
    exact ch_phi hf (check_ch v h)

theorem head?_placed {side : Fin 4} {f : NativeFrame} {tbl : List Entry} {a : Entry}
    (v : Position 3) (h : tbl.head? = some a) :
    ((tbl.map (rawAt v)).map (phi side f)).head? = some (phi side f (rawAt v a)) := by
  cases tbl with
  | nil => simp at h
  | cons b t => simp only [List.head?_cons, Option.some.injEq] at h; subst h; rfl

/-! ## 4. The FUP pieces of a root -/

/-- The placed moves of a source piece. -/
def placed (P : SourcePiece) : List Move := P.moves.map fun m => (P.frame.place m.1, m.2)

theorem placed_fupMoves (side : Fin 4) (f : NativeFrame) (v : Position 3) (es : List Entry) :
    (fupMoves side v es).map (fun m => (f.place m.1, m.2)) =
        (es.map (rawAt v)).map (phi side f) := by
  simp only [fupMoves, List.map_map]
  rfl

section Root

variable (root : Root)

theorem fupFrame_turn (pass : Fin 9) :
    (root.fupFrame pass).turn = Tile.Construction.Passes.Fup.String.outerFrame root.side := by
  rw [← cbpFrameIndex_eq_outerFrame, ← root.frame_eq]
  rfl

theorem fupWord_length_pos (pass : Fin 9) : 0 < (root.fupWord pass).bits.length := by
  simp [Root.fupWord, Root.rawPhaseWord]

theorem origin_pos {Lb : Type} [DecidableEq Lb] {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    {s : ℤ}
    (h : D.shift = pos s 0 0) (k : ℕ) : D.origin k = pos ((k : ℤ) * s) 0 0 := by
  funext a
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply, h]
  fin_cases a <;> simp [pos]

theorem stationOrigin_pos {Lb : Type} [DecidableEq Lb]
    {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    (h : D.shift = pos (-32) 0 0) {L c : ℕ} (hc : c < L) :
    stationOrigin D L c = pos (32 * (c : ℤ)) 0 0 := by
  unfold stationOrigin
  rw [origin_pos h, origin_pos h]
  funext a
  fin_cases a <;> simp [pos, Position.translate_apply] <;> omega

theorem fupStationOrigin (p : Bool) {L c : ℕ} (hc : c < L) :
    stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver p) L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

theorem columnOrigin_eq {L c : ℕ} (hc : c < L) : columnOrigin L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

theorem routeOrigin (j : Fin 9) (p : Bool) (k : ℕ) :
    (Tile.Construction.Passes.Fup.Route.routeDriver j p).origin k = pos (32 * (k : ℤ)) 0 0 := by
  rw [origin_pos (s := 32) rfl]
  congr 1
  ring

theorem rawAt_eq (u u' x x' y z : ℤ) (r : ℕ) (h : u + x = u' + x') :
    rawAt (pos u 0 0) (x, y, z, r) = rawAt (pos u' 0 0) (x', y, z, r) := by
  apply Prod.ext
  · funext a
    fin_cases a <;> simp [rawAt, pos, Tile.Construction.Passes.Fup.PieceGenerated.pos, cellPos,
      Position.translate_apply, Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell] <;> omega
  · rfl

theorem pos_zero : pos 0 0 0 = (0 : Position 3) := by
  funext a; fin_cases a <;> rfl

theorem exitTable_true (j : Fin 9) (p : Bool) :
    Tile.Construction.Passes.Fup.Tables.exitTable j p true =
        (31, 2, 0, Tile.Construction.Passes.Fup.Tables.resetRow j p) := rfl

theorem exitTable_false (j : Fin 9) (p : Bool) :
    Tile.Construction.Passes.Fup.Tables.exitTable j p false =
        (31, 1, 1, Tile.Construction.Passes.Fup.Tables.launchRow j p) := rfl

theorem segExit_true (j : Fin 9) (p : Bool) :
    Tile.Construction.Passes.Fup.RouteTables.segExit j p true =
        (-1, 8, 6, Tile.Construction.Passes.Fup.RouteTables.headRow j p) :=
  rfl

theorem segExit_false (j : Fin 9) (p : Bool) :
    Tile.Construction.Passes.Fup.RouteTables.segExit j p false =
      (-1, 8, 4, Tile.Construction.Passes.Fup.RouteTables.segRow j p false) := rfl

/-! ### Stations -/

theorem station_placed (pass : Fin 9) (c : Fin (root.fupWord pass).bits.length) :
    placed (.fupStation root pass c) =
      ((Tile.Construction.Passes.Fup.Tables.stationTable pass (root.fupParity pass)
          ((root.fupWord pass).bits[c.val]'c.isLt)).map
        (rawAt (pos (32 * (c.val : ℤ)) 0 0))).map (phi root.side (root.fupFrame pass)) := by
  rw [← fupStationOrigin (root.fupParity pass) c.isLt]
  exact placed_fupMoves _ _ _ _

theorem station_path (pass : Fin 9) (c : Fin (root.fupWord pass).bits.length) :
    PathTo (placed (.fupStation root pass c))
      (phi root.side (root.fupFrame pass) (rawAt (pos (32 * (c.val : ℤ)) 0 0)
        (Tile.Construction.Passes.Fup.Tables.exitTable pass (root.fupParity pass)
          (decide (c.val + 1 = (root.fupWord pass).bits.length))))) := by
  rw [station_placed]
  exact path_of_check (fupFrame_turn root pass) _
    (Tile.Construction.Passes.Fup.All.stationTable_route pass (root.fupParity pass) _ _)

theorem station_head (pass : Fin 9) (c : Fin (root.fupWord pass).bits.length) :
    (placed (.fupStation root pass c)).head? =
      some (phi root.side (root.fupFrame pass) (rawAt (pos (32 * (c.val : ℤ)) 0 0)
        ((-1 : ℤ), (1 : ℤ), (1 : ℤ), Tile.Construction.Passes.Fup.Tables.launchRow pass
            (root.fupParity pass)))) := by
  rw [station_placed]
  exact head?_placed _ (Tile.Construction.Passes.Fup.Tables.stationTable_head _ _ _)

/-- The station row of a pass: columns `0, …, L-1` end at the reset head of the prefix. -/
def stations (pass : Fin 9) : List Move :=
  (List.finRange (root.fupWord pass).bits.length).flatMap fun c => placed (.fupStation root pass c)

theorem stations_path (pass : Fin 9) :
    PathTo (stations root pass)
      (phi root.side (root.fupFrame pass)
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 : ℕ) : ℤ)) 0 0)
          ((31 : ℤ), (2 : ℤ), (0 : ℤ),
            Tile.Construction.Passes.Fup.Tables.resetRow pass (root.fupParity pass)))) := by
  have hL := fupWord_length_pos root pass
  have h := path_flatMap hL (fun c => placed (.fupStation root pass c))
    (fun c => phi root.side (root.fupFrame pass) (rawAt (pos (32 * (c.val : ℤ)) 0 0)
        (Tile.Construction.Passes.Fup.Tables.exitTable pass (root.fupParity pass)
          (decide (c.val + 1 = (root.fupWord pass).bits.length)))))
    (fun c => station_path root pass c)
    (fun c d hcd => by
      rw [station_head]
      have hne : ¬ (c.val + 1 = (root.fupWord pass).bits.length) := by
        have := d.isLt
        omega
      rw [decide_eq_false hne, exitTable_false]
      refine congrArg (fun m => some (phi root.side (root.fupFrame pass) m))
        (rawAt_eq _ _ _ _ _ _ _ ?_)
      rw [hcd]; push_cast; ring)
  simp only [stations]
  have hfin : decide ((root.fupWord pass).bits.length - 1 + 1 =
      (root.fupWord pass).bits.length) = true := by
    simp only [decide_eq_true_eq]; omega
  simp only at h
  rwa [hfin, exitTable_true] at h

/-! ### Prefix, segments, head -/

theorem prefix_placed (pass : Fin 9) :
    placed (.fupPrefix root pass) =
      ((Tile.Construction.Passes.Fup.RouteTables.prefixTable pass (root.fupParity pass)).map
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 : ℕ) : ℤ)) 0 0))).map
        (phi root.side (root.fupFrame pass)) := by
  rw [← columnOrigin_eq (L := (root.fupWord pass).bits.length)
    (c := (root.fupWord pass).bits.length - 1) (by have := fupWord_length_pos root pass; omega)]
  exact placed_fupMoves _ _ _ _

theorem prefix_path (pass : Fin 9) :
    PathTo (placed (.fupPrefix root pass))
      (phi root.side (root.fupFrame pass)
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 : ℕ) : ℤ)) 0 0)
          (Tile.Construction.Passes.Fup.RouteTables.prefixExit pass (root.fupParity pass)))) := by
  rw [prefix_placed]
  exact path_of_check (fupFrame_turn root pass) _
    (Tile.Construction.Passes.Fup.Route.prefix_check pass (root.fupParity pass))

theorem prefix_head (pass : Fin 9) :
    (placed (.fupPrefix root pass)).head? =
      some (phi root.side (root.fupFrame pass)
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 : ℕ) : ℤ)) 0 0)
          ((31 : ℤ), (2 : ℤ), (0 : ℤ),
            Tile.Construction.Passes.Fup.Tables.resetRow pass (root.fupParity pass)))) := by
  rw [prefix_placed]
  exact head?_placed _ (Tile.Construction.Passes.Fup.RouteTables.prefixTable_head _ _)

theorem segment_placed (pass : Fin 9) (s : Fin (root.fupWord pass).bits.length) :
    placed (.fupSegment root pass s) =
      ((Tile.Construction.Passes.Fup.RouteTables.segTable pass (root.fupParity pass)
          (decide (s.val = 0))).map
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 - s.val : ℕ) : ℤ)) 0 0))).map
        (phi root.side (root.fupFrame pass)) := by
  rw [← routeOrigin pass (root.fupParity pass)]
  exact placed_fupMoves _ _ _ _

theorem segment_path (pass : Fin 9) (s : Fin (root.fupWord pass).bits.length) :
    PathTo (placed (.fupSegment root pass s))
      (phi root.side (root.fupFrame pass)
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 - s.val : ℕ) : ℤ)) 0 0)
          (Tile.Construction.Passes.Fup.RouteTables.segExit pass (root.fupParity pass)
            (decide (s.val + 1 = (root.fupWord pass).bits.length))))) := by
  rw [segment_placed]
  exact path_of_check (fupFrame_turn root pass) _
    (Tile.Construction.Passes.Fup.Route.seg_check pass (root.fupParity pass) _ _)

theorem segment_head (pass : Fin 9) (s : Fin (root.fupWord pass).bits.length) :
    (placed (.fupSegment root pass s)).head? =
      some (phi root.side (root.fupFrame pass)
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 - s.val : ℕ) : ℤ)) 0 0)
          ((31 : ℤ), (8 : ℤ), (4 : ℤ),
            Tile.Construction.Passes.Fup.RouteTables.segRow pass (root.fupParity pass)
                (decide (s.val = 0))))) := by
  rw [segment_placed]
  exact head?_placed _ (Tile.Construction.Passes.Fup.RouteTables.segTable_head _ _ _)

/-- The return segments of a pass, east (`0`) to west (`L-1`), end at the head's first tile. -/
def segments (pass : Fin 9) : List Move :=
  (List.finRange (root.fupWord pass).bits.length).flatMap fun s => placed (.fupSegment root pass s)

theorem segments_path (pass : Fin 9) :
    PathTo (segments root pass)
      (phi root.side (root.fupFrame pass)
        (rawAt 0 ((-1 : ℤ), (8 : ℤ), (6 : ℤ),
          Tile.Construction.Passes.Fup.RouteTables.headRow pass (root.fupParity pass)))) := by
  have hL := fupWord_length_pos root pass
  have h := path_flatMap hL (fun s => placed (.fupSegment root pass s))
    (fun s => phi root.side (root.fupFrame pass)
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 - s.val : ℕ) : ℤ)) 0 0)
          (Tile.Construction.Passes.Fup.RouteTables.segExit pass (root.fupParity pass)
            (decide (s.val + 1 = (root.fupWord pass).bits.length)))))
    (fun s => segment_path root pass s)
    (fun s d hsd => by
      rw [segment_head]
      have hne : ¬ (s.val + 1 = (root.fupWord pass).bits.length) := by
        have := d.isLt
        omega
      have hd0 : ¬ (d.val = 0) := by omega
      rw [decide_eq_false hne, decide_eq_false hd0, segExit_false]
      have hlt := d.isLt
      refine congrArg (fun m => some (phi root.side (root.fupFrame pass) m))
        (rawAt_eq _ _ _ _ _ _ _ ?_)
      omega)
  simp only [segments]
  have hfin : decide ((root.fupWord pass).bits.length - 1 + 1 =
      (root.fupWord pass).bits.length) = true := by
    simp only [decide_eq_true_eq]; omega
  simp only at h
  rw [hfin, segExit_true, Nat.sub_self, Nat.cast_zero, mul_zero, pos_zero] at h
  exact h

theorem head_placed (pass : Fin 9) :
    placed (.fupHead root pass) =
      ((Tile.Construction.Passes.Fup.RouteTables.headTable pass (root.fupParity pass)).map
          (rawAt 0)).map
        (phi root.side (root.fupFrame pass)) :=
  placed_fupMoves _ _ _ _

theorem head_serial (pass : Fin 9) : Serial (placed (.fupHead root pass)) := by
  rw [head_placed]
  have h := Tile.Construction.Passes.Fup.Route.head_check pass (root.fupParity pass)
  rw [Tile.Construction.Passes.Fup.RouteTables.headBody_append] at h
  exact serial_of_check (fupFrame_turn root pass) _ h

theorem head_head (pass : Fin 9) :
    (placed (.fupHead root pass)).head? =
      some (phi root.side (root.fupFrame pass)
        (rawAt 0 ((-1 : ℤ), (8 : ℤ), (6 : ℤ),
          Tile.Construction.Passes.Fup.RouteTables.headRow pass (root.fupParity pass)))) := by
  rw [head_placed]
  exact head?_placed _ (Tile.Construction.Passes.Fup.RouteTables.headTable_head _ _)

/-! ## 5. One pass -/

/-- **The FUP moves of one pass, in source order**: station columns `0..L-1`, prefix,
segments `0..L-1`, head. -/
def fupPass (pass : Fin 9) : List Move :=
  stations root pass ++ placed (.fupPrefix root pass) ++ segments root pass ++
    placed (.fupHead root pass)

theorem segments_head (pass : Fin 9) :
    (segments root pass).head? =
      some (phi root.side (root.fupFrame pass)
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 : ℕ) : ℤ)) 0 0)
          ((31 : ℤ), (8 : ℤ), (4 : ℤ),
            Tile.Construction.Passes.Fup.RouteTables.segRow pass (root.fupParity pass) true))) := by
  have hL := fupWord_length_pos root pass
  refine head?_flatMap hL _ ?_
  rw [segment_head]
  simp

theorem stations_head (pass : Fin 9) :
    (stations root pass).head? =
      some (phi root.side (root.fupFrame pass) (rawAt 0
        ((-1 : ℤ), (1 : ℤ), (1 : ℤ), Tile.Construction.Passes.Fup.Tables.launchRow pass
            (root.fupParity pass)))) := by
  have hL := fupWord_length_pos root pass
  refine head?_flatMap hL _ ?_
  rw [station_head]
  simp only [Fin.val_mk, Nat.cast_zero, mul_zero, pos_zero]

/-- **Item D, one pass**: the FUP moves of every pass form one serial chain. -/
theorem fup_pass_serial (pass : Fin 9) : Serial (fupPass root pass) := by
  have hL := fupWord_length_pos root pass
  have hSH : Serial (segments root pass ++ placed (.fupHead root pass)) :=
    serial_of_path (segments_path root pass) (head_serial root pass) (head_head root pass)
  have hPSH : Serial (placed (.fupPrefix root pass) ++ (segments root pass ++
      placed (.fupHead root pass))) := by
    refine serial_of_path (prefix_path root pass) hSH ?_
    refine head?_append_of ?_
    rw [segments_head]
    simp only [Tile.Construction.Passes.Fup.RouteTables.prefixExit]
  have h := serial_of_path (stations_path root pass) hPSH
    (head?_append_of (prefix_head root pass))
  simpa only [fupPass, List.append_assoc] using h

/-! ## 6. Pass seams -/

/-- `a` is the last tile of `l`, `b` the first tile of `m`, and `a` links to `b`. -/
def Seam (l m : List Move) : Prop :=
  ∀ a b, l.getLast? = some a → m.head? = some b → SLink a b

theorem ofsAt_shift : ∀ (l : ℕ) (u : Position 3),
    Tile.Construction.Passes.Fup.Stage.ofsAt (Position.translate Tile.Construction.Passes.Fup.Seam.V
        u) l =
      Position.translate Tile.Construction.Passes.Fup.Seam.V
          (Tile.Construction.Passes.Fup.Stage.ofsAt u l)
  | 0, _ => rfl
  | l + 1, u => ofsAt_shift l (Position.translate Tile.Construction.Passes.Fup.Seam.V u)

theorem parAt_succ : ∀ (q : Bool) (k : ℕ),
    Tile.Construction.Passes.Fup.Stage.parAt q (k + 1) =
        !Tile.Construction.Passes.Fup.Stage.parAt q k
  | _, 0 => rfl
  | q, k + 1 => parAt_succ (!q) k

theorem shift_place (f : NativeFrame) (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-- The next pass's frame is this pass's frame shifted by `V = (0,17,7)`. -/
theorem fupFrame_succ (pass next : Fin 9) (step : next.val = pass.val + 1) (u : Position 3) :
    (root.fupFrame next).place u =
      (root.fupFrame pass).place (Position.translate Tile.Construction.Passes.Fup.Seam.V u) := by
  unfold Root.fupFrame
  rw [shift_place, shift_place, step]
  show root.fupFirstFrame.place (Tile.Construction.Passes.Fup.Stage.ofsAt (Position.translate
      Tile.Construction.Passes.Fup.Seam.V 0) pass.val + u) = _
  rw [ofsAt_shift]
  simp only [Position.translate]
  congr 1
  abel

theorem getLast?_head (pass : Fin 9) :
    (placed (.fupHead root pass)).getLast? =
      some (phi root.side (root.fupFrame pass)
        (rawAt 0 (Tile.Construction.Passes.Fup.RouteTables.headLast pass
            (root.fupParity pass)))) := by
  rw [head_placed, ← Tile.Construction.Passes.Fup.RouteTables.headBody_append]
  simp

/-- **Pass seam** (`PieceJoin.fupPass`): the last head tile of pass `pass` links to the first
tile of station column `0` of pass `pass+1`. -/
theorem fup_pass_seam (pass next : Fin 9) (step : next.val = pass.val + 1)
    (c : Fin (root.fupWord next).bits.length) (first : c.val = 0) :
    Seam (placed (.fupHead root pass)) (placed (.fupStation root next c)) := by
  intro a b ha hb
  rw [getLast?_head] at ha
  rw [station_head] at hb
  simp only [Option.some.injEq] at ha hb
  subst ha hb
  have hj : pass.val < 8 := by have := next.isLt; omega
  have hnext : next = pass + 1 := Fin.ext (by rw [Tile.Construction.Passes.Fup.Stage.succ_val pass
      hj, step])
  have hpar : root.fupParity next = !root.fupParity pass := by
    unfold Root.fupParity; rw [step, parAt_succ]
  have hcheck := Tile.Construction.Passes.Fup.HandoffCheck.handoff_check pass (root.fupParity pass)
      hj
  rw [← Tile.Construction.Passes.Fup.RouteTables.headBody_append, List.append_assoc] at hcheck
  have hl := sLink_phi (fupFrame_turn root pass)
    (check_last_link (Tile.Construction.Passes.Fup.RouteTables.headBody pass (root.fupParity pass))
        hcheck 0)
  convert hl using 1
  apply Prod.ext
  · show (root.fupFrame next).place _ = (root.fupFrame pass).place _
    rw [fupFrame_succ root pass next step]
    congr 1
    funext a
    fin_cases a <;> simp [rawAt, pos, Tile.Construction.Passes.Fup.PieceGenerated.pos, cellPos,
      Position.translate_apply, first,
      Tile.Construction.Passes.Fup.Seam.V, Tile.Construction.Passes.Fup.SeamTables.nextLU,
      Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell]
  · show fupTile root.side _ = fupTile root.side _
    rw [hpar, hnext]
    rfl

/-! ## 7. All nine passes -/

theorem seam_congr {l l' m m' : List Move} (h : Seam l m) (hl : l'.getLast? = l.getLast?)
    (hm : m'.head? = m.head?) : Seam l' m' := by
  intro a b ha hb
  rw [hl] at ha; rw [hm] at hb
  exact h a b ha hb

theorem serial_append_of_seam {l m : List Move} (hl : Serial l) (hm : Serial m)
    (hs : Seam l m) : Serial (l ++ m) := by
  refine Tile.Construction.Intake.DeliveryLinks.Serial.append hl hm ?_
  intro h₁ h₂
  apply hs
  · rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem _
  · cases m with
    | nil => simp at h₂
    | cons b t => rfl

theorem ne_nil_of_head? {l : List Move} {y : Move} (h : l.head? = some y) : l ≠ [] := by
  rintro rfl; simp at h

/-- Serial pieces with seams along `Fin (n+1)`. -/
theorem serial_flatMap_succ : ∀ (n : Nat) (g : Fin (n+1) → List Move),
    (∀ c, Serial (g c)) → (∀ c, g c ≠ []) → (∀ c : Fin n, Seam (g c.castSucc) (g c.succ)) →
    Serial ((List.finRange (n+1)).flatMap g) ∧
      ((List.finRange (n+1)).flatMap g).getLast? = (g (Fin.last n)).getLast?
  | 0, g, h1, _, _ => by
    simpa [List.finRange_succ] using h1 0
  | n + 1, g, h1, hne, h3 => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have ih := serial_flatMap_succ n (fun c => g c.succ) (fun c => h1 c.succ) (fun c => hne c.succ)
      (fun c => by
        have h := h3 c.succ
        have hc : c.succ.castSucc = c.castSucc.succ := Fin.ext (by simp)
        rw [hc] at h
        exact h)
    have hlast : (Fin.last n).succ = Fin.last (n+1) := Fin.ext (by simp)
    rw [hlast] at ih
    obtain ⟨y, hy⟩ : ∃ y, (g (1 : Fin (n+2))).head? = some y := by
      cases h : g (1 : Fin (n+2)) with
      | nil => exact absurd h (hne _)
      | cons y t => exact ⟨y, rfl⟩
    have hrest : ((List.finRange (n+1)).flatMap fun c => g c.succ).head? = some y := by
      rw [List.finRange_succ, List.flatMap_cons]
      exact head?_append_of hy
    refine ⟨serial_append_of_seam (h1 0) ih.1 ?_, ?_⟩
    · have h := h3 0
      have h0 : (0 : Fin (n+1)).castSucc = 0 := Fin.ext (by simp)
      have h1' : (0 : Fin (n+1)).succ = 1 := Fin.ext (by simp)
      rw [h0, h1'] at h
      exact seam_congr h rfl (hrest.trans hy.symm)
    · rw [List.getLast?_append, ih.2]
      cases hg : (g (Fin.last (n+1))).getLast? with
      | none =>
        exfalso
        exact hne _ (List.getLast?_eq_none_iff.mp hg)
      | some z => rfl

theorem fupPass_head (pass : Fin 9) :
    (fupPass root pass).head? =
      some (phi root.side (root.fupFrame pass) (rawAt 0
        ((-1 : ℤ), (1 : ℤ), (1 : ℤ), Tile.Construction.Passes.Fup.Tables.launchRow pass
            (root.fupParity pass)))) := by
  unfold fupPass
  rw [List.append_assoc, List.append_assoc]
  exact head?_append_of (stations_head root pass)

theorem station0_head (pass : Fin 9) (c : Fin (root.fupWord pass).bits.length) (first : c.val = 0) :
    (placed (.fupStation root pass c)).head? = (fupPass root pass).head? := by
  rw [fupPass_head, station_head, first, Nat.cast_zero, mul_zero, pos_zero]

theorem fupPass_getLast (pass : Fin 9) :
    (fupPass root pass).getLast? = (placed (.fupHead root pass)).getLast? := by
  unfold fupPass
  rw [List.getLast?_append, getLast?_head]
  rfl

/-- **Item D, the whole FUP part**: all nine passes, in order, form one serial chain. -/
theorem fup_trunk_serial :
    Serial ((List.finRange 9).flatMap (fupPass root)) := by
  refine (serial_flatMap_succ 8 (fupPass root) (fup_pass_serial root)
    (fun c => ne_nil_of_head? (fupPass_head root c)) ?_).1
  intro c
  have hL := fupWord_length_pos root c.succ
  refine seam_congr (fup_pass_seam root c.castSucc c.succ (by simp) ⟨0, hL⟩ rfl)
    (fupPass_getLast root _) ?_
  exact (station0_head root c.succ ⟨0, hL⟩ rfl).symm

end Root

end Tile.Construction.Passes.Fup.Links

open Tile.Construction.Passes.Fup.Links in
#print axioms check_link
open Tile.Construction.Passes.Fup.Links in
#print axioms sLink_phi
open Tile.Construction.Passes.Fup.Links in
#print axioms fup_pass_serial
open Tile.Construction.Passes.Fup.Links in
#print axioms fup_pass_seam
open Tile.Construction.Passes.Fup.Links in
#print axioms fup_trunk_serial
