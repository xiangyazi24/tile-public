/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.DeliveryMoves
import Tile.Construction.Passes.Cbp.StationLinks
import Tile.Construction.Return.KeyedReturnLinks
import Tile.Construction.Passes.Fan.Links
import Tile.Construction.Passes.Cbp.Keys

/-! Positive links in the exact SELECT continuation and dispatch trunk.
The list geometry and native full tiles are preserved. -/
set_option autoImplicit false
namespace Tile.Construction.Intake.DeliveryPrefixParents
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Intake.DeliveryMoves
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit SourcePiece)
open Tile.Construction.Intake.DeliveryLinks (Move Serial SLink Linked)
open Tile.Construction.Passes.Fup.Links (Seam serial_append_of_seam seam_congr serial_flatMap_succ)
open Tile.Construction.Passes.Cbp.StationLinks (stationMoves)
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- A serial list remains serial after dropping an arbitrary prefix. -/
theorem serial_drop {l : List Move} (hs : Serial l) (k : Nat) : Serial (l.drop k) := by
  intro i hi
  simp only [List.length_drop] at hi
  rw [List.getElem_drop,List.getElem_drop]
  have h := hs (k+i) (by omega)
  simpa only [Nat.add_assoc] using h

/-- Index endpoint links give the option-based seam used by trunk folds. -/
theorem seam_of_indices (l m : List Move)
    (h : ∀ (hl : 0 < l.length) (hm : 0 < m.length),
      SLink (l[l.length-1]'(by omega)) (m[0]'hm)) : Seam l m := by
  intro a b ha hb
  have hl : 0 < l.length := by
    by_contra hn
    have he : l=[] := List.length_eq_zero_iff.mp (by omega)
    simp only [he,List.getLast?_nil,reduceCtorEq] at ha
  have hm : 0 < m.length := by
    by_contra hn
    have he : m=[] := List.length_eq_zero_iff.mp (by omega)
    simp only [he,List.head?_nil,reduceCtorEq] at hb
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at ha
  have hb' : m[0]'hm=b := by
    cases m with
    | nil => simp at hm
    | cons c tail => exact Option.some.inj hb
  rw [←Option.some.inj ha,←hb']
  exact h hl hm

/-- Every installed CBP station has at least its LU slot. -/
theorem station_pos (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat)
    (r : Tile.Construction.Select.Select.Row) :
    0 < (stationMoves side odd f L c r).length := by
  obtain ⟨slot,hhead,-,-⟩ := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good side odd).head r.b
      r.bp
  obtain ⟨tail,htail⟩ := List.head?_eq_some_iff.mp hhead
  simp only [stationMoves,htail,List.length_map,List.length_cons]
  omega

/-- The delivery spelling of a station agrees with its installed link spelling. -/
theorem placed_stationRaw (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat)
    (r : Tile.Construction.Select.Select.Row) :
    placed f (stationRaw side odd L c r)=stationMoves side odd f L c r := by
  simp only [placed,stationRaw,stationMoves,List.map_map]
  rfl

/-- Coherent rows produce a serial whole CBP word, with its final endpoint
retained for the subsequent extra and keyed return. -/
theorem stations_serial (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hf : f.turn=Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (L : Nat) (hL : 0 < L)
    (rows : Fin L→Tile.Construction.Select.Select.Row)
    (hnext : ∀ c d : Fin L,d.val=c.val+1→(rows d).s=(rows c).t) :
    Serial ((List.finRange L).flatMap fun c => stationMoves side odd f L c.val (rows c)) ∧
    ((List.finRange L).flatMap fun c => stationMoves side odd f L c.val (rows c)).getLast?=
      (stationMoves side odd f L (L-1) (rows ⟨L-1,by omega⟩)).getLast? := by
  obtain ⟨n,rfl⟩ : ∃ n,L=n+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hs := serial_flatMap_succ n
    (fun c => stationMoves side odd f (n+1) c.val (rows c))
    (fun c => Tile.Construction.Passes.Cbp.StationLinks.station_serial side odd f hf _ _ _)
    (fun c => List.ne_nil_of_length_pos (station_pos side odd f _ _ _))
    (fun c => seam_of_indices _ _ (fun hl hm =>
      Tile.Construction.Passes.Cbp.StationLinks.column_seam side odd f hf (n+1) c.val
          (by have := c.isLt; omega)
        (rows c.castSucc) (rows c.succ) (hnext _ _ rfl) hl hm))
  have he : (Fin.last n : Fin (n+1))=⟨n+1-1,by omega⟩ := Fin.ext (by simp)
  rw [he] at hs
  simpa only [Nat.add_sub_cancel] using hs


/-- Each of the three source keys occurs in the literal live-key metadata.
Only key constructors and the eight side/parity data projections are used. -/
theorem key_mem (side : Fin 4) (odd : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key) :
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId key∈(cbpData side odd).liveKeys := by
  rw [Tile.Construction.Passes.Cbp.Keys.installed_liveKeys]
  cases key <;> simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId]

/-- A coherent whole CBP word, its live extra, and its complete keyed return
form one serial list. The installed exit supplies the final row and key. -/
theorem cbpWord_serial {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4}
    {odd : Bool} {start : Nat} (exit : CbpExit word side odd start)
    (f : NativeFrame) (hf : f.turn=Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (rows : Fin word.bits.length→Tile.Construction.Select.Select.Row)
    (hnext : ∀ c d : Fin word.bits.length,d.val=c.val+1→(rows d).s=(rows c).t)
    (htrace : rows exit.column=exit.trace.row) :
    Serial (((List.finRange word.bits.length).flatMap fun c =>
      stationMoves side odd f word.bits.length c.val (rows c)) ++
      placed f exit.extraMoves ++ placed f exit.returnMoves) := by
  have hL : 0 < word.bits.length := by have := exit.column.isLt; omega
  have hs := stations_serial side odd f hf word.bits.length hL rows hnext
  have hi : (⟨word.bits.length-1,by omega⟩ : Fin word.bits.length)=exit.column := by
    apply Fin.ext
    change word.bits.length-1=exit.column.val
    have hfinal := exit.final
    omega
  have hn : word.bits.length-1=exit.column.val := congrArg Fin.val hi
  have hlast :
      (stationMoves side odd f word.bits.length (word.bits.length-1)
        (rows ⟨word.bits.length-1,by omega⟩)).getLast?=
      (stationMoves side odd f word.bits.length exit.column.val exit.trace.row).getLast? := by
    rw [hi,htrace,hn]
  have hlive : (cbpData side odd).keyOf exit.trace.row.t∈(cbpData side odd).liveKeys := by
    rw [exit.live]
    exact key_mem side odd exit.key
  let extra := Tile.Construction.Passes.Cbp.StationLinks.headMove side odd f word.bits.length
      exit.column.val
    ((cbpData side odd).keyOf exit.trace.row.t)
  have he : placed f exit.extraMoves=[extra] := Tile.Construction.Passes.Cbp.StationLinks.exit_extra
      exit f
  have hm : placed f (exit.extraMoves++exit.returnMoves)=
      placed f exit.extraMoves++placed f exit.returnMoves := by exact List.map_append
  have hss : Seam (stationMoves side odd f word.bits.length exit.column.val exit.trace.row)
      [extra] := by
    apply seam_of_indices
    intro hlen hsingle
    exact Tile.Construction.Passes.Cbp.StationLinks.exit_seam side odd f hf word.bits.length
        exit.column.val
      exit.trace.row hlive hlen
  have hseam : Seam
      ((List.finRange word.bits.length).flatMap fun c =>
        stationMoves side odd f word.bits.length c.val (rows c))
      (placed f (exit.extraMoves++exit.returnMoves)) :=
    seam_congr hss (hs.2.trans hlast) (by rw [hm,he]; rfl)
  have hserial := serial_append_of_seam hs.1
    (Tile.Construction.Return.KeyedReturnLinks.extra_return_serial exit f hf) hseam
  simpa only [Tile.Construction.Return.KeyedReturnLinks.placed,placed,List.map_append,
      List.append_assoc] using hserial

/-- The native phase spelling, with its original stations, extra and return. -/
theorem phaseMoves_eq (root : Root) (phase : Fin (root.content.n+1)) :
    phaseMoves root phase=
      ((List.finRange (root.phaseWord phase.val).bits.length).flatMap fun c =>
        stationMoves root.side (root.phaseParity phase.val) (root.phaseFrame phase.val)
          (root.phaseWord phase.val).bits.length c.val
              (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase c).row) ++
      placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).extraMoves ++
      placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).returnMoves := by
  unfold phaseMoves
  change ((List.finRange (root.phaseWord phase.val).bits.length).flatMap fun c =>
    placed (root.phaseFrame phase.val)
      (SourcePiece.cbpStation root phase c (Tile.Construction.Transport.TrunkTraces.phaseTrace root
          phase c)).moves) ++
    placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
        phase).extraMoves ++
    placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
        phase).returnMoves = _
  simp only [stationRaw_eq_moves,placed_stationRaw]

/-- Every installed keyed-return body contains its first tail cell. -/
theorem return_ne_nil {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4}
    {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame) :
    placed f exit.returnMoves ≠ [] := by
  change Tile.Construction.Return.KeyedReturnLinks.placed f exit.returnMoves ≠ []
  rw [Tile.Construction.Return.KeyedReturnLinks.placed_returnMoves]
  obtain ⟨tail,htail⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons (word.bits.length-1)
  rw [htail,List.map_cons]
  exact List.cons_ne_nil _ _

/-- A nonempty final block preserves the last move under concatenation. -/
theorem last_append_nonempty {α : Type} (l r : List α) (hr : r ≠ []) :
    (l++r).getLast?=r.getLast? := by
  rw [List.getLast?_append]
  cases he : r.getLast? with
  | none => exact False.elim (hr (List.getLast?_eq_none_iff.mp he))
  | some x => rfl

/-- The first move of a nonempty first block persists under concatenation. -/
theorem head_append_nonempty (l r : List Move) (hl : l ≠ []) :
    (l++r).head?=l.head? := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons x xs => rfl

/-- A nonempty first station is the first move of the whole station word. -/
theorem head_flatMap_nonempty {L : Nat} (hL : 0 < L) (g : Fin L → List Move)
    (h0 : g ⟨0,hL⟩ ≠ []) :
    ((List.finRange L).flatMap g).head?=(g ⟨0,hL⟩).head? := by
  cases he : g ⟨0,hL⟩ with
  | nil => exact False.elim (h0 he)
  | cons x xs =>
    rw [List.head?_cons]
    exact Tile.Construction.Passes.Fup.Links.head?_flatMap hL g (by rw [he];rfl)

/-- The phase ends at the actual keyed-return endpoint. -/
theorem phaseMoves_last (root : Root) (phase : Fin (root.content.n+1)) :
    (phaseMoves root phase).getLast?=
      (placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).returnMoves).getLast? := by
  rw [phaseMoves_eq]
  exact last_append_nonempty _ _ (return_ne_nil _ _)

/-- Each phase is nonempty, independently of its number of columns. -/
theorem phaseMoves_ne_nil (root : Root) (phase : Fin (root.content.n+1)) :
    phaseMoves root phase ≠ [] := by
  rw [phaseMoves_eq]
  intro he
  exact return_ne_nil (Tile.Construction.Transport.TrunkTraces.phaseExit root phase) _
      (List.append_eq_nil_iff.mp he).2

/-- The phase begins at column zero of its exact installed trace. -/
theorem phaseMoves_head (root : Root) (phase : Fin (root.content.n+1))
    (c : Fin (root.phaseWord phase.val).bits.length) (hc : c.val=0) :
    (phaseMoves root phase).head?=
      (pieceMoves (.cbpStation root phase c (Tile.Construction.Transport.TrunkTraces.phaseTrace root
          phase c))).head? := by
  have hL := Tile.Construction.Transport.TrunkTraces.phaseWord_pos root phase.val
  have hi : c=⟨0,hL⟩ := Fin.ext hc
  subst c
  rw [phaseMoves_eq]
  let g := fun c : Fin (root.phaseWord phase.val).bits.length =>
    stationMoves root.side (root.phaseParity phase.val) (root.phaseFrame phase.val)
      (root.phaseWord phase.val).bits.length c.val
          (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase c).row
  have hn : g ⟨0,hL⟩ ≠ [] := List.ne_nil_of_length_pos (station_pos _ _ _ _ _ _)
  have hh := head_flatMap_nonempty hL g hn
  have hnall : (List.finRange (root.phaseWord phase.val).bits.length).flatMap g ≠ [] := by
    intro he
    rw [he] at hh
    have hh' : (g ⟨0,hL⟩).head?=none := hh.symm
    cases hg : g ⟨0,hL⟩ with
    | nil => exact hn hg
    | cons x xs => simp [hg] at hh'
  rw [head_append_nonempty _ _ (by intro he; exact hnall (List.append_eq_nil_iff.mp he).1),
    head_append_nonempty _ _ hnall]
  change _=(placed (root.phaseFrame phase.val)
    (SourcePiece.cbpStation root phase ⟨0,hL⟩ (Tile.Construction.Transport.TrunkTraces.phaseTrace
        root phase ⟨0,hL⟩)).moves).head?
  rw [stationRaw_eq_moves,placed_stationRaw]
  exact hh

/-- Every exact dispatch phase has positive consecutive parent bonds, using its
installed trace rows, live extra, and keyed return. -/
theorem phaseMoves_serial (root : Root) (phase : Fin (root.content.n+1)) :
    Serial (phaseMoves root phase) := by
  have hs := cbpWord_serial (Tile.Construction.Transport.TrunkTraces.phaseExit root phase)
    (root.phaseFrame phase.val) root.frame_eq
    (fun c => (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase c).row)
    (fun c d hcd => by
      rw [(Tile.Construction.Transport.TrunkTraces.phaseTrace root phase d).source_eq]
      exact (Tile.Construction.Transport.TrunkTraces.phaseTrace_succ root phase c d hcd).1)
    rfl
  rw [phaseMoves_eq]
  exact hs

/-- The exact positive keyed-return handoff joins two consecutive dispatch phases. -/
theorem phaseMoves_seam (root : Root) (phase next : Fin (root.content.n+1))
    (hstep : next.val=phase.val+1) : Seam (phaseMoves root phase) (phaseMoves root next) := by
  have hL := Tile.Construction.Transport.TrunkTraces.phaseWord_pos root next.val
  let c : Fin (root.phaseWord next.val).bits.length := ⟨0,hL⟩
  have hs : Seam
      (placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).returnMoves)
      (pieceMoves (.cbpStation root next c (Tile.Construction.Transport.TrunkTraces.phaseTrace root
          next c))) := by
    apply seam_of_indices
    intro hl hm
    have hi : (placed (root.phaseFrame phase.val)
        (Tile.Construction.Transport.TrunkTraces.phaseExit root phase).returnMoves).length-1+1=
      (placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).returnMoves).length := by omega
    exact Tile.Construction.Return.KeyedReturnLinks.phase_seam root phase next hstep c rfl _
      (by simpa only [Tile.Construction.Return.KeyedReturnLinks.placed,placed,SourcePiece.moves]
              using hi) hm
  exact seam_congr hs (phaseMoves_last root phase) (phaseMoves_head root next c rfl)

/-- The complete phase trunk is serial and retains its actual final phase endpoint. -/
theorem phases_serial (root : Root) :
    Serial ((List.finRange (root.content.n+1)).flatMap (phaseMoves root)) ∧
    ((List.finRange (root.content.n+1)).flatMap (phaseMoves root)).getLast?=
      (phaseMoves root (Fin.last root.content.n)).getLast? :=
  serial_flatMap_succ root.content.n (phaseMoves root) (phaseMoves_serial root)
    (phaseMoves_ne_nil root) (fun c => phaseMoves_seam root c.castSucc c.succ rfl)

/-- The exact truncated FAN head and gate use the established FAN list. -/
theorem fanMoves_eq (root : Root) (bay : Fin 3) :
    fanMoves root bay=Tile.Construction.Passes.Fan.Links.fanTrunk root
        (Tile.Construction.Transport.BayWord.fanFinalState_done root) bay := by
  simp only [Tile.Construction.Intake.DeliveryMoves.fanMoves,
      Tile.Construction.Passes.Fan.Links.fanTrunk, Tile.Construction.Passes.Fan.Links.fanStations,
    Tile.Construction.Intake.DeliveryMoves.pieceMoves,
    Tile.Construction.Intake.DeliveryMoves.placed, Tile.Construction.Passes.Fup.Links.placed]

/-- The complete FUP/FAN suffix already has every positive internal link. -/
theorem fupFan_serial (root : Root) (bay : Fin 3) :
    Serial ((List.finRange 9).flatMap (fupMoves root)++fanMoves root bay) := by
  have he : fupMoves root=Tile.Construction.Passes.Fup.Links.fupPass root := funext (fun _ => rfl)
  simpa only [he,fanMoves_eq] using
    Tile.Construction.Passes.Fan.Links.fupFan_serial root
        (Tile.Construction.Transport.BayWord.fanFinalState_done root) bay

/-- The first FUP station is also the first move of the entire FUP/FAN suffix. -/
theorem fupFan_head (root : Root) (bay : Fin 3)
    (c : Fin (root.fupWord 0).bits.length) (hc : c.val=0) :
    ((List.finRange 9).flatMap (fupMoves root)++fanMoves root bay).head?=
      (pieceMoves (.fupStation root 0 c)).head? := by
  have he : fupMoves root=Tile.Construction.Passes.Fup.Links.fupPass root := funext (fun _ => rfl)
  rw [he]
  have hh := Tile.Construction.Passes.Fup.Links.head?_flatMap (by decide : 0<9)
    (Tile.Construction.Passes.Fup.Links.fupPass root)
        (Tile.Construction.Passes.Fup.Links.fupPass_head root 0)
  have hwhole := Tile.Construction.Passes.Fup.Links.head?_append_of (m := fanMoves root bay) hh
  exact hwhole.trans ((Tile.Construction.Passes.Fup.Links.station0_head root 0 c hc).trans
    (Tile.Construction.Passes.Fup.Links.fupPass_head root 0)).symm

/-- The final return of the phase trunk launches the exact first FUP station. -/
theorem phases_fupFan_seam (root : Root) (bay : Fin 3) :
    Seam ((List.finRange (root.content.n+1)).flatMap (phaseMoves root))
      ((List.finRange 9).flatMap (fupMoves root)++fanMoves root bay) := by
  let phase : Fin (root.content.n+1) := Fin.last root.content.n
  have hL := Tile.Construction.Passes.Fup.Links.fupWord_length_pos root 0
  let c : Fin (root.fupWord 0).bits.length := ⟨0,hL⟩
  have hs : Seam
      (placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).returnMoves)
      (pieceMoves (.fupStation root 0 c)) := by
    apply seam_of_indices
    intro hl hm
    have hi : (placed (root.phaseFrame phase.val)
        (Tile.Construction.Transport.TrunkTraces.phaseExit root phase).returnMoves).length-1+1=
      (placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).returnMoves).length := by omega
    exact Tile.Construction.Return.KeyedReturnLinks.fup_seam root phase rfl c rfl _
      (by simpa only [Tile.Construction.Return.KeyedReturnLinks.placed,placed,SourcePiece.moves]
              using hi) hm
  exact seam_congr hs ((phases_serial root).2.trans (phaseMoves_last root phase))
    (fupFan_head root bay c rfl)

/-- Every consecutive tile in the full dispatch trunk has its positive physical parent link. -/
theorem trunkMoves_serial (root : Root) (bay : Fin 3) : Serial (trunkMoves root bay) := by
  unfold trunkMoves
  rw [List.append_assoc]
  exact serial_append_of_seam (phases_serial root).1 (fupFan_serial root bay)
    (phases_fupFan_seam root bay)

/-- Dropping a strict prefix preserves the existing final move. -/
theorem drop_last {α : Type} (l : List α) (k : Nat) (hk : k < l.length) :
    (l.drop k).getLast?=l.getLast? := by
  have hn : l.drop k ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_drop];omega)
  have hh := last_append_nonempty (l.take k) (l.drop k) hn
  rw [List.take_append_drop] at hh
  exact hh.symm

/-- A finite suffix of nonempty serial blocks is serial when all of its adjacent
blocks have physical endpoint links. The original filtered index list is retained. -/
theorem serial_suffix : ∀ (L : Nat) (g : Fin L → List Move) (c : Fin L),
    (∀ d, Serial (g d)) → (∀ d,g d ≠ []) →
    (∀ i j : Fin L,c.val ≤ i.val → j.val=i.val+1 → Seam (g i) (g j)) →
    Serial (g c++((List.finRange L).filter (fun d => c.val < d.val)).flatMap g) ∧
    (g c++((List.finRange L).filter (fun d => c.val < d.val)).flatMap g).getLast?=
      (g ⟨L-1,by have := c.isLt;omega⟩).getLast?
  | 0,_,c,_,_,_ => c.elim0
  | n+1,g,c,hserial,hne,hstep => by
    by_cases hc : c.val=n
    · have hfilter : (List.finRange (n+1)).filter (fun d => c.val < d.val)=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        have hnd : d.val ≤ n := by have := d.isLt;omega
        simp [hc,Nat.not_lt_of_ge hnd]
      rw [hfilter,List.flatMap_nil,List.append_nil]
      have he : c=⟨n+1-1,by omega⟩ := Fin.ext (by simpa using hc)
      exact ⟨hserial c,congrArg (fun d => (g d).getLast?) he⟩
    · have hcn : c.val < n := by have := c.isLt;omega
      let c0 : Fin n := ⟨c.val,hcn⟩
      have ih := serial_suffix n (fun d => g d.castSucc) c0
        (fun d => hserial d.castSucc) (fun d => hne d.castSucc)
        (fun i j hi hj => hstep i.castSucc j.castSucc hi hj)
      have hfilter : ((List.finRange (n+1)).filter (fun d => c.val < d.val)).flatMap g=
          ((List.finRange n).filter (fun d => c.val < d.val)).flatMap (fun d => g d.castSucc) ++
          g (Fin.last n) := by
        clear ih hstep hne hserial c0 hc
        rw [List.finRange_succ_last,List.filter_append,List.filter_map,List.flatMap_append,
          List.flatMap_map]
        simp only [Function.comp_def,Fin.last,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.lt_def,
            Fin.val_mk,
          List.filter_cons,List.filter_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          hcn,decide_true,ite_true]
      rw [hfilter,←List.append_assoc]
      have hs : Seam (g ⟨n-1,by omega⟩) (g (Fin.last n)) :=
        hstep ⟨n-1,by omega⟩ (Fin.last n) (by simp only [Fin.val_mk];omega)
          (by simp only [Fin.val_mk,Fin.val_last];omega)
      have hs' : Seam
          (g c++((List.finRange n).filter (fun d => c.val < d.val)).flatMap (fun d => g d.castSucc))
          (g (Fin.last n)) := seam_congr hs ih.2 rfl
      have he : (Fin.last n : Fin (n+1))=⟨n+1-1,by omega⟩ := Fin.ext (by simp)
      rw [←he]
      exact ⟨serial_append_of_seam ih.1 (hserial _) hs',last_append_nonempty _ _ (hne _)⟩

/-- Pointwise equality on an exact index list preserves its full concatenated blocks. -/
theorem flatMap_congr_mem {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ a,a ∈ l → f a=g a) : l.flatMap f=l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp),ih (fun b hb => h b (by simp [hb]))]

/-- The exact trunk starts with its first phase, before every FUP/FAN move. -/
theorem trunkMoves_head (root : Root) (bay : Fin 3) :
    (trunkMoves root bay).head?=(phaseMoves root 0).head? := by
  unfold trunkMoves
  rw [List.append_assoc]
  cases he : phaseMoves root 0 with
  | nil => exact False.elim (phaseMoves_ne_nil root 0 he)
  | cons a rest =>
    have hzero : (⟨0,by omega⟩ : Fin (root.content.n+1))=0 := Fin.ext (by simp)
    have hh := Tile.Construction.Passes.Fup.Links.head?_flatMap (by omega : 0 < root.content.n+1)
      (phaseMoves root) (by rw [hzero,he];rfl)
    exact Tile.Construction.Passes.Fup.Links.head?_append_of hh

section Selection
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
    {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}
open Tile.Construction.Intake.SourceSelection

/-- The actual TAKE's indexed station slot is its complete positioned tile. -/
theorem take_station_get (sel : SourceSelection cert x u) :
    (stationMoves sel.role.side sel.role.odd sel.role.frame sel.role.word.bits.length
      sel.role.column.val sel.role.trace.row)[sel.role.slot.val]'(by
        simpa only [stationMoves,List.length_map] using sel.role.slot.isLt)=
      (sel.role.position,sel.role.tile) := by
  simp only [stationMoves,List.getElem_map]
  rfl

/-- Placing source moves commutes with deleting an initial segment. -/
theorem placed_drop (f : NativeFrame) (l : List StringMove) (k : Nat) :
    placed f (l.drop k)=(placed f l).drop k := by
  exact List.map_drop

/-- The exact SELECT rest is the strict suffix of the actual TAKE station. -/
theorem takeRest_eq (sel : SourceSelection cert x u) :
    takeRest sel=(stationMoves sel.role.side sel.role.odd sel.role.frame sel.role.word.bits.length
      sel.role.column.val sel.role.trace.row).drop (sel.role.slot.val+1) := by
  rw [takeRest,placed_drop,placed_stationRaw]

/-- Including the existing TAKE handles even the case of an empty emitted station suffix. -/
theorem take_drop_cons (sel : SourceSelection cert x u) :
    (stationMoves sel.role.side sel.role.odd sel.role.frame sel.role.word.bits.length
      sel.role.column.val sel.role.trace.row).drop sel.role.slot.val=
      (sel.role.position,sel.role.tile)::takeRest sel := by
  have hslot : sel.role.slot.val < (stationMoves sel.role.side sel.role.odd sel.role.frame
      sel.role.word.bits.length sel.role.column.val sel.role.trace.row).length := by
    simpa only [stationMoves,List.length_map] using sel.role.slot.isLt
  rw [List.drop_eq_getElem_cons hslot,take_station_get,takeRest_eq]

/-- The exact TAKE suffix at its own column, and the prescribed completed
station at every other column. Only the suffix starting at TAKE is emitted. -/
def selectChunk (sel : SourceSelection cert x u) (d : Fin sel.role.word.bits.length) : List Move :=
  if d.val=sel.role.column.val then
    (stationMoves sel.role.side sel.role.odd sel.role.frame sel.role.word.bits.length
      sel.role.column.val sel.role.trace.row).drop sel.role.slot.val
  else stationMoves sel.role.side sel.role.odd sel.role.frame sel.role.word.bits.length d.val
    (Tile.Construction.Select.Tail.colTrace sel.exit d.val d.isLt).row

/-- Each block in the selected suffix is serial. -/
theorem selectChunk_serial (sel : SourceSelection cert x u) (d : Fin sel.role.word.bits.length) :
    Serial (selectChunk sel d) := by
  unfold selectChunk
  split_ifs with hd
  · exact serial_drop (Tile.Construction.Passes.Cbp.StationLinks.station_serial _ _ _
      sel.role.frame_eq _ _ _) _
  · exact Tile.Construction.Passes.Cbp.StationLinks.station_serial _ _ _ sel.role.frame_eq _ _ _

/-- The TAKE block includes its actual indexed TAKE; all other stations have an LU. -/
theorem selectChunk_ne_nil (sel : SourceSelection cert x u) (d : Fin sel.role.word.bits.length) :
    selectChunk sel d ≠ [] := by
  unfold selectChunk
  split_ifs with hd
  · apply List.ne_nil_of_length_pos
    simp only [List.length_drop,stationMoves,List.length_map]
    have := sel.role.slot.isLt
    omega
  · exact List.ne_nil_of_length_pos (station_pos _ _ _ _ _ _)

/-- Consecutive complete station shapes link through their installed column seam. -/
theorem station_seam (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hf : f.turn=Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (L c d : Nat)
    (r r' : Tile.Construction.Select.Select.Row) (hd : d=c+1) (hc : c+1 < L) (hs : r'.s=r.t) :
    Seam (stationMoves side odd f L c r) (stationMoves side odd f L d r') := by
  subst d
  apply seam_of_indices
  intro hl hm
  exact Tile.Construction.Passes.Cbp.StationLinks.column_seam side odd f hf L c hc r r' hs hl hm

/-- TAKE-to-next and ordinary-next traces supply the exact physical column seams. -/
theorem selectChunk_seam (sel : SourceSelection cert x u)
    (i j : Fin sel.role.word.bits.length) (hstart : sel.role.column.val ≤ i.val)
    (hnext : j.val=i.val+1) : Seam (selectChunk sel i) (selectChunk sel j) := by
  have hj : j.val ≠ sel.role.column.val := by omega
  by_cases hi : i.val=sel.role.column.val
  · have hji : j.val=sel.role.column.val+1 := by omega
    have hrow : (Tile.Construction.Select.Tail.colTrace sel.exit j.val
        j.isLt).row.s=sel.role.trace.row.t := by
      rw [(Tile.Construction.Select.Tail.colTrace sel.exit j.val j.isLt).source_eq]
      have hbound : sel.role.column.val+1 < sel.role.word.bits.length := by have := j.isLt;omega
      have he : j=⟨sel.role.column.val+1,hbound⟩ := Fin.ext hji
      have hh := congrArg (fun d : Fin sel.role.word.bits.length =>
        (Tile.Construction.Select.Tail.colTrace sel.exit d.val d.isLt).state) he
      exact hh.trans (Tile.Construction.Select.Tail.take_next sel hbound).1
    have hs := station_seam sel.role.side sel.role.odd sel.role.frame sel.role.frame_eq
      sel.role.word.bits.length sel.role.column.val j.val sel.role.trace.row
      (Tile.Construction.Select.Tail.colTrace sel.exit j.val j.isLt).row hji
          (by have := j.isLt;omega) hrow
    simp only [selectChunk,if_pos hi,if_neg hj]
    apply seam_congr hs
    · apply drop_last
      simpa only [stationMoves,List.length_map] using sel.role.slot.isLt
    · rfl
  · have hrow : (Tile.Construction.Select.Tail.colTrace sel.exit j.val j.isLt).row.s=
        (Tile.Construction.Select.Tail.colTrace sel.exit i.val i.isLt).row.t := by
      rw [(Tile.Construction.Select.Tail.colTrace sel.exit j.val j.isLt).source_eq]
      have hbound : i.val+1 < sel.role.word.bits.length := by have := j.isLt;omega
      have he : j=⟨i.val+1,hbound⟩ := Fin.ext hnext
      have hh := congrArg (fun d : Fin sel.role.word.bits.length =>
        (Tile.Construction.Select.Tail.colTrace sel.exit d.val d.isLt).state) he
      exact hh.trans (Tile.Construction.Select.Tail.colTrace_succ
          (Tile.Construction.Select.Tail.sel_wf sel)
        sel.exit i.val hbound).1
    have hs := station_seam sel.role.side sel.role.odd sel.role.frame sel.role.frame_eq
      sel.role.word.bits.length i.val j.val
      (Tile.Construction.Select.Tail.colTrace sel.exit i.val i.isLt).row
      (Tile.Construction.Select.Tail.colTrace sel.exit j.val j.isLt).row hnext
          (by have := j.isLt;omega) hrow
    simpa only [selectChunk,if_neg hi,if_neg hj] using hs

/-- The exact filtered later-station list is unchanged by the block presentation. -/
theorem laterStations_chunks (sel : SourceSelection cert x u) :
    laterStations sel=((List.finRange sel.role.word.bits.length).filter
      (fun d => sel.role.column.val < d.val)).flatMap (selectChunk sel) := by
  unfold laterStations
  apply flatMap_congr_mem
  intro d hd
  have hlt : sel.role.column.val < d.val := of_decide_eq_true (List.mem_filter.mp hd).2
  rw [selectChunk,if_neg (by omega),placed_stationRaw]

/-- The original TAKE and all remaining station columns form a serial chain. -/
theorem select_stations_serial (sel : SourceSelection cert x u) :
    Serial ((sel.role.position,sel.role.tile)::(takeRest sel++laterStations sel)) ∧
    ((sel.role.position,sel.role.tile)::(takeRest sel++laterStations sel)).getLast?=
      (selectChunk sel ⟨sel.role.word.bits.length-1,by
          have := sel.role.column.isLt;omega⟩).getLast? := by
  have hs := serial_suffix sel.role.word.bits.length (selectChunk sel) sel.role.column
    (selectChunk_serial sel) (selectChunk_ne_nil sel) (selectChunk_seam sel)
  have hfirst : selectChunk sel sel.role.column=(sel.role.position,sel.role.tile)::takeRest
      sel := by
    simp only [selectChunk,if_pos rfl]
    exact take_drop_cons sel
  simpa only [hfirst,←laterStations_chunks,List.cons_append] using hs

/-- At the last column, the actual TAKE row or completed tail row equals the exit row. -/
theorem selectChunk_last (sel : SourceSelection cert x u) (d : Fin sel.role.word.bits.length)
    (hlast : d.val+1=sel.role.word.bits.length) :
    (selectChunk sel d).getLast?=
      (stationMoves sel.role.side sel.role.odd sel.role.frame sel.role.word.bits.length
        sel.exit.column.val sel.exit.trace.row).getLast? := by
  have hc : d.val=sel.exit.column.val := by have := sel.exit.final;omega
  unfold selectChunk
  split_ifs with hd
  · rw [drop_last _ _ (by simpa only [stationMoves,List.length_map] using sel.role.slot.isLt)]
    have hr := Tile.Construction.Select.Tail.take_last_row sel (by omega)
    rw [hr,←hd,hc]
  · rw [Tile.Construction.Select.Tail.colTrace_last_row (Tile.Construction.Select.Tail.sel_wf sel)
      sel.exit d.val hlast,hc]

/-- The exact SELECT continuation links positively from its existing TAKE through
all later stations, the live ALIGN extra, and the complete keyed return. -/
theorem selectContinuation_take_serial (sel : SourceSelection cert x u) :
    Serial ((sel.role.position,sel.role.tile)::selectContinuation sel) := by
  have hs := select_stations_serial sel
  have hlast := hs.2.trans (selectChunk_last sel
    ⟨sel.role.word.bits.length-1,by have := sel.role.column.isLt;omega⟩
    (by simp only [Fin.val_mk];have := sel.role.column.isLt;omega))
  have hlive : (cbpData sel.role.side sel.role.odd).keyOf sel.exit.trace.row.t ∈
      (cbpData sel.role.side sel.role.odd).liveKeys := by
    rw [sel.exit.live]
    exact key_mem _ _ _
  let extra := Tile.Construction.Passes.Cbp.StationLinks.headMove sel.role.side sel.role.odd
      sel.role.frame
    sel.role.word.bits.length sel.exit.column.val ((cbpData sel.role.side sel.role.odd).keyOf
        sel.exit.trace.row.t)
  have he : placed sel.role.frame sel.exit.extraMoves=[extra] :=
    Tile.Construction.Passes.Cbp.StationLinks.exit_extra sel.exit sel.role.frame
  have hm : placed sel.role.frame (sel.exit.extraMoves++sel.exit.returnMoves)=
      placed sel.role.frame sel.exit.extraMoves++placed sel.role.frame sel.exit.returnMoves := by
    exact List.map_append
  have hse : Seam
      (stationMoves sel.role.side sel.role.odd sel.role.frame sel.role.word.bits.length
        sel.exit.column.val sel.exit.trace.row) [extra] := by
    apply seam_of_indices
    intro hl hsingle
    exact Tile.Construction.Passes.Cbp.StationLinks.exit_seam _ _ _ sel.role.frame_eq _ _ _ hlive hl
  have hseam : Seam ((sel.role.position,sel.role.tile)::(takeRest sel++laterStations sel))
      (placed sel.role.frame (sel.exit.extraMoves++sel.exit.returnMoves)) :=
    seam_congr hse hlast (by rw [hm,he];rfl)
  have hserial := serial_append_of_seam hs.1
    (Tile.Construction.Return.KeyedReturnLinks.extra_return_serial sel.exit sel.role.frame
        sel.role.frame_eq) hseam
  simpa only [Tile.Construction.Return.KeyedReturnLinks.placed,placed,List.map_append,
      selectContinuation,
    List.cons_append,List.append_assoc] using hserial

/-- The SELECT continuation retains its full keyed-return endpoint. -/
theorem selectContinuation_last (sel : SourceSelection cert x u) :
    (selectContinuation sel).getLast?=(placed sel.role.frame sel.exit.returnMoves).getLast? := by
  unfold selectContinuation
  exact last_append_nonempty _ _ (return_ne_nil _ _)

/-- The TAKE anchor is present in the original finite or omega source history. -/
theorem actual_take_present (sel : SourceSelection cert x u) :
    G.1 sel.role.position=some sel.role.tile := by
  have hn := (cert.ancestry.registration sel.take).node_eq
  rw [sel.take_reg] at hn
  change (sel.role.position,sel.role.tile)=
    ((cert.history.placement sel.take).position,(cert.history.placement sel.take).tile) at hn
  have hp : sel.role.position=(cert.history.placement sel.take).position := congrArg Prod.fst hn
  have ht : sel.role.tile=(cert.history.placement sel.take).tile := congrArg Prod.snd hn
  rw [hp,ht]
  exact cert.history.nodeAtFinal sel.take

/-- An existing tile anchors a serial list, even when the emitted list is empty. -/
theorem linked_of_present_cons {ctx : Move → Prop} {a : Move} {l : List Move}
    (hs : Serial (a::l)) (ha : ctx a) : Linked ctx l := by
  apply Tile.Construction.Intake.DeliveryLinks.linked_of_serial (by simpa using serial_drop hs 1)
  intro hl
  refine ⟨a,ha,?_⟩
  have hh := hs 0 (by simp only [List.length_cons];omega)
  simpa only [List.getElem_cons_zero,List.getElem_cons_succ] using hh

/-- The original SELECT ALIGN return launches the original column-zero tile of
phase zero; the source selection supplies all frame, side and parity identities. -/
theorem select_phase0_index_link (sel : SourceSelection cert x u)
    (c : Fin (sel.root.phaseWord 0).bits.length) (hc : c.val=0) (i : Nat)
    (hi : i+1=(placed sel.role.frame sel.exit.returnMoves).length)
    (h0 : 0 <
        (pieceMoves (.cbpStation sel.root 0 c (Tile.Construction.Transport.TrunkTraces.phaseTrace
        sel.root 0 c))).length) :
    SLink ((placed sel.role.frame sel.exit.returnMoves)[i]'(by omega))
      ((pieceMoves (.cbpStation sel.root 0 c (Tile.Construction.Transport.TrunkTraces.phaseTrace
          sel.root 0 c)))[0]'h0) := by
  obtain ⟨rest,hslots⟩ :=
      List.head?_eq_some_iff.mp (Tile.Construction.Return.KeyedReturnLinks.slots_head sel.root.side
    (sel.root.phaseParity 0) (Tile.Construction.Transport.TrunkTraces.phaseTrace sel.root 0 c).row.b
      (Tile.Construction.Transport.TrunkTraces.phaseTrace sel.root 0 c).row.bp)
  obtain ⟨tl,hl⟩ : ∃ tl,pieceMoves (.cbpStation sel.root 0 c
      (Tile.Construction.Transport.TrunkTraces.phaseTrace sel.root 0 c))=
      ((sel.root.phaseFrame 0).place (Position.translate
          (cbpStationOrigin sel.root.side (sel.root.phaseParity 0)
              (sel.root.phaseWord 0).bits.length c.val)
          (Tile.Construction.Select.Select.pos (-1) 1 1)),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            sel.root.side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell sel.root.side
              (sel.root.phaseParity 0,l))
            ((cbpData sel.root.side (sel.root.phaseParity 0)).tile
              (cbpData sel.root.side (sel.root.phaseParity 0)).luKind
                (Tile.Construction.Transport.TrunkTraces.phaseTrace sel.root 0 c).row)))::tl := by
    refine ⟨?_,?_⟩
    rotate_left
    show List.map _ (List.map _ _)=_
    simp only [Fin.val_zero]
    rw [hslots]
    rfl
  rw [Tile.Construction.Return.KeyedReturnLinks.getElem_zero_of_eq hl]
  have hpos : (sel.root.phaseFrame 0).place (Position.translate
      (cbpStationOrigin sel.root.side (sel.root.phaseParity 0) (sel.root.phaseWord 0).bits.length
          c.val)
      (Tile.Construction.Select.Select.pos (-1) 1 1))=
      sel.role.frame.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((0,18,1)+Tile.Construction.Passes.Out.BtermLiftJ.sh 0)) := by
    rw [hc,Tile.Construction.Return.KeyedReturnLinks.origin_zero]
    simp only [Root.phaseFrame,Tile.Construction.Return.KeyedReturnLinks.shift_place,sel.root_frame]
    apply congrArg (fun q : Position 3 => sel.role.frame.place q)
    funext axis
    fin_cases axis <;> simp [Tile.Construction.Passes.Out.BtermLiftJ.P,
        Tile.Construction.Passes.Out.BtermLiftJ.sh,Position.translate,
      Tile.Checker.TreeStock.pos,Tile.Construction.Select.Select.pos]
  rw [hpos]
  generalize hrow : (Tile.Construction.Transport.TrunkTraces.phaseTrace sel.root 0 c).row=row
  rw [sel.root_side]
  refine Tile.Construction.Return.KeyedReturnLinks.return_launch sel.exit sel.role.frame
      sel.role.frame_eq _ ?_ i hi
  have hs : row.s=sel.root.phaseStart 0 := by
    rw [←hrow,(Tile.Construction.Transport.TrunkTraces.phaseTrace sel.root 0 c).source_eq]
    simp only [Tile.Construction.Transport.TrunkTraces.phaseTrace,
        Tile.Construction.Transport.TrunkTraces.scanColumn,hc,List.take_zero,Fin.val_zero]
    rfl
  have hstart : sel.root.phaseStart 0=
      (Tile.Construction.Align.Chain.sideTable sel.root.side
          (sel.root.phaseParity 0)).alignStart := by
    simp only [Root.phaseStart,Tile.Construction.Align.Chain.phaseT,
        Tile.Construction.Select.Select.BFTable.phaseStart,
      Nat.zero_le,ite_true,Tile.Construction.Select.Select.BFTable.alignS]
    rfl
  have hpar : sel.root.phaseParity 0= !sel.role.odd := by
    change (!sel.root.parity) = (!sel.role.odd)
    rw [sel.root_parity]
  rw [GlueLift.liftTile_apply,Tile.Construction.Select.Select.Data.tile_apply,
      Tile.Construction.Return.KeyedReturnLinks.lu_face]
  show some (Tile.Construction.Family.SelectSpelling.spell sel.role.side (sel.root.phaseParity 0,
    ((cbpData sel.role.side (sel.root.phaseParity 0)).launchClass,
      [row.s])))=_
  rw [hs,hstart,hpar,sel.root_side,sel.exit_key,
      Tile.Construction.Return.KeyedReturnLinks.launch_align]

/-- The exact SELECT continuation hands off to the full dispatch trunk. -/
theorem select_trunk_seam (sel : SourceSelection cert x u) (bay : Fin 3) :
    Seam (selectContinuation sel) (trunkMoves sel.root bay) := by
  have hL := Tile.Construction.Transport.TrunkTraces.phaseWord_pos sel.root 0
  let c : Fin (sel.root.phaseWord 0).bits.length := ⟨0,hL⟩
  have hs : Seam (placed sel.role.frame sel.exit.returnMoves)
      (pieceMoves (.cbpStation sel.root 0 c (Tile.Construction.Transport.TrunkTraces.phaseTrace
          sel.root 0 c))) := by
    apply seam_of_indices
    intro hl hm
    exact select_phase0_index_link sel c rfl _ (by omega) hm
  exact seam_congr hs (selectContinuation_last sel)
    ((trunkMoves_head sel.root bay).trans (phaseMoves_head sel.root 0 c rfl))

/-- The original existing TAKE anchors every tile of the exact delivery prefix. -/
theorem delivery_take_serial (sel : SourceSelection cert x u) (bay : Fin 3) :
    Serial ((sel.role.position,sel.role.tile)::delivery sel bay) := by
  have hs := selectContinuation_take_serial sel
  have hseam : Seam ((sel.role.position,sel.role.tile)::selectContinuation sel)
      (trunkMoves sel.root bay) := by
    apply seam_congr (select_trunk_seam sel bay)
    · have hr := return_ne_nil sel.exit sel.role.frame
      have hn : selectContinuation sel ≠ [] := by
        intro he
        have hh := selectContinuation_last sel
        rw [he] at hh
        exact hr (List.getLast?_eq_none_iff.mp hh.symm)
      cases he : selectContinuation sel with
      | nil => exact False.elim (hn he)
      | cons a rest => rfl
    · rfl
  have hh := serial_append_of_seam hs (trunkMoves_serial sel.root bay) hseam
  simpa only [delivery,List.cons_append] using hh

/-- Every exact SELECT-and-trunk delivery move has a positive earlier parent or
its actual TAKE in the original finite/omega state. -/
theorem delivery_linked (sel : SourceSelection cert x u) (bay : Fin 3) :
    Linked (fun a => G.1 a.1=some a.2) (delivery sel bay) :=
  linked_of_present_cons (delivery_take_serial sel bay) (actual_take_present sel)

end Selection

#check @delivery_linked
#print axioms delivery_linked
#print axioms select_stations_serial
#print axioms selectChunk_last
#print axioms serial_suffix
#print axioms take_drop_cons
#print axioms trunkMoves_serial
#print axioms phases_serial
#print axioms phaseMoves_serial
#print axioms stations_serial
#print axioms cbpWord_serial
#print axioms fupFan_serial
end
end Tile.Construction.Intake.DeliveryPrefixParents
