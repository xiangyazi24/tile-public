/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOutLiftConsistent
import Tile.Section4.Round3.R5StarPredSeams
import Tile.Section4.Round3.R5StarTravelConsistent

/-! Adjacent TRAVEL passes retain their actual input/output coupling.
The local station comparisons concern the original unsheared source shapes;
they never replace the actual next read bit by an independent choice.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarTravelAdjacentConsistent
open Tile.ATAM Tile.Geometry
open Tile.Section4.U4
open R5StarOutgoingSource (WordVersion Engine SourcePiece RunContext NativeFrame bitRun)
open R5StarOutgoingSource.Dispatch (Root)
open R5StarOutgoingEnvelope (At cK mk0 wTrv)
open R5StarTravelWord (stageVal stageWord)
open R5TravelRouteOK (modeAt)
open FanStructuralWord (chainId)
open R5Lift1J (Parity Ent Pt)

/-- Every output bit is the transition output at the retained input prefix. -/
theorem bitRun_output_get? {State : Type} (delta : State → Bool → Bool × State) :
    ∀ (word : List Bool) (st : State) (c : Nat),
      (bitRun delta st word).1[c]? =
        word[c]?.map (fun b => (delta (R5StarOutgoingSource.controlAt delta st word c) b).1) := by
  intro word
  induction word with
  | nil => intro st c; simp [bitRun]
  | cons b word ih =>
    intro st c
    cases c with
    | zero => simp [bitRun,R5StarOutgoingSource.controlAt]
    | succ c =>
      simpa only [bitRun,List.getElem?_cons_succ,R5StarOutgoingSource.controlAt,List.take_succ_cons] using
        ih (delta st b).2 c

/-- The read bit of the written word is exactly this station's written bit. -/
theorem travel_output_get (w : List Bool) (mode : TravelTrvR5Key.Mode)
    (c : Nat) (hc : c < w.length) :
    (Engine.output (.travel mode) w)[c]'(by rw [R5StarDelayGeneration.output_length];exact hc) =
      TravelTrvR5Control.written (Engine.stateAt (.travel mode) w c) w[c] := by
  have h := bitRun_output_get? (Engine.delta (.travel mode)) w (Engine.initial (.travel mode)) c
  change (Engine.output (.travel mode) w)[c]? =
    w[c]?.map (fun b => TravelTrvR5Control.written (Engine.stateAt (.travel mode) w c) b) at h
  have ho : c < (Engine.output (.travel mode) w).length := by
    rw [R5StarDelayGeneration.output_length]
    exact hc
  simpa only [List.getElem?_eq_getElem hc,List.getElem?_eq_getElem ho,
    Option.map_some,Option.some.injEq] using h


/-- The exact next pass produced by an actual nonfinal TRAVEL pass.
The retained word version, parity, mode and frame all come from passNext. -/
theorem travel_next_eq
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i stage : Nat}
    (w : WordVersion) (p : Parity) (mode : TravelTrvR5Key.Mode)
    (f : NativeFrame) (ctx' : RunContext) (f' : NativeFrame)
    (hseg : R5StarOutgoingLegs.segAt bay idx = .trv stage)
    (hA : At n root bay s idx i ⟨w,.travel p mode⟩ f)
    (hi : i < stageVal n (chainId bay) stage)
    (hn : R5StarArmPasses.passNext ⟨w,.travel p mode⟩ f = some (.outgoing ctx' f')) :
    ctx' = ⟨w.write (Engine.output (.travel mode) w.bits),
      .travel p.flip (modeAt (stageVal n (chainId bay) stage) (i+1))⟩ ∧
    f' = f.shift (Tile.Checker.TreeStock.pos 0 17 0) := by
  classical
  have hcl := hA.2.2.2.2
  rw [hseg] at hcl
  obtain ⟨-,hiV,⟨p0,hkind⟩,hbits⟩ := hcl
  have hmode : mode = modeAt (stageVal n (chainId bay) stage) i := by
    exact (R5StarOutgoingSource.RunKind.travel.inj hkind).2
  subst mode
  obtain ⟨hj,-,-⟩ := R5StarOutgoingLegs.trv_leg n bay hA.1 hseg
  obtain ⟨-,hk⟩ := R5StarTravelWord.travel_step (cK root bay) (mk0 root bay) n
    (chainId bay) stage i hj hi
  change w.bits = stageWord (cK root bay) (mk0 root bay) n (chainId bay) stage i at hbits
  rw [←hbits] at hk
  let key : TravelTrvR5Key.Key := if stageVal n (chainId bay) stage-i-1 ≠ 0 then .contD else .contT
  have hex : ∃ key, TravelTrvR5Control.finalKey
      (Engine.finalState (.travel (modeAt (stageVal n (chainId bay) stage) i)) w.bits) =
        some (.live key) := ⟨key,hk⟩
  have hkey : hex.choose = key := by
    exact TravelTrvR5Control.FinalKey.live.inj (Option.some.inj (hex.choose_spec.symm.trans hk))
  simp only [R5StarArmPasses.passNext,R5StarArmPasses.passPieces,
    R5StarArmPasses.travelPieces,dif_pos hex,List.getLast?_append,
    List.getLast?_singleton,Option.some_or,Option.bind_some,SourcePiece.handoff,hkey] at hn
  change some (R5StarOutgoingSource.travelReceiver
    (w.write (Engine.output (.travel (modeAt (stageVal n (chainId bay) stage) i)) w.bits))
    p key (f.shift (Tile.Checker.TreeStock.pos 0 17 0))) = some (.outgoing ctx' f') at hn
  have hm : modeAt (stageVal n (chainId bay) stage) (i+1) =
      if stageVal n (chainId bay) stage-i-1 ≠ 0 then .D else .T := by
    simp only [modeAt]
    split_ifs <;> congr 1 <;> omega
  rw [hm]
  dsimp only [key] at hn
  split_ifs at hn ⊢ <;>
    simpa only [R5StarOutgoingSource.travelReceiver,TravelTrvR5Key.receiver,
      Option.some.injEq,R5StarOutgoingSource.HandoffTarget.outgoing.injEq] using hn.symm

/-- Fixed original shape bounds, with the actual northShift retained. -/
private def station_bounds_check (p : Parity) (b w : Bool) : Bool :=
  (R5TravelJ.entsT p b w).all fun en =>
    decide (-1 ≤ en.c.2.1 ∧ en.c.2.1 ≤ 20 ∧ (16 ≤ en.c.2.1 → en.c.1 ≤ 5) ∧
      en.c ≠ (-1,18,0) ∧
      (en.c.1 = 31 → en.c.2.1 ≤ 3 → en.c = (31,1,0)))

private theorem station_bounds_checked (p : Parity) (b w : Bool) :
    station_bounds_check p b w = true := by
  cases p <;> cases b <;> cases w <;> decide

/-- Only the two potentially overlapping vertical bands are compared.
The next read is the old written bit; its written bit remains arbitrary. -/
private def station_pair_check (p : Parity) (b w v : Bool) : Bool :=
  ((R5TravelJ.entsT p b w).filter fun a => decide (16 ≤ a.c.2.1)).all fun a =>
    ((R5TravelJ.entsT p.flip w v).filter fun z => decide (z.c.2.1 ≤ 3)).all fun z =>
      decide (a.c ≠ (z.c.1,17+z.c.2.1,z.c.2.2))

private theorem station_pair_checked (p : Parity) (b w v : Bool) :
    station_pair_check p b w v = true := by
  cases p <;> cases b <;> cases w <;> cases v <;> decide


/-- The checked source bounds apply to every actual native station entry. -/
theorem station_bounds (p : Parity) (b w : Bool) (a : Ent)
    (ha : a ∈ R5TravelJ.entsT p b w) :
    -1 ≤ a.c.2.1 ∧ a.c.2.1 ≤ 20 ∧ (16 ≤ a.c.2.1 → a.c.1 ≤ 5) ∧
      a.c ≠ (-1,18,0) ∧ (a.c.1 = 31 → a.c.2.1 ≤ 3 → a.c = (31,1,0)) := by
  have h := List.all_eq_true.mp (station_bounds_checked p b w) a ha
  simpa only [decide_eq_true_eq] using h

/-- At the same column the actual written/read bit coupling excludes the
only possible upper-store versus lower-reader overlap. -/
theorem station_pair_same_column_ne (p : Parity) (b w v : Bool) (a z : Ent)
    (ha : a ∈ R5TravelJ.entsT p b w) (hz : z ∈ R5TravelJ.entsT p.flip w v)
    (haY : 16 ≤ a.c.2.1) (hzY : z.c.2.1 ≤ 3) :
    a.c ≠ (z.c.1,17+z.c.2.1,z.c.2.2) := by
  have ha' : a ∈ (R5TravelJ.entsT p b w).filter (fun a => decide (16 ≤ a.c.2.1)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro ha haY
  have hz' : z ∈ (R5TravelJ.entsT p.flip w v).filter (fun z => decide (z.c.2.1 ≤ 3)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro hz hzY
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (station_pair_checked p b w v) a ha') z hz'
  simpa only [decide_eq_true_eq] using h

/-- The actual next-frame y translation in native integer coordinates. -/
def up17 (u : Pt) : Pt := (u.1,17+u.2.1,u.2.2)

/-- Original adjacent station columns are disjoint once equal column
indices imply the actual read/write bit relation. Different-column
boundary exclusion requires no relation between their read bits. -/
theorem station_pair_positions_ne (p : Parity) (b w b' v : Bool)
    (a z : Ent) (ha : a ∈ R5TravelJ.entsT p b w)
    (hz : z ∈ R5TravelJ.entsT p.flip b' v) (c d : Nat)
    (hcouple : c = d → b' = w) :
    R5ChainLiftOutBox.sx (32*(c:Int)) a.c ≠
      up17 (R5ChainLiftOutBox.sx (32*(d:Int)) z.c) := by
  obtain ⟨hay0,hay1,hax,hanot,-⟩ := station_bounds p b w a ha
  obtain ⟨hzy0,hzy1,-,-,hzright⟩ := station_bounds p.flip b' v z hz
  obtain ⟨haxrange,-,-⟩ := (R5TravelJ.allShapesT p b w).slab a ha
  obtain ⟨hzxrange,-,-⟩ := (R5TravelJ.allShapesT p.flip b' v).slab z hz
  intro he
  have hx := congrArg (fun q : Pt => q.1) he
  have hy := congrArg (fun q : Pt => q.2.1) he
  have hh := congrArg (fun q : Pt => q.2.2) he
  simp only [R5ChainLiftOutBox.sx,up17] at hx hy hh
  have haY : 16 ≤ a.c.2.1 := by omega
  have hzY : z.c.2.1 ≤ 3 := by omega
  have hax5 := hax haY
  by_cases hcd : c = d
  · have hread := hcouple hcd
    subst d
    subst b'
    apply station_pair_same_column_ne p b w v a z ha hz haY hzY
    apply Prod.ext
    · omega
    · apply Prod.ext <;> omega
  · have hnear : c = d+1 := by omega
    have hzX : z.c.1 = 31 := by omega
    have haX : a.c.1 = -1 := by omega
    have hfork := hzright hzX hzY
    have hzY1 : z.c.2.1 = 1 := congrArg (fun q : Pt => q.2.1) hfork
    have hzZ0 : z.c.2.2 = 0 := congrArg (fun q : Pt => q.2.2) hfork
    apply hanot
    exact Prod.ext haX (Prod.ext (by change a.c.2.1 = 18; omega)
      (by change a.c.2.2 = 0; omega))


/-- The original stations of a TRAVEL pass and its written next word
are disjoint at the actual next-frame shift. The next written bit is
unrestricted; only its read bit is produced by the old output. -/
theorem travel_stations_written_next_ne
    (w : WordVersion) (p : Parity) (mode mode' : TravelTrvR5Key.Mode)
    (c : Fin w.bits.length)
    (d : Fin (w.write (Engine.output (.travel mode) w.bits)).bits.length)
    (turn : Fin 4) (a b : R5StarOutgoingSource.StringMove)
    (ha : a ∈ (SourcePiece.travelStation w p mode c).moves turn)
    (hb : b ∈ (SourcePiece.travelStation (w.write (Engine.output (.travel mode) w.bits))
      p.flip mode' d).moves turn) :
    a.1 ≠ Tile.Checker.TreeStock.pos 0 17 0 + b.1 := by
  have ha' := List.mem_map_of_mem (f := Prod.fst) ha
  have hb' := List.mem_map_of_mem (f := Prod.fst) hb
  rw [R5StarTravelConsistent.station_positions] at ha' hb'
  obtain ⟨x,hx,hax⟩ := List.mem_map.mp ha'
  obtain ⟨z,hz,hbz⟩ := List.mem_map.mp hb'
  have hcouple : c.val = d.val →
      (w.write (Engine.output (.travel mode) w.bits)).bits[d.val] =
        TravelTrvR5Control.written (Engine.stateAt (.travel mode) w.bits c.val) w.bits[c.val] := by
    intro hcd
    simpa only [WordVersion.write,←hcd] using travel_output_get w.bits mode c.val c.isLt
  have hne := station_pair_positions_ne p _ _ _ _ x z hx hz c.val d.val hcouple
  intro he
  apply hne
  rw [←hax,←hbz] at he
  have hp := congrArg R5Lift1J.P3 he
  simpa [R5Lift1J.P3,R5OutBtermLiftJ.P,Tile.Checker.TreeStock.pos,
    Pi.add_apply,up17] using hp


/-- Actual source SS comparison for adjacent same-leg TRAVEL passes.
The next word/parity/mode/frame are produced from the original passNext,
with no independently specified output or liveness premise. -/
theorem adjacent_actual_stations_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i stage : Nat}
    (w : WordVersion) (p : Parity) (mode : TravelTrvR5Key.Mode)
    (f : NativeFrame) (ctx' : RunContext) (f' : NativeFrame)
    (hseg : R5StarOutgoingLegs.segAt bay idx = .trv stage)
    (hA : At n root bay s idx i ⟨w,.travel p mode⟩ f)
    (hi : i < stageVal n (chainId bay) stage)
    (hn : R5StarArmPasses.passNext ⟨w,.travel p mode⟩ f = some (.outgoing ctx' f'))
    (c : Fin w.bits.length) (d : Fin ctx'.word.bits.length)
    (a b : R5StarOutgoingSource.StringMove)
    (ha : a ∈ (SourcePiece.travelStation w p mode c).moves f.turn)
    (hb : b ∈ (SourcePiece.travelStation ctx'.word p.flip
      (modeAt (stageVal n (chainId bay) stage) (i+1)) d).moves f'.turn) :
    f.place a.1 ≠ f'.place b.1 := by
  obtain ⟨rfl,rfl⟩ := travel_next_eq w p mode f ctx' f' hseg hA hi hn
  have hne := travel_stations_written_next_ne w p mode
    (modeAt (stageVal n (chainId bay) stage) (i+1)) c d f.turn a b ha hb
  intro he
  apply hne
  rw [R5StarPredSeams.frame_shift_place] at he
  apply QuarterTurn.rotatePosition_injective (QT.rhoPow f.turn.val)
  exact add_left_cancel he

#check @adjacent_actual_stations_ne
#print axioms adjacent_actual_stations_ne
#check @travel_stations_written_next_ne
#print axioms travel_stations_written_next_ne
#check @station_pair_positions_ne
#print axioms station_pair_positions_ne
#check @bitRun_output_get?
#print axioms bitRun_output_get?
#check @travel_output_get
#print axioms travel_output_get
#check @travel_next_eq
#print axioms travel_next_eq
#print axioms station_bounds_checked
#print axioms station_pair_checked

/-! Exact emitted-route comparisons from the source analysis. The reference LU is
excluded from trvCells and every repetition index remains symbolic. -/
open R5OutBtermLiftJ (sh tailC segC headCell headPiece segsC mem_segsC)
open FamilySelectKeyedRouteStructural (Phase)
open R5ChainLiftOutBox (sx)

/-- The actual emitted route, with its old reset head and without the prospective LU. -/
def trvCells (m : Nat) : List Pt :=
  headCell m :: R5StarOutLiftConsistent.BtermStations.bodyCells m

/-- Source-body decomposition, using the checked arbitrary-length mem_segsC. -/
private theorem route_cases (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ trvCells (L - 1)) :
    q = headCell (L - 1) ∨
    (∃ t ∈ tailC, q = t + sh L) ∨
    (∃ a ∈ segC .first, q = a + sh L) ∨
    (∃ j : Nat, 1 ≤ j ∧ j < L ∧
      ∃ a ∈ segC .middle, q = a + sh j) ∨
    (∃ a ∈ headPiece.map Prod.fst, q = a + sh 0) := by
  have hsub : (L - 1) + 1 = L := by omega
  simp only [trvCells, R5StarOutLiftConsistent.BtermStations.bodyCells,
    hsub, List.mem_cons, List.mem_append] at hq
  rcases hq with hhead | ht | hf | hm | hh
  · exact Or.inl hhead
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp ht
    exact Or.inr (Or.inl ⟨a, ha, he.symm⟩)
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hf
    exact Or.inr (Or.inr (Or.inl ⟨a, ha, he.symm⟩))
  · obtain ⟨j, hj1, hjm, a, ha, rfl⟩ := mem_segsC hm
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨j, hj1, by omega, a, ha, rfl⟩)))
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hh
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, he.symm⟩)))

/- These are finite checks of the ORIGINAL fixed reader/store/return/guide
   and three fixed path constructors; L and all repetition indices stay free.
   In particular, the station here is unsheared entsT/stationPieceL. -/
private theorem station_box (p : Parity) (b v : Bool) :
    ∀ e ∈ R5TravelJ.entsT p b v,
      -1 ≤ e.c.1 ∧ e.c.1 ≤ 31 ∧ -1 ≤ e.c.2.1 := by
  intro e he
  have hx := (R5TravelJ.allShapesT p b v).slab e he
  exact ⟨hx.1.1,hx.1.2,(station_bounds p b v e he).1⟩

private theorem tail_y :
    ∀ a ∈ tailC, a.2.1 ≤ 8 := by decide

private theorem seg_y (ph : Phase) :
    ∀ a ∈ segC ph,
      8 ≤ a.2.1 ∧ a.2.1 ≤ (if ph = .first then (18 : ℤ) else 19) := by
  cases ph <;> decide

private theorem seg_high_x (ph : Phase) :
    ∀ a ∈ segC ph, 16 ≤ a.2.1 →
      -3 ≤ a.1 ∧ a.1 ≤ 2 := by
  cases ph <;> decide

private theorem head_box :
    ∀ a ∈ headPiece.map Prod.fst,
      -2 ≤ a.1 ∧ a.1 ≤ 2 ∧ 8 ≤ a.2.1 ∧ a.2.1 ≤ 25 := by
  decide

/- Exact finite local coordinate comparisons, never entire routes.
   The first segment needs delta=1 only: delta=0 would include the
   non-existent next station column c=L and is intentionally NOT claimed. -/
private def rsLeaf (ph : Phase) (delta : ℤ)
    (p : Parity) (b v : Bool) : Bool :=
  ((segC ph).filter fun a => decide (16 ≤ a.2.1)).all fun a =>
    ((R5TravelJ.entsT p b v).filter fun e => decide (e.c.2.1 ≤ 2)).all fun e =>
      decide ((a.1 + 32 * delta - 1, a.2.1, a.2.2) ≠ up17 e.c)

private def rsHeadLeaf (p : Parity) (b v : Bool) : Bool :=
  ((headPiece.map Prod.fst).filter fun a => decide (16 ≤ a.2.1)).all fun a =>
    ((R5TravelJ.entsT p b v).filter fun e => decide (e.c.2.1 ≤ 8)).all fun e =>
      decide ((a.1 - 1, a.2.1, a.2.2) ≠ up17 e.c)

private theorem rs_first_check (p : Parity) (b v : Bool) :
    rsLeaf .first 1 p b v = true := by
  cases p <;> cases b <;> cases v <;> decide

private theorem rs_middle_check (p : Parity) (b v : Bool) :
    rsLeaf .middle 0 p b v = true ∧
    rsLeaf .middle 1 p b v = true := by
  cases p <;> cases b <;> cases v <;> decide

private theorem rs_head_check (p : Parity) (b v : Bool) :
    rsHeadLeaf p b v = true := by
  cases p <;> cases b <;> cases v <;> decide

private theorem rs_leaf_ne (ph : Phase) (delta : ℤ)
    (p : Parity) (b v : Bool) (h : rsLeaf ph delta p b v = true)
    (a : Pt) (ha : a ∈ segC ph)
    (e : Ent) (he : e ∈ R5TravelJ.entsT p b v) :
    (a.1 + 32 * delta - 1, a.2.1, a.2.2) ≠ up17 e.c := by
  intro hEq
  have hy := congrArg (fun q : Pt => q.2.1) hEq
  simp only [up17] at hy
  have eymin := (station_box p b v e he).2.2
  have aymax : a.2.1 ≤ 19 := by
    have hm := (seg_y ph a ha).2
    split_ifs at hm <;> omega
  have haY : 16 ≤ a.2.1 := by omega
  have heY : e.c.2.1 ≤ 2 := by omega
  have ha' : a ∈ (segC ph).filter (fun a => decide (16 ≤ a.2.1)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro ha haY
  have he' : e ∈ (R5TravelJ.entsT p b v).filter (fun e => decide (e.c.2.1 ≤ 2)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro he heY
  exact (of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp h) a ha')) e he')) hEq

private theorem rs_head_ne (p : Parity) (b v : Bool)
    (a : Pt) (ha : a ∈ headPiece.map Prod.fst)
    (e : Ent) (he : e ∈ R5TravelJ.entsT p b v) :
    (a.1 - 1, a.2.1, a.2.2) ≠ up17 e.c := by
  intro hEq
  have hy := congrArg (fun q : Pt => q.2.1) hEq
  simp only [up17] at hy
  have eymin := (station_box p b v e he).2.2
  have aymax := (head_box a ha).2.2.2
  have haY : 16 ≤ a.2.1 := by omega
  have heY : e.c.2.1 ≤ 8 := by omega
  have ha' : a ∈ (headPiece.map Prod.fst).filter (fun a => decide (16 ≤ a.2.1)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro ha haY
  have he' : e ∈ (R5TravelJ.entsT p b v).filter (fun e => decide (e.c.2.1 ≤ 8)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro he heY
  exact (of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp
      (rs_head_check p b v)) a ha')) e he')) hEq

/- Coordinate extraction from exactly sh and the source sx, with no
   sheared-LIFT or independent successor context substituted. -/
private theorem rs_xyz (a e : Pt) (j c : Nat)
    (h : a + sh j = up17 (sx (32 * (c : ℤ)) e)) :
    a.1 + 32 * (j : ℤ) - 1 = e.1 + 32 * (c : ℤ) ∧
    a.2.1 = 17 + e.2.1 ∧ a.2.2 = e.2.2 := by
  have hx := congrArg (fun q : Pt => q.1) h
  have hy := congrArg (fun q : Pt => q.2.1) h
  have hz := congrArg (fun q : Pt => q.2.2) h
  simp [sh,sx,up17,Prod.fst_add,Prod.snd_add] at hx hy hz
  exact ⟨by omega,by omega,by omega⟩

private theorem rs_local (a e : Pt) (j c : Nat) (delta : ℤ)
    (h : a + sh j = up17 (sx (32 * (c : ℤ)) e))
    (hd : (j : ℤ) = (c : ℤ) + delta) :
    (a.1 + 32 * delta - 1, a.2.1, a.2.2) = up17 e := by
  obtain ⟨hx, hy, hz⟩ := rs_xyz a e j c h
  apply Prod.ext
  · dsimp [up17]; omega
  · apply Prod.ext
    · dsimp [up17]; omega
    · dsimp [up17]; omega

/-- OLD emitted route / NEXT unsheared station. Every width L≥2 and
    every actual next station column c<L; station parity/read/written
    parameters are deliberately arbitrary, because no coupling is needed. -/
theorem travel_RS (L : Nat) (hL : 2 ≤ L)
    (p : Parity) (b v : Bool) (c : Nat) (hc : c < L)
    (e : Ent) (he : e ∈ R5TravelJ.entsT p b v)
    (q : Pt) (hq : q ∈ trvCells (L - 1)) :
    q ≠ up17 (sx (32 * (c : ℤ)) e.c) := by
  intro hEq
  obtain ⟨exlo, exhi, eylo⟩ := station_box p b v e he
  rcases route_cases L hL q hq with hhead | htail | hfirst | hmiddle | hlast
  · rw [hhead] at hEq
    have hy := congrArg (fun x : Pt => x.2.1) hEq
    simp [headCell, sh, up17, sx, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨a, ha, rfl⟩ := htail
    have hy := (rs_xyz a e.c L c hEq).2.1
    have hbound := tail_y a ha
    omega
  · obtain ⟨a, ha, rfl⟩ := hfirst
    obtain ⟨hx, hy, hz⟩ := rs_xyz a e.c L c hEq
    have hu : 16 ≤ a.2.1 := by omega
    obtain ⟨axlo, axhi⟩ := seg_high_x .first a ha hu
    have hd : (L : ℤ) = (c : ℤ) + 1 := by
      have hcc : (c : ℤ) < L := by exact_mod_cast hc
      omega
    have heq : (a.1 + 32 * (1 : ℤ) - 1,
        a.2.1, a.2.2) = up17 e.c :=
      rs_local a e.c L c 1 hEq hd
    exact rs_leaf_ne .first 1 p b v (rs_first_check p b v)
      a ha e he heq
  · obtain ⟨j, hj1, hjL, a, ha, rfl⟩ := hmiddle
    obtain ⟨hx, hy, hz⟩ := rs_xyz a e.c j c hEq
    have hu : 16 ≤ a.2.1 := by omega
    obtain ⟨axlo, axhi⟩ := seg_high_x .middle a ha hu
    have hdiff : (j : ℤ) = (c : ℤ) ∨
        (j : ℤ) = (c : ℤ) + 1 := by
      omega
    rcases hdiff with hd | hd
    · have heq : (a.1 + 32 * (0 : ℤ) - 1,
          a.2.1, a.2.2) = up17 e.c :=
        rs_local a e.c j c 0 hEq (by omega)
      exact rs_leaf_ne .middle 0 p b v (rs_middle_check p b v).1
        a ha e he heq
    · have heq : (a.1 + 32 * (1 : ℤ) - 1,
          a.2.1, a.2.2) = up17 e.c :=
        rs_local a e.c j c 1 hEq hd
      exact rs_leaf_ne .middle 1 p b v (rs_middle_check p b v).2
        a ha e he heq
  · obtain ⟨a, ha, rfl⟩ := hlast
    obtain ⟨hx, hy, hz⟩ := rs_xyz a e.c 0 c hEq
    obtain ⟨axlo, axhi, aylo, ayhi⟩ := head_box a ha
    have hc0 : c = 0 := by
      have hcn : (0 : ℤ) ≤ (c : ℤ) := by exact_mod_cast (Nat.zero_le c)
      omega
    subst c
    have heq : (a.1 - 1, a.2.1, a.2.2) = up17 e.c :=
      by simpa only [mul_zero,add_zero] using rs_local a e.c 0 0 0 hEq (by omega)
    exact rs_head_ne p b v a ha e he heq

/-!  RR: only the exact emitted head reaches y=25; the first and
     middle lower segments end below this height.  The next middle
     segment at j=1 is the only one whose x-band can meet old head. -/

private theorem rr_head_middle_check :
    ((headPiece.map Prod.fst).all fun a =>
      (segC .middle).all fun b =>
        decide (a + sh 0 ≠ up17 (b + sh 1))) = true := by
  decide

private theorem rr_head_head_check :
    ((headPiece.map Prod.fst).all fun a =>
      (headPiece.map Prod.fst).all fun b =>
        decide (a + sh 0 ≠ up17 (b + sh 0))) = true := by
  decide

private theorem rr_head_middle_ne (a b : Pt)
    (ha : a ∈ headPiece.map Prod.fst)
    (hb : b ∈ segC .middle) :
    a + sh 0 ≠ up17 (b + sh 1) :=
  of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp
      rr_head_middle_check) a ha)) b hb)

private theorem rr_head_head_ne (a b : Pt)
    (ha : a ∈ headPiece.map Prod.fst)
    (hb : b ∈ headPiece.map Prod.fst) :
    a + sh 0 ≠ up17 (b + sh 0) :=
  of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp
      rr_head_head_check) a ha)) b hb)

private theorem rr_old_y_bound (L : Nat) (hL : 2 ≤ L)
    (q : Pt) (hq : q ∈ trvCells (L - 1)) :
    q.2.1 ≤ 25 := by
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q; simp [headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add]
  · obtain ⟨a, ha, rfl⟩ := ht
    have hy := tail_y a ha
    simpa [sh,Prod.fst_add,Prod.snd_add] using (show a.2.1 ≤ (25 : Int) by omega)
  · obtain ⟨a, ha, rfl⟩ := hf
    have hy := (seg_y .first a ha).2
    simpa [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] using (show a.2.1 ≤ (25 : ℤ) by omega)
  · obtain ⟨j, hj1, hjL, a, ha, rfl⟩ := hm
    have hy := (seg_y .middle a ha).2
    simpa [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] using (show a.2.1 ≤ (25 : ℤ) by omega)
  · obtain ⟨a, ha, rfl⟩ := hh
    have hy := (head_box a ha).2.2.2
    simpa [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] using hy

private theorem rr_high_before_tail (L : Nat) (hL : 2 ≤ L)
    (q : Pt) (hq : q ∈ trvCells (L - 1))
    (hy : 19 ≤ q.2.1) :
    q.1 < 32 * (L : ℤ) - 1 := by
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q
    simp [headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
  · obtain ⟨a, ha, rfl⟩ := ht
    have hya := tail_y a ha
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨a, ha, rfl⟩ := hf
    have hya : a.2.1 ≤ 18 := by simpa using (seg_y .first a ha).2
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨j, hj1, hjL, a, ha, rfl⟩ := hm
    have hxa := (R5OutBtermLiftJ.seg_geom .middle).2.1 a ha
    have hj : (j : ℤ) < L := by exact_mod_cast hjL
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at *
    omega
  · obtain ⟨a, ha, rfl⟩ := hh
    have hxa := head_box a ha
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add]
    omega

/- When equality forces the old route's maximal y=25, only its
   genuinely emitted last head remains. -/
private theorem rr_top_is_head (L : Nat) (hL : 2 ≤ L)
    (q : Pt) (hq : q ∈ trvCells (L - 1))
    (hy : 25 ≤ q.2.1) :
    ∃ a ∈ headPiece.map Prod.fst, q = a + sh 0 := by
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q
    simp [headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
  · obtain ⟨a, ha, rfl⟩ := ht
    have hya := tail_y a ha
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨a, ha, rfl⟩ := hf
    have hya : a.2.1 ≤ 18 := by simpa using (seg_y .first a ha).2
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨j, hj1, hjL, a, ha, rfl⟩ := hm
    have hya := (seg_y .middle a ha).2
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · exact hh

/-- OLD emitted route / NEXT emitted route, with exactly the same width.
    The native +17 shift acts on the entire next return, including its
    head, and neither route contains its prospective LU. -/
theorem travel_RR (L : Nat) (hL : 2 ≤ L)
    (q r : Pt) (hq : q ∈ trvCells (L - 1))
    (hr : r ∈ trvCells (L - 1)) :
    q ≠ up17 r := by
  intro heq
  rcases route_cases L hL r hr with rh | rt | rf | rm | rhd
  · subst r
    have hy : 19 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      simp [up17, headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    have hx := rr_high_before_tail L hL q hq hy
    have h := congrArg (fun x : Pt => x.1) heq
    simp [up17, headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
    omega
  · obtain ⟨b, hb, rfl⟩ := rt
    have hy : 19 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby : 2 ≤ b.2.1 := by
        -- Original tail starts after (0,2,0), ending at the fork y=8.
        exact (show ∀ x ∈ tailC, 2 ≤ x.2.1 from by decide) b hb
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    have hx := rr_high_before_tail L hL q hq hy
    have hb0 : 0 ≤ b.1 := (R5OutBtermLiftJ.tail_geom).2.1 b hb |>.1
    have h := congrArg (fun x : Pt => x.1) heq
    simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
    omega
  · obtain ⟨b, hb, rfl⟩ := rf
    have hy : 25 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby := (seg_y .first b hb).1
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    obtain ⟨a, ha, rfl⟩ := rr_top_is_head L hL q hq hy
    have hxa := (head_box a ha).2.1
    have hxb := (R5OutBtermLiftJ.seg_geom .first).2.1 b hb |>.1
    have h := congrArg (fun x : Pt => x.1) heq
    simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
    have hcast : (2 : ℤ) ≤ L := by exact_mod_cast hL
    omega
  · obtain ⟨j, hj1, hjL, b, hb, rfl⟩ := rm
    have hy : 25 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby := (seg_y .middle b hb).1
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    obtain ⟨a, ha, rfl⟩ := rr_top_is_head L hL q hq hy
    by_cases hj : j = 1
    · subst j
      exact rr_head_middle_ne a b ha hb heq
    · have hj2 : (2 : ℤ) ≤ j := by omega
      have hxa := (head_box a ha).2.1
      have hxb := (R5OutBtermLiftJ.seg_geom .middle).2.1 b hb |>.1
      have h := congrArg (fun x : Pt => x.1) heq
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
  · obtain ⟨b, hb, rfl⟩ := rhd
    have hy : 25 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby := (head_box b hb).2.2.1
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    obtain ⟨a, ha, rfl⟩ := rr_top_is_head L hL q hq hy
    exact rr_head_head_ne a b ha hb heq



/-- OLD native station / NEXT emitted return. Only the next tail has
small enough y to meet the old station, and lies strictly beyond its
last possible high store column. -/
theorem travel_SR (L : Nat) (hL : 2 ≤ L) (p : Parity) (b v : Bool)
    (c : Nat) (hc : c < L) (a : Ent) (ha : a ∈ R5TravelJ.entsT p b v)
    (q : Pt) (hq : q ∈ trvCells (L-1)) :
    sx (32*(c:Int)) a.c ≠ up17 q := by
  obtain ⟨hay0,hay1,hax,-,-⟩ := station_bounds p b v a ha
  intro he
  have hx := congrArg (fun z : Pt => z.1) he
  have hy := congrArg (fun z : Pt => z.2.1) he
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q
    simp [sx,up17,headCell,sh] at hx hy
    have hhigh : 16 ≤ a.c.2.1 := by omega
    have hax5 := hax hhigh
    omega
  · obtain ⟨t,ht,rfl⟩ := ht
    have hty : 2 ≤ t.2.1 := (show ∀ x ∈ tailC, 2 ≤ x.2.1 from by decide) t ht
    have htx := (R5OutBtermLiftJ.tail_geom).2.1 t ht
    simp [sx,up17,sh] at hx hy
    have hhigh : 16 ≤ a.c.2.1 := by omega
    have hax5 := hax hhigh
    omega
  · obtain ⟨t,ht,rfl⟩ := hf
    have hty := (seg_y .first t ht).1
    simp [sx,up17,sh] at hy
    omega
  · obtain ⟨j,hj0,hjL,t,ht,rfl⟩ := hm
    have hty := (seg_y .middle t ht).1
    simp [sx,up17,sh] at hy
    omega
  · obtain ⟨t,ht,rfl⟩ := hh
    have hty := (head_box t ht).2.2.1
    simp [sx,up17,sh] at hy
    omega

/-- Exact source projection, retaining the reset-tail head and excluding
its prospective next LU. No parity, spelling or key is changed. -/
theorem travel_route_cells (w : WordVersion) (p : Parity) (mode : TravelTrvR5Key.Mode)
    (key : TravelTrvR5Key.Key)
    (live : TravelTrvR5Control.finalKey (Engine.finalState (.travel mode) w.bits) = some (.live key))
    (turn : Fin 4) :
    ((SourcePiece.travelRoute w p mode key live).moves turn).map
      (fun a => R5Lift1J.P3 a.1) = trvCells (w.bits.length-1) := by
  have h := congrArg (List.map R5Lift1J.P3)
    (R5StarTravelConsistent.route_positions w p mode key live turn)
  simp only [List.map_cons,List.map_map,Function.comp_def] at h
  change ((SourcePiece.travelRoute w p mode key live).moves turn).map
    (fun a => R5Lift1J.P3 a.1) = headCell (w.bits.length-1) ::
      (R5OutBtermLiftJ.bodyM (w.bits.length-1)).map (fun a => R5Lift1J.P3 a.1) at h
  rw [R5StarOutLiftConsistent.BtermStations.bodyM_positions] at h
  exact h


/-- Membership retains the exact column's read/written bits or the exact
emitted return geometry. It does not adjoin a prospective LU. -/
private theorem travel_move_geometry (w : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (turn : Fin 4) (a : R5StarOutgoingSource.StringMove)
    (ha : a ∈ (R5StarArmPasses.travelPieces w p mode).flatMap (fun P => P.moves turn)) :
    (∃ (c : Fin w.bits.length) (e : Ent),
      e ∈ R5TravelJ.entsT p w.bits[c.val]
        (TravelTrvR5Control.written (Engine.stateAt (.travel mode) w.bits c.val) w.bits[c.val]) ∧
      R5Lift1J.P3 a.1 = sx (32*(c.val:Int)) e.c) ∨
    R5Lift1J.P3 a.1 ∈ trvCells (w.bits.length-1) := by
  classical
  obtain ⟨P,hP,haP⟩ := List.mem_flatMap.mp ha
  simp only [R5StarArmPasses.travelPieces,List.mem_append,List.mem_map] at hP
  rcases hP with ⟨c,-,rfl⟩ | hP
  · have hpos := List.mem_map_of_mem (f := Prod.fst) haP
    rw [R5StarTravelConsistent.station_positions] at hpos
    obtain ⟨e,he,hea⟩ := List.mem_map.mp hpos
    left
    refine ⟨c,e,he,?_⟩
    rw [←hea]
    rfl
  · by_cases hex : ∃ key, TravelTrvR5Control.finalKey (Engine.finalState (.travel mode) w.bits) =
        some (.live key)
    · rw [dif_pos hex] at hP
      have hpiece := List.mem_singleton.mp hP
      subst P
      right
      rw [←travel_route_cells w p mode hex.choose hex.choose_spec turn]
      exact List.mem_map_of_mem haP
    · rw [dif_neg hex] at hP
      cases hP

/-- All four local source combinations for the actual written next word.
Only the SS branch needs output-bit coupling; RS/RR use the strict width
bound and exact emitted body. This is before native-frame placement. -/
theorem travel_written_next_local_ne (w : WordVersion) (p : Parity)
    (mode mode' : TravelTrvR5Key.Mode) (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (a b : R5StarOutgoingSource.StringMove)
    (ha : a ∈ (R5StarArmPasses.travelPieces w p mode).flatMap (fun P => P.moves turn))
    (hb : b ∈ (R5StarArmPasses.travelPieces (w.write (Engine.output (.travel mode) w.bits))
      p.flip mode').flatMap (fun P => P.moves turn)) :
    a.1 ≠ Tile.Checker.TreeStock.pos 0 17 0 + b.1 := by
  intro he
  have hpt : R5Lift1J.P3 a.1 = up17 (R5Lift1J.P3 b.1) := by
    have h := congrArg R5Lift1J.P3 he
    simpa [R5Lift1J.P3,Tile.Checker.TreeStock.pos,Pi.add_apply,up17] using h
  rcases travel_move_geometry w p mode turn a ha with ⟨c,x,hx,hax⟩ | haR
  · rcases travel_move_geometry (w.write (Engine.output (.travel mode) w.bits)) p.flip mode' turn b hb
      with ⟨d,z,hz,hbz⟩ | hbR
    · have hcouple : c.val = d.val →
          (w.write (Engine.output (.travel mode) w.bits)).bits[d.val] =
            TravelTrvR5Control.written (Engine.stateAt (.travel mode) w.bits c.val) w.bits[c.val] := by
        intro hcd
        simpa only [WordVersion.write,←hcd] using travel_output_get w.bits mode c.val c.isLt
      rw [hax,hbz] at hpt
      exact station_pair_positions_ne p _ _ _ _ x z hx hz c.val d.val hcouple hpt
    · have hbR' : R5Lift1J.P3 b.1 ∈ trvCells (w.bits.length-1) := by
        simpa only [WordVersion.write,R5StarDelayGeneration.output_length] using hbR
      rw [hax] at hpt
      exact travel_SR w.bits.length hL p _ _ c.val c.isLt x hx _ hbR' hpt
  · rcases travel_move_geometry (w.write (Engine.output (.travel mode) w.bits)) p.flip mode' turn b hb
      with ⟨d,z,hz,hbz⟩ | hbR
    · have hd : d.val < w.bits.length := by
        simpa only [WordVersion.write,R5StarDelayGeneration.output_length] using d.isLt
      rw [hbz] at hpt
      exact travel_RS w.bits.length hL p.flip _ _ d.val hd z hz _ haR hpt
    · have hbR' : R5Lift1J.P3 b.1 ∈ trvCells (w.bits.length-1) := by
        simpa only [WordVersion.write,R5StarDelayGeneration.output_length] using hbR
      exact travel_RR w.bits.length hL _ _ haR hbR' hpt

/-- The retained full-piece list gives an actual local move at a placed site. -/
private theorem pass_position_member (ctx : RunContext) (f : NativeFrame)
    (x : Position 3)
    (hx : x ∈ (((R5StarArmPasses.passPieces ctx).flatMap fun P =>
      R5StarDeliveryMoves.placed f (P.moves f.turn)).map Prod.fst)) :
    ∃ a ∈ (R5StarArmPasses.passPieces ctx).flatMap (fun P => P.moves f.turn),
      x = f.place a.1 := by
  obtain ⟨m,hm,hmx⟩ := List.mem_map.mp hx
  obtain ⟨P,hP,hmP⟩ := List.mem_flatMap.mp hm
  change m ∈ (P.moves f.turn).map (fun a => (f.place a.1,a.2)) at hmP
  obtain ⟨a,ha,ham⟩ := List.mem_map.mp hmP
  refine ⟨a,List.mem_flatMap.mpr ⟨P,hP,ha⟩,?_⟩
  exact ((congrArg Prod.fst ham).trans hmx).symm

/-- Whole original adjacent same-leg TRAVEL passes have disjoint sites.
The original At and actual passNext produce every output/parity/mode/frame
fact. No independent word, liveness, geometry or classifier is assumed. -/
theorem adjacent_sameleg_travel_positions_disjoint
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i stage : Nat}
    {ctx ctx' : RunContext} {f f' : NativeFrame}
    (hseg : R5StarOutgoingLegs.segAt bay idx = .trv stage)
    (hA : At n root bay s idx i ctx f)
    (hi : i < stageVal n (chainId bay) stage)
    (hn : R5StarArmPasses.passNext ctx f = some (.outgoing ctx' f')) :
    List.Disjoint
      (((R5StarArmPasses.passPieces ctx).flatMap fun P =>
        R5StarDeliveryMoves.placed f (P.moves f.turn)).map Prod.fst)
      (((R5StarArmPasses.passPieces ctx').flatMap fun P =>
        R5StarDeliveryMoves.placed f' (P.moves f'.turn)).map Prod.fst) := by
  obtain ⟨w,kind⟩ := ctx
  have hcl := hA.2.2.2.2
  rw [hseg] at hcl
  obtain ⟨-,-,⟨p,hkind⟩,-⟩ := hcl
  change kind = .travel p (modeAt (stageVal n (chainId bay) stage) i) at hkind
  subst kind
  obtain ⟨rfl,rfl⟩ := travel_next_eq w p _ f ctx' f' hseg hA hi hn
  have hL : 2 ≤ w.bits.length := by
    rw [hA.2.2.1]
    exact R5StarOutgoingEnvelope.two_le_L n
  apply List.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,hax⟩ := pass_position_member _ f x hx
  obtain ⟨b,hb,hbx⟩ := pass_position_member _ (f.shift (Tile.Checker.TreeStock.pos 0 17 0)) x hy
  have hp : f.place a.1 = (f.shift (Tile.Checker.TreeStock.pos 0 17 0)).place b.1 := hax.symm.trans hbx
  rw [R5StarPredSeams.frame_shift_place] at hp
  apply travel_written_next_local_ne w p _ _ f.turn hL a b ha hb
  apply QuarterTurn.rotatePosition_injective (QT.rhoPow f.turn.val)
  exact add_left_cancel hp

#check @travel_written_next_local_ne
#print axioms travel_written_next_local_ne
#check @adjacent_sameleg_travel_positions_disjoint
#print axioms adjacent_sameleg_travel_positions_disjoint
#check @travel_SR
#print axioms travel_SR
#check @travel_route_cells
#print axioms travel_route_cells
#check @travel_RS
#print axioms travel_RS
#check @travel_RR
#print axioms travel_RR


/-- Position projection of the original emitted TRAVEL pass. Metadata and
full physical tiles remain in the source list; this projection forgets neither
an emitted cell nor the distinction from the prospective LU. -/
noncomputable def TravelPos (w : WordVersion) (p : Parity) (mode : TravelTrvR5Key.Mode) (turn : Fin 4) :
    List (Position 3) :=
  ((R5StarArmPasses.travelPieces w p mode).flatMap fun P => P.moves turn).map Prod.fst

/-- Only the bits determine the TRAVEL position projection. This asserts no
word-version, source-occurrence or full-tile equality. -/
theorem travelPos_bits_congr (w w' : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (turn : Fin 4) (hbits : w.bits = w'.bits) :
    TravelPos w p mode turn = TravelPos w' p mode turn := by
  classical
  rcases w with ⟨sender,anchor,job,version,bits⟩
  rcases w' with ⟨sender',anchor',job',version',bits'⟩
  cases hbits
  simp only [TravelPos,R5StarArmPasses.travelPieces,List.flatMap_append,
    List.flatMap_map,Function.comp_def,SourcePiece.moves]
  all_goals split_ifs <;> rfl

/-- The checked four-way native geometry accepts the actual next bit list,
without strengthening that bit relation to equality of word metadata. -/
theorem travel_written_next_bits_local_ne (w w' : WordVersion) (p : Parity)
    (mode mode' : TravelTrvR5Key.Mode) (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (hbits : w'.bits = Engine.output (.travel mode) w.bits)
    (a b : R5StarOutgoingSource.StringMove)
    (ha : a ∈ (R5StarArmPasses.travelPieces w p mode).flatMap fun P => P.moves turn)
    (hb : b ∈ (R5StarArmPasses.travelPieces w' p.flip mode').flatMap fun P => P.moves turn) :
    a.1 ≠ Tile.Checker.TreeStock.pos 0 17 0 + b.1 := by
  have hpos : b.1 ∈ TravelPos w' p.flip mode' turn := List.mem_map_of_mem hb
  rw [travelPos_bits_congr w' (w.write (Engine.output (.travel mode) w.bits))
    p.flip mode' turn hbits] at hpos
  obtain ⟨b',hb',he⟩ := List.mem_map.mp hpos
  have hn := travel_written_next_local_ne w p mode mode' turn hL a b' ha hb'
  simpa only [he] using hn

#check travelPos_bits_congr
#check travel_written_next_bits_local_ne
#print axioms travelPos_bits_congr
#print axioms travel_written_next_bits_local_ne

end Tile.Section4.Round3.R5StarTravelAdjacentConsistent
