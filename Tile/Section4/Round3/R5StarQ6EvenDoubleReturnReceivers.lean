/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarQ6EvenStoreReceivers

/-!
The actual even DOUBLE has 28 cells and 27 internal edges. Its edge labels
retain the source type Fin 29, without adding the two absent odd-path edges.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralStation (wrapNative nativeStoreTile nativeReturnTile nativeLoTile
  firstGuideTile patchedGuidePiece forkTile)
open Q6StructuralEvenStation (doublePoint doublePoints doubleTile doublePiece reader native
  spellTile evenSpell family)
open Q6StructuralEvenRoute

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

abbrev height (s : State) (b : Bool) : Int := sourceStoreY (step s b).1

def prev (y : Int) (i : Fin 28) : Pt :=
  if i.val=0 then (2,y,0) else doublePoint y ⟨i.val-1,by omega⟩
def next (y : Int) (i : Fin 28) : Pt :=
  if h : i.val+1<28 then doublePoint y ⟨i.val+1,h⟩ else (3,y,0)

def input (i : Fin 28) : Direction 3 :=
  if i.val<14 then zp else if i.val=14 then xm else zm

def output (i : Fin 28) : Direction 3 :=
  if i.val<13 then zm else if i.val=13 then xp else zp

def inputPort (s : State) (b : Bool) (i : Fin 28) : Label :=
  if i.val=0 then .doubleIn false s b else .doubleEdge false s b ⟨i.val-1,by omega⟩

def query (s : State) (b : Bool) (i : Fin 28) : Label :=
  if i.val+1<28 then .doubleEdge false s b ⟨i.val,by omega⟩ else .doubleOut false s b

def position (s : State) (b : Bool) (i : Fin 28) : Position 3 :=
  let q := doublePoint (height s b+1) i
  pos q.1 q.2.1 q.2.2

def move (s : State) (b : Bool) (i : Fin 28) : PhysicalMove 3 Label :=
  (position s b i,doubleTile s b i)
def spelledMove (s : State) (b : Bool) (i : Fin 28) : PhysicalMove 3 String :=
  (position s b i,spellTile (doubleTile s b i))
def spellMove (m : PhysicalMove 3 Label) : PhysicalMove 3 String := (m.1,spellTile m.2)
def nextMove (s : State) (b : Bool) (i : Fin 28) : PhysicalMove 3 Label :=
  if h : i.val+1<28 then move s b ⟨i.val+1,h⟩
  else R5StarQ6EvenStoreReceivers.NativeGeometry.returnFirst s b

/-- Closed form of the two original fourteen-cell geometric runs. -/
theorem point_eq (y : Int) (i : Fin 28) :
    doublePoint y i = if i.val<14 then (2,y,-(i.val:Int)-1) else (3,y,(i.val:Int)-28) := by
  let low : List Pt := (List.range 14).map (fun k => (2,y,-((k+1:Nat):Int)))
  let high : List Pt := (List.range 14).map (fun k => (3,y,-((14-k:Nat):Int)))
  have hlow : low.length=14 := by simp [low]
  have hhigh : high.length=14 := by simp [high]
  have hb : i.val<(low++high).length := by
    simpa only [List.length_append,hlow,hhigh] using i.isLt
  change (low++high)[i.val]'hb = _
  by_cases hi : i.val<14
  · simp only [hi,if_true]
    rw [List.getElem_append_left (by omega)]
    simp only [low,List.getElem_map,List.getElem_range]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · dsimp only
        omega
  · simp only [hi,if_false]
    rw [List.getElem_append_right (by omega)]
    simp only [high,hlow,List.getElem_map,List.getElem_range]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · have hib := i.isLt
        dsimp only
        omega

theorem position_eq (s : State) (b : Bool) (i : Fin 28) :
    position s b i = if i.val<14 then pos 2 (height s b+1) (-(i.val:Int)-1)
      else pos 3 (height s b+1) ((i.val:Int)-28) := by
  unfold position
  rw [point_eq]
  split_ifs <;> rfl

theorem toward_prev (y : Int) (i : Fin 28) :
    toward (doublePoint y i) (prev y i)=input i := by
  by_cases h0 : i.val=0
  · have he : i=0 := Fin.ext h0
    subst i
    simp [prev,point_eq,input,toward] <;> omega
  by_cases hl : i.val<14
  · have hp : i.val-1<14 := by omega
    have hc : ((i.val-1:Nat):Int)=(i.val:Int)-1 := by omega
    simp only [prev,h0,if_false,point_eq,hl,hp,if_true,input]
    simp only [toward]
    split_ifs <;> first | rfl | omega
  by_cases he : i.val=14
  · have he' : i=14 := Fin.ext he
    subst i
    simp [prev,point_eq,input,toward] <;> omega
  · have hp : ¬i.val-1<14 := by omega
    have hc : ((i.val-1:Nat):Int)=(i.val:Int)-1 := by omega
    simp only [prev,h0,if_false,point_eq,hl,hp,input,he]
    simp only [toward]
    split_ifs <;> first | rfl | omega

theorem toward_next (y : Int) (i : Fin 28) :
    toward (doublePoint y i) (next y i)=output i := by
  by_cases hl : i.val<13
  · have hn : i.val+1<28 := by omega
    have h0 : i.val<14 := by omega
    have h1 : i.val+1<14 := by omega
    simp only [next,hn,↓reduceDIte,point_eq,h0,h1,if_true,output,hl]
    simp only [toward]
    split_ifs <;> first | rfl | omega
  by_cases he : i.val=13
  · have he' : i=13 := Fin.ext he
    subst i
    simp [next,point_eq,output,toward] <;> omega
  by_cases hn : i.val+1<28
  · have h0 : ¬i.val<14 := by omega
    have h1 : ¬i.val+1<14 := by omega
    simp only [next,hn,↓reduceDIte,point_eq,h0,h1,if_false,output,hl,he]
    simp only [toward]
    split_ifs <;> first | rfl | omega
  · have he' : i=27 := Fin.ext (by have hb := i.isLt; omega)
    subst i
    simp [next,point_eq,output,toward] <;> omega

theorem input_ne_output (i : Fin 28) : input i ≠ output i := by
  unfold input output
  split_ifs <;> simp_all [xp,xm,zp,zm] <;> omega

theorem tile_eq (s : State) (b : Bool) (i : Fin 28) :
    doubleTile s b i=tile2 (input i) (inputPort s b i) (output i) (query s b i) := by
  funext d
  change (if d=toward (doublePoint (height s b+1) i) (prev (height s b+1) i)
    then some (inputPort s b i)
    else if d=toward (doublePoint (height s b+1) i) (next (height s b+1) i)
      then some (query s b i) else none)=_
  rw [toward_prev,toward_next]
  rfl

theorem input_face (s : State) (b : Bool) (i : Fin 28) :
    doubleTile s b i (input i)=some (inputPort s b i) := by rw [tile_eq]; simp [tile2]
theorem output_face (s : State) (b : Bool) (i : Fin 28) :
    doubleTile s b i (output i)=some (query s b i) := by
  rw [tile_eq]
  simp [tile2,Ne.symm (input_ne_output i)]
theorem tile_support (s : State) (b : Bool) (i : Fin 28) (d : Direction 3)
    (h : doubleTile s b i d ≠ none) : d=input i ∨ d=output i := by
  rw [tile_eq] at h
  unfold tile2 at h
  split_ifs at h with hi ho
  · exact Or.inl hi
  · exact Or.inr ho
  · exact (h rfl).elim

/-- The internal label preserves its Fin 29 source type; only indices 0..26 occur. -/
theorem query_internal (s : State) (b : Bool) (i : Fin 28) (hi : i.val<27) :
    query s b i=.doubleEdge false s b ⟨i.val,by omega⟩ := by
  simp [query,show i.val+1<28 by omega]
theorem query_last (s : State) (b : Bool) : query s b 27=.doubleOut false s b := rfl

theorem internal_input (s : State) (b : Bool) (i : Fin 28) (hi : i.val<27) :
    doubleTile s b ⟨i.val+1,by omega⟩ (output i).opposite=some (query s b i) := by
  have hdir : (output i).opposite=input ⟨i.val+1,by omega⟩ := by
    unfold output input
    split_ifs <;> simp_all [xp,xm,zp,zm,Direction.opposite,AxisSign.opposite] <;> omega
  rw [hdir,input_face,query_internal s b i hi]
  simp [inputPort]

theorem geometry (s : State) (b : Bool) (i : Fin 28) :
    nbr (position s b i) (output i)=(nextMove s b i).1 := by
  have hb := i.isLt
  unfold nextMove
  split_ifs with hn
  · simp only [move,position_eq,output]
    split_ifs <;>
      (ext axis; fin_cases axis <;>
       simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
         xp,xm,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)
  · rw [R5StarQ6EvenStoreReceivers.NativeGeometry.returnFirst_position]
    simp only [position_eq,output]
    split_ifs <;>
      (ext axis; fin_cases axis <;>
       simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
         xp,xm,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)

/-- Exact preservation of original source list and ordering. -/
theorem piece_source (s : State) (b : Bool) :
    doublePiece s b=(List.finRange 28).map (move s b) := rfl

theorem segment_source (s : State) (b : Bool) (ht : hasTail s=true) :
    seg s b .double=(List.finRange 28).map (spelledMove s b) := by
  simp only [seg,ht,if_true,spellMoves,piece_source,List.map_map]
  rfl

theorem segment_length (s : State) (b : Bool) (ht : hasTail s=true) :
    (seg s b .double).length=28 := by rw [segment_source s b ht]; simp

theorem source_spec (s : State) (b : Bool) (ht : hasTail s=true) (i : Fin 28) :
    cell s b (segStart s b .double+i.val)=spelledMove s b i := by
  have hb : i.val<(seg s b .double).length := by
    simpa only [segment_length s b ht] using i.isLt
  rw [cell_seg s b .double i.val hb]
  simpa [segment_source s b ht] using
    (rfl : spelledMove s b i=spelledMove s b i)

theorem after_prefix (s : State) (b : Bool) :
    ∃ rest, after s b .double=
      spellMove (R5StarQ6EvenStoreReceivers.NativeGeometry.returnFirst s b)::rest := by
  obtain ⟨rest,he⟩ := R5StarQ6EvenStoreReceivers.NativeGeometry.return_prefix s b
  simp only [after,seg,spellMoves,he,List.map_cons,List.cons_append]
  exact ⟨_,rfl⟩

theorem cell_exit (s : State) (b : Bool) (ht : hasTail s=true) :
    cell s b (segStart s b .double+28)=
      spellMove (R5StarQ6EvenStoreReceivers.NativeGeometry.returnFirst s b) := by
  obtain ⟨rest,he⟩ := after_prefix s b
  unfold cell
  rw [route_split s b .double,he,List.getD_eq_getElem?_getD,List.append_assoc,
    List.getElem?_append_right (by unfold segStart; omega)]
  rw [show segStart s b .double+28-(before s b .double).length=28 by
    unfold segStart; omega]
  rw [
    List.getElem?_append_right (by rw [segment_length s b ht]),
    segment_length s b ht,Nat.sub_self,List.getElem?_cons_zero]
  rfl

theorem cell_next (s : State) (b : Bool) (ht : hasTail s=true) (i : Fin 28) :
    cell s b (segStart s b .double+i.val+1)=spellMove (nextMove s b i) := by
  by_cases hi : i.val+1<28
  · rw [show segStart s b .double+i.val+1=segStart s b .double+(i.val+1) by omega,
      source_spec s b ht ⟨i.val+1,hi⟩]
    simp only [nextMove,hi,↓reduceDIte,spellMove,move,spelledMove]
  · have he : i.val=27 := by have hb := i.isLt; omega
    rw [show segStart s b .double+i.val+1=segStart s b .double+28 by omega,cell_exit s b ht]
    simp only [nextMove,hi,↓reduceDIte]

theorem source_outDir (s : State) (b : Bool) (ht : hasTail s=true) (i : Fin 28) :
    outDir s b (segStart s b .double+i.val)=output i := by
  apply outDir_eq
  rw [source_spec s b ht i,cell_next s b ht i]
  exact geometry s b i

theorem start_index (s : State) (b : Bool) :
    segStart s b .double=8+(R5StarQ6EvenStoreReceivers.NativeGeometry.count s b+9) := by
  simp only [segStart,before,List.length_append]
  rw [show (seg s b .reader).length=8 from Q6StructuralEvenStoreStart.store_start_index s b,
    R5StarQ6EvenStoreReceivers.NativeGeometry.store_length]

theorem source_inDir (s : State) (b : Bool) (ht : hasTail s=true) (i : Fin 28) :
    inDir s b (segStart s b .double+i.val)=input i := by
  by_cases h0 : i.val=0
  · have he : i=0 := Fin.ext h0
    subst i
    simp only [start_index,Fin.val_zero]
    have hindex : 8+(R5StarQ6EvenStoreReceivers.NativeGeometry.count s b+9)+0=
        (8+R5StarQ6EvenStoreReceivers.NativeGeometry.ordinal s b
          R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole.last)+1 := by
      simp only [R5StarQ6EvenStoreReceivers.NativeGeometry.ordinal]; omega
    rw [hindex]
    change (outDir s b (8+R5StarQ6EvenStoreReceivers.NativeGeometry.ordinal s b
      R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole.last)).opposite=input 0
    rw [R5StarQ6EvenStoreReceivers.NativeGeometry.role_outDir s b .last trivial]
    simp [R5StarQ6EvenStoreReceivers.NativeGeometry.output,ht,input,zm,zp,
      Direction.opposite,AxisSign.opposite]
  · have hp : i.val-1<28 := by have hb := i.isLt; omega
    have hindex : segStart s b .double+i.val=(segStart s b .double+(i.val-1))+1 := by omega
    rw [hindex]
    change (outDir s b (segStart s b .double+(i.val-1))).opposite=input i
    rw [source_outDir s b ht ⟨i.val-1,hp⟩]
    unfold output input
    split_ifs <;> simp_all [xp,xm,zp,zm,Direction.opposite,AxisSign.opposite] <;> omega

theorem source_support (s : State) (b : Bool) (ht : hasTail s=true) (i : Fin 28) :
    Support s b (segStart s b .double+i.val) := by
  intro d hd
  rw [source_spec s b ht i] at hd
  have htyped : doubleTile s b i d≠none := (spellTile_blank _ _).not.mp hd
  rcases tile_support s b i d htyped with hi | ho
  · exact Or.inl (hi.trans (source_inDir s b ht i).symm)
  · exact Or.inr (Or.inl (ho.trans (source_outDir s b ht i).symm))

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble

#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.point_eq
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.position_eq
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.toward_prev
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.toward_next
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.input_ne_output
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.tile_eq
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.input_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.output_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.tile_support
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.query_internal
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.query_last
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.internal_input
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.geometry
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.piece_source
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.segment_source
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.segment_length
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.source_spec
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.after_prefix
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.cell_exit
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.cell_next
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.source_outDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.start_index
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.source_inDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.source_support


/-!
# Original even DOUBLE and RETURN receivers: CP02 candidate

TASK_ID: TILE_ORIENTATION_Q6E_DOUBLERET_20261019; REVISION_ID: r1; CP02.
Pinned source: xiangyazi24/tile@fcec5af0000dd99161a49e562bf138f7b8282f9d.
Source-only candidate. CP01 native CHECK failed; this revision has not yet
received a complete native CHECK or kernel/axiom acceptance receipt.

The unchanged original DOUBLE and RETURN lists, native patches and repaired
whole-star stock are retained. Final contracts quantify over each actual
original segment ordinal, every state/read bit, and every frozen frame.
Chronological RETURN adjacency is derived by structural finRange/flatMap
induction; designated inputs are derived from the preceding original cell.

Concrete whole-star receiver and positive-contact proofs are drafted from
source in this candidate, without new public proof premises.
The declaration inventory is not a validated theorem count.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralStation (wrapNative nativeStoreTile nativeReturnTile nativeLoTile
  firstGuideTile patchedGuidePiece forkTile)
open Q6StructuralEvenStation (doublePoint doublePoints doubleTile doublePiece reader native
  spellTile evenSpell family)
open Q6StructuralEvenRoute

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

/-- Projection of the unwrapped source constructor, not a spelling decoder. -/
def edgeKey : Label → Option (Bool × State × Bool × Fin 29)
  | .doubleEdge p s b i => some (p,s,b,i)
  | _ => none

def NoDouble (t : PhysicalTile 3 Label) : Prop := ∀ d,(t d).bind edgeKey=none

theorem noDouble_contra (s : State) (b : Bool) (i : Fin 29)
    (t : PhysicalTile 3 Label) (d : Direction 3) (hn : NoDouble t)
    (hf : t d=some (.doubleEdge false s b i)) : False := by
  have h := hn d
  rw [hf] at h
  simp [edgeKey] at h

theorem wrap_noDouble (s : State) (t : PhysicalTile 3 Label) (hn : NoDouble t) :
    NoDouble (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases he : t d <;> simp [he,edgeKey]
  · exact hn d

private theorem raw_reader_noDouble (s : State) (b : Bool) (r : Role) :
    NoDouble (rawTile false s b r) := by
  intro d
  cases r <;> simp only [rawTile]
  all_goals try split_ifs
  all_goals rfl

theorem reader_noDouble (s : State) (b : Bool) (r : Role) : NoDouble (reader s b r) := by
  have down (v : Option Label) : (v.map Label.downDown).bind edgeKey=none := by
    cases v <;> rfl
  intro d
  unfold Q6StructuralEvenStation.reader
  split_ifs
  · exact raw_reader_noDouble s b r d
  · unfold readerTile
    split_ifs
    · rfl
    · rfl
    · exact down _
    · exact raw_reader_noDouble s b r d

private theorem store_input_noDouble (s : State) (b : Bool)
    (r : R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole) :
    edgeKey (R5StarQ6EvenStoreReceivers.NativeGeometry.inputPort s b r)=none := by
  cases r <;>
    simp only [R5StarQ6EvenStoreReceivers.NativeGeometry.inputPort,
      R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped]
  all_goals split_ifs <;> rfl

private theorem store_query_noDouble (s : State) (b : Bool)
    (r : R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole) :
    edgeKey (R5StarQ6EvenStoreReceivers.NativeGeometry.query s b r)=none := by
  cases r <;>
    simp only [R5StarQ6EvenStoreReceivers.NativeGeometry.query,
      R5StarQ6EvenStoreReceivers.NativeGeometry.inputPort,
      R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped]
  all_goals split_ifs <;> rfl

theorem store_noDouble (s : State) (b : Bool)
    (r : R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole) :
    NoDouble (R5StarQ6EvenStoreReceivers.NativeGeometry.tile s b r) := by
  intro d
  unfold R5StarQ6EvenStoreReceivers.NativeGeometry.tile tile2
  split_ifs
  · exact store_input_noDouble s b r
  · exact store_query_noDouble s b r
  · rfl

theorem nativeReturn_noDouble (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hn : NoDouble t) :
    NoDouble (nativeReturnTile false s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noDouble s t hn d

theorem return_source_noDouble (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ shiftedReturnPiece false s b) :
    NoDouble (nativeReturnTile false s b q t) := by
  apply nativeReturn_noDouble
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hm
  dsimp only at he
  have hn : NoDouble (shiftedReturnTile false s b i) := by
    intro d
    unfold shiftedReturnTile returnTile
    split_ifs <;> rfl
  split_ifs at he <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  · rcases he with he | he
    · cases he; exact hn
    · cases he
      intro d
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases he; exact hn

theorem nativeLo_noDouble (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hn : NoDouble t) : NoDouble (nativeLoTile false s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noDouble s t hn d

theorem lo_source_noDouble (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ shiftedLoTail false s b) :
    NoDouble (nativeLoTile false s b q t) := by
  apply nativeLo_noDouble
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,List.map_cons,
    List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    intro d <;> simp only [tile2] <;> split_ifs <;> rfl

theorem marker_noDouble (s : State) (i : Fin 90) :
    NoDouble (Q6StructuralTail.markerTile false s i) := by
  intro d
  unfold Q6StructuralTail.markerTile Q6StructuralTail.markerIncoming Q6StructuralTail.markerOutgoing
  split_ifs <;> rfl

theorem guide_noDouble (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoDouble (firstGuideTile false s b q (Q6StructuralGuide.guideTile false (step s b).2 i)) := by
  intro d
  unfold firstGuideTile Q6StructuralGuide.guideTile
  split_ifs <;> rfl

theorem fork_noDouble (s : State) (b : Bool) : NoDouble (forkTile false s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

/-- An edge occurrence comes from the actual even DOUBLE source component.
Every other native component is excluded after its original patch. -/
theorem native_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ native s b) :
    (∃ i : Fin 28,t=doubleTile s b i) ∨ NoDouble t := by
  simp only [Q6StructuralEvenStation.native,List.mem_append,or_assoc] at hm
  rcases hm with hr | hs | hd | ht | hl
  · right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_noDouble s b r
  · right
    obtain ⟨r,hr,rfl⟩ := R5StarQ6EvenStoreReceivers.NativeFibre.store_source_cases s b q t hs
    exact store_noDouble s b r
  · left
    split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      exact ⟨i,(congrArg Prod.snd he).symm⟩
    · simp at hd
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    exact return_source_noDouble s b q0 t0 hm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hl
    cases he
    exact lo_source_noDouble s b q0 t0 hm

/-- Symbolic inversion retains the original state, read bit, and source ordinal.
No source tile or state product is enumerated. -/
theorem edge_occurrence (s s' : State) (b b' : Bool)
    (i : Fin 29) (j : Fin 28) (d : Direction 3)
    (hf : doubleTile s' b' j d=some (.doubleEdge false s b i)) :
    s'=s ∧ b'=b ∧ ((j.val=i.val+1 ∧ d=input j) ∨ (j.val=i.val ∧ d=output j)) := by
  rw [tile_eq] at hf
  by_cases hin : d=input j
  · simp only [tile2,hin,if_true] at hf
    by_cases hz : j.val=0
    · simp [inputPort,hz] at hf
    · simp only [inputPort,hz,if_false,Option.some.injEq,Label.doubleEdge.injEq,true_and] at hf
      obtain ⟨hs,hb,hi⟩ := hf
      have hv := congrArg Fin.val hi
      exact ⟨hs,hb,Or.inl ⟨by simp only at hv; omega,hin⟩⟩
  · by_cases hout : d=output j
    · simp only [tile2,if_neg hin] at hf
      simp only [if_pos hout] at hf
      by_cases hz : j.val+1<28
      · simp only [query,hz,if_true,Option.some.injEq,Label.doubleEdge.injEq,true_and] at hf
        obtain ⟨hs,hb,hi⟩ := hf
        have hv := congrArg Fin.val hi
        exact ⟨hs,hb,Or.inr ⟨hv,hout⟩⟩
      · simp [query,hz] at hf
    · simp [tile2,hin,hout] at hf

/-- The two unused inhabitants 27 and 28 of the label's Fin 29 type
cannot occur on any original even DOUBLE tile. -/
theorem typed_edge_bound (s s' : State) (b b' : Bool)
    (i : Fin 29) (j : Fin 28) (d : Direction 3)
    (hf : doubleTile s' b' j d=some (.doubleEdge false s b i)) : i.val<27 := by
  have hjb := j.isLt
  rw [tile_eq] at hf
  by_cases hin : d=input j
  · simp only [tile2,hin,if_true] at hf
    by_cases hz : j.val=0
    · simp [inputPort,hz] at hf
    · simp only [inputPort,hz,if_false,Option.some.injEq,Label.doubleEdge.injEq,true_and] at hf
      obtain ⟨hs,hb,hi⟩ := hf
      have hv := congrArg Fin.val hi
      simp only at hv
      omega
  · by_cases hout : d=output j
    · simp only [tile2,if_neg hin] at hf
      simp only [if_pos hout] at hf
      by_cases hz : j.val+1<28
      · simp only [query,hz,if_true,Option.some.injEq,Label.doubleEdge.injEq,true_and] at hf
        obtain ⟨hs,hb,hi⟩ := hf
        have hv := congrArg Fin.val hi
        simp only at hv
        omega
      · simp [query,hz] at hf
    · simp [tile2,hin,hout] at hf

theorem typed_internal_receiver (s s' : State) (b b' : Bool)
    (i : Fin 28) (hi : i.val<27) (j : Fin 28)
    (hf : doubleTile s' b' j (output i).opposite=some (query s b i)) :
    doubleTile s' b' j=doubleTile s b ⟨i.val+1,by omega⟩ := by
  rw [query_internal s b i hi] at hf
  obtain ⟨hs,hb,hj⟩ := edge_occurrence s s' b b' ⟨i.val,by omega⟩ j _ hf
  subst s'; subst b'
  rcases hj with ⟨hv,hd⟩ | ⟨hv,hd⟩
  · have he : j=(⟨i.val+1,by omega⟩ : Fin 28) := Fin.ext hv
    rw [he]
  · have he : j=i := Fin.ext hv
    rw [he] at hd
    exact False.elim (Direction.opposite_ne_self _ hd)

theorem detour_no_edge (s : State) (b : Bool) (i : Fin 29)
    (j : Fin Q6StructuralEvenStation.detour.length) (d : Direction 3) :
    Q6StructuralEvenStation.detourTile j d≠some (evenSpell (.doubleEdge false s b i)) := by
  intro hf
  rcases detour_face j d _ hf with he | he | ⟨n,he⟩
  · exact labelSpell_ne_backwriteIn (.doubleEdge false s b i) he
  · exact labelSpell_ne_backwriteResume (.doubleEdge false s b i) he
  · change Q6StructuralSpelling.labelSpell (.doubleEdge false s b i)=_ at he
    rw [Q6StructuralEvenStoreStart.evenEdge_spell] at he
    have hc := congrArg String.toList he
    rw [OwnedSpellInjChars.labelSpell_eq,String.toList_ofList,String.toList_ofList] at hc
    have hk := congrArg OwnedSpellInj.labelKey hc
    rw [OwnedSpellInj.labelKey_eq,Q6StructuralEvenStoreStart.evenEdge_key] at hk
    simp [OwnedSpellInj.labelIdx] at hk

theorem station_internal_receiver (s s' : State) (b b' : Bool)
    (i : Fin 28) (hi : i.val<27) (m : PhysicalMove 3 String)
    (hm : m ∈ Q6StructuralEvenStation.stationPiece s' b')
    (hf : m.2 (output i).opposite=some (evenSpell (query s b i))) :
    m.2=spellTile (doubleTile s b ⟨i.val+1,by omega⟩) := by
  have hq := query_internal s b i hi
  simp only [Q6StructuralEvenStation.stationPiece,List.mem_append,or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hn | hmark
    · rcases native_source_cases s' b' q t hn with ⟨j,rfl⟩ | hn
      · exact congrArg spellTile (typed_internal_receiver s s' b b' i hi j typed)
      · rw [hq] at typed
        exact (noDouble_contra s b _ t _ hn typed).elim
    · split_ifs at hmark
      · obtain ⟨j,hj,he⟩ := List.mem_map.mp hmark
        cases he
        rw [hq] at typed
        exact (noDouble_contra s b _ _ _ (marker_noDouble (step s' b').2 j) typed).elim
      · simp at hmark
  · split_ifs at hd
    · obtain ⟨j,hj,he⟩ := List.mem_map.mp hd
      cases he
      rw [hq] at hf
      exact (detour_no_edge s b _ j _ hf).elim
    · simp at hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rw [hq] at typed
    rcases List.mem_append.mp hm with hg | hfork
    · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨j,hj,he0⟩ := List.mem_map.mp hm
      cases he0; cases he
      exact (noDouble_contra s b _ _ _ (guide_noDouble s' b' _ j) typed).elim
    · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
      dsimp only at he
      rw [he] at typed
      exact (noDouble_contra s b _ _ _ (fork_noDouble s' b') typed).elim

/-- Whole even station family receiver for every real internal DOUBLE edge. -/
theorem family_internal_receiver (s : State) (b : Bool)
    (i : Fin 28) (hi : i.val<27) (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t (output i).opposite=some (evenSpell (query s b i))) :
    t=spellTile (doubleTile s b ⟨i.val+1,by omega⟩) := by
  obtain ⟨s',b',j,hj,rfl⟩ := (mem_family_iff t).mp ht
  exact station_internal_receiver s s' b b' i hi _ (List.getElem_mem hj) hf

theorem source_mem (s : State) (b : Bool) (ht : hasTail s=true) (i : Fin 28) :
    spellTile (doubleTile s b i) ∈ family.stock := by
  have hm := cell_mem s b (segStart s b .double+i.val)
    (segStart_le s b .double i.val (by rw [segment_length s b ht]; exact i.isLt))
  rw [source_spec s b ht i] at hm
  exact hm

theorem internal_OutFibre (s : State) (b : Bool) (ht : hasTail s=true)
    (i : Fin 28) (hi : i.val<27) : OutFibre s b (segStart s b .double+i.val) := by
  unfold OutFibre
  rw [source_outDir s b ht i,source_spec s b ht i,cell_next s b ht i]
  change spellTile (doubleTile s b i) (output i)≠none ∧
    ∀ x ∈ family.stock,
      (x (output i).opposite=spellTile (doubleTile s b i) (output i) ↔
        x=spellTile (nextMove s b i).2)
  rw [spellTile_face,output_face,Option.map_some]
  have hn : i.val+1<28 := by omega
  simp only [nextMove,hn,↓reduceDIte,move]
  constructor
  · intro h; cases h
  · intro x hx
    constructor
    · exact family_internal_receiver s b i hi x hx
    · rintro rfl
      exact (spell_face_iff _ _ _).mpr (internal_input s b i hi)

/-- Every internal original ordinal, with the source's actual input and output. -/
theorem internal_stepOK (s : State) (b : Bool) (ht : hasTail s=true)
    (i : Fin 28) (hi : i.val<27) : StepOK s b (segStart s b .double+i.val) := by
  refine ⟨?_,internal_OutFibre s b ht i hi,source_support s b ht i⟩
  unfold Q6StructuralEvenRoute.Adjacent
  rw [source_outDir s b ht i,source_spec s b ht i,cell_next s b ht i]
  exact geometry s b i

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble


/-!
Source-only even RETURN foundations, pinned to
fcec5af0000dd99161a49e562bf138f7b8282f9d.
This text has not been compiled. It preserves the original source list.
-/
namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift Q6StructuralStation
open Q6StructuralEvenStation (spellTile evenSpell)
open Q6StructuralEvenRoute
open R5StarQ6EvenStoreReceivers.NativeGeometry (height wrapped)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

/-- The actual source after its first RETURN point.  This decomposition is
structural: the long descending section remains a range map. -/
def tailPoints (w : Bool) : List Pt :=
  (if w then [(3,17,0),(3,18,0)] else []) ++
  [(3,18,1),(3,18,2),(3,18,3)] ++
  (List.range 17).map (fun k => (3,17-(k : Int),3)) ++
  [(3,1,2),(3,1,1),(3,1,0),(4,1,0)]

theorem returnPoints_cons (w : Bool) :
    returnPoints false w = (3,sourceStoreY w,0) :: tailPoints w := by
  cases w <;> simp [returnPoints,evenReturnPoints,tailPoints]

/-- No point after the source head is translated to the native return site. -/
theorem tail_not_start (w : Bool) (p : Pt) (hp : p ∈ tailPoints w) :
    northShift (sourceStoreY w) (pos p.1 p.2.1 p.2.2) ≠
      pos 3 (sourceStoreY w+1) 0 := by
  intro he
  have hx := congrArg (fun q : Position 3 => q 0) he
  have hy := congrArg (fun q : Position 3 => q 1) he
  have hz := congrArg (fun q : Position 3 => q 2) he
  simp only [tailPoints,List.mem_append,or_assoc] at hp
  rcases hp with hr | ht | hd | hb
  · cases w with
    | false => simp at hr
    | true =>
      simp only [if_true,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;>
        norm_num [sourceStoreY,northShift,pos] at hy
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num [northShift,pos] at hz
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    norm_num [northShift,pos] at hz
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · norm_num [northShift,pos] at hz
    · norm_num [northShift,pos] at hz
    · cases w <;> norm_num [sourceStoreY,northShift,pos] at hy
    · norm_num [northShift,pos] at hx

/-- Only source index zero can occupy the native return entrance. -/
theorem return_first_index (w : Bool) (i : Fin (returnPoints false w).length)
    (hq : northShift (sourceStoreY w)
      (pos (returnPoint false w i).1 (returnPoint false w i).2.1
        (returnPoint false w i).2.2) = pos 3 (sourceStoreY w+1) 0) :
    i.val=0 := by
  rcases i with ⟨i,hi⟩
  cases i with
  | zero => rfl
  | succ n =>
    have hn : n < (tailPoints w).length := by
      simpa only [returnPoints_cons,List.length_cons,Nat.succ_lt_succ_iff] using hi
    have he : returnPoint false w ⟨n+1,hi⟩ = (tailPoints w)[n] := by
      simp only [returnPoint,returnPoints_cons,List.getElem_cons_succ]
    rw [he] at hq
    exact (tail_not_start w _ (List.getElem_mem hn) hq).elim


/-- Original (unshifted) source indices. -/
abbrev PathIndex (s : State) (b : Bool) :=
  Fin (returnPoints false (step s b).1).length

abbrev pathMove (s : State) (b : Bool) (i : PathIndex s b) : PhysicalMove 3 Label :=
  R5StarQ6EvenStoreReceivers.NativeFibre.returnMove s b i

def bridgeMove (s : State) (b : Bool) : PhysicalMove 3 Label :=
  ((returnBridge false s b).1,
    nativeReturnTile false s b (returnBridge false s b).1 (returnBridge false s b).2)

/-- One role for every original path index; the shift inserts its existing
bridge immediately after the crossing source index. -/
inductive ReturnRole (s : State) (b : Bool) where
  | path (i : PathIndex s b)
  | bridge
  deriving DecidableEq

def roleMove (s : State) (b : Bool) : ReturnRole s b → PhysicalMove 3 Label
  | .path i => pathMove s b i
  | .bridge => bridgeMove s b

def roleBlock (s : State) (b : Bool) (i : PathIndex s b) : List (ReturnRole s b) :=
  if crossesDown false (step s b).1 i then [.path i,.bridge] else [.path i]

def roles (s : State) (b : Bool) : List (ReturnRole s b) :=
  (List.finRange (returnPoints false (step s b).1).length).flatMap (roleBlock s b)

def nativeSource (s : State) (b : Bool) : List (PhysicalMove 3 Label) :=
  (shiftedReturnPiece false s b).map fun (q,t) =>
    (q,nativeReturnTile false s b q t)

def spellMove (m : PhysicalMove 3 Label) : PhysicalMove 3 String :=
  (m.1,spellTile m.2)

private theorem map_flatMap {α β γ : Type} (xs : List α)
    (f : α → List β) (g : β → γ) :
    (xs.flatMap f).map g = xs.flatMap (fun x => (f x).map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.map_append,ih]

/-- Exact source equality, including the bridge's conditional placement. -/
theorem return_source (s : State) (b : Bool) :
    nativeSource s b = (roles s b).map (roleMove s b) := by
  unfold nativeSource shiftedReturnPiece roles
  rw [map_flatMap,map_flatMap]
  apply congrArg (fun f =>
    (List.finRange (returnPoints false (step s b).1).length).flatMap f)
  funext i
  cases hc : crossesDown false (step s b).1 i <;>
    simp only [roleBlock,hc,Bool.false_eq_true,if_true,if_false,
      List.map_cons,List.map_nil,roleMove,bridgeMove,pathMove,
      R5StarQ6EvenStoreReceivers.NativeFibre.returnMove,height]

theorem return_segment (s : State) (b : Bool) :
    seg s b .ret = (roles s b).map (fun r => spellMove (roleMove s b r)) := by
  change (nativeSource s b).map spellMove = _
  rw [return_source,List.map_map]
  rfl

theorem return_length_roles (s : State) (b : Bool) :
    (seg s b .ret).length = (roles s b).length := by
  rw [return_segment,List.length_map]

/-- Every original RETURN ordinal is identified with its exact source role.
No alternate schedule, postulated receiver, or generated stock is substituted. -/
theorem cell_ordinal (s : State) (b : Bool) (j : Nat)
    (hj : j < (seg s b .ret).length) :
    cell s b (segStart s b .ret+j) =
      spellMove (roleMove s b ((roles s b)[j]'(by
        simpa only [return_length_roles] using hj))) := by
  have hj' : j < (roles s b).length := by
    simpa only [return_length_roles] using hj
  have he : (seg s b .ret)[j]?=
      some (spellMove (roleMove s b ((roles s b)[j]'hj'))) := by
    simp only [return_segment,List.getElem?_map,
      List.getElem?_eq_getElem hj',Option.map_some]
  rw [List.getElem?_eq_getElem hj] at he
  exact (cell_seg s b .ret j hj).trans (Option.some.inj he)

theorem source_ordinal (s : State) (b : Bool) (j : Nat)
    (hj : j < (seg s b .ret).length) :
    ∃ r ∈ roles s b,
      cell s b (segStart s b .ret+j)=spellMove (roleMove s b r) := by
  have hj' : j < (roles s b).length := by
    simpa only [return_length_roles] using hj
  exact ⟨(roles s b)[j],List.getElem_mem hj',cell_ordinal s b j hj⟩

theorem path_role_mem (s : State) (b : Bool) (i : PathIndex s b) :
    ReturnRole.path i ∈ roles s b := by
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp,?_⟩
  cases hc : crossesDown false (step s b).1 i <;> simp [roleBlock,hc]

/-- Every native source occurrence remains a real original RETURN role. -/
theorem source_role (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ nativeSource s b) :
    ∃ r ∈ roles s b,roleMove s b r=(q,t) := by
  rw [return_source] at hm
  exact List.mem_map.mp hm

/-- Native wrapping cannot turn a different raw north label into the queried
north label.  The two entrance edits have different constructors. -/
theorem raw_of_native (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (d : Direction 3) (n : NorthPort)
    (hf : nativeReturnTile false s b q t d=some (wrapped s (.north n))) :
    t d=some (.north n) := by
  by_cases hs : hasTail s=true
  · unfold nativeReturnTile at hf
    split_ifs at hf <;>
      cases ht : t d <;> simp_all [wrapNative,wrapped]
  · simpa [nativeReturnTile,wrapNative,wrapped,hs] using hf


/-- The short source prefix before the long descending section. -/
def prefixPoints (w : Bool) : List Pt :=
  (if w then [(3,sourceStoreY w,0),(3,17,0),(3,18,0)]
    else [(3,sourceStoreY w,0)]) ++ [(3,18,1),(3,18,2),(3,18,3)]

def lowPoints : List Pt := [(3,1,2),(3,1,1),(3,1,0),(4,1,0)]

theorem returnPoints_sections (w : Bool) :
    returnPoints false w = prefixPoints w ++
      (List.range 17).map (fun k => (3,17-(k : Int),3)) ++ lowPoints := by
  simp only [returnPoints,Bool.false_eq_true,if_false,evenReturnPoints,
    prefixPoints,lowPoints,List.append_assoc]

/-- Nat-indexed form of the same source sections. The original public
section equality is retained above; this only normalizes its list coercion. -/
theorem returnPoints_sections_nat (w : Bool) :
    returnPoints false w = prefixPoints w ++
      (List.range 17).map (fun k : Nat => (3,17-(k : Int),3)) ++ lowPoints := by
  have hmap (xs : List Nat) :
      (xs.flatMap (fun k : Nat => [(k : Int)])).map
          (fun k : Int => ((3 : Int),17-k,(3 : Int))) =
        xs.map (fun k : Nat => ((3 : Int),17-(k : Int),(3 : Int))) := by
    induction xs with
    | nil => rfl
    | cons k xs ih =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,
        List.map_cons,ih]
  have hs := returnPoints_sections w
  change returnPoints false w = prefixPoints w ++
    ((List.range 17).flatMap (fun k : Nat => [(k : Int)])).map
      (fun k : Int => ((3 : Int),17-k,(3 : Int))) ++ lowPoints at hs
  rw [hmap] at hs
  exact hs

theorem prefix_length (w : Bool) :
    (prefixPoints w).length = if w then 6 else 4 := by
  cases w <;> simp [prefixPoints]

private theorem prefix_y (w : Bool) (p : Pt) (hp : p ∈ prefixPoints w) :
    sourceStoreY w ≤ p.2.1 := by
  cases w with
  | false =>
    simp only [prefixPoints,Bool.false_eq_true,if_false,List.mem_append,
      List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num [sourceStoreY]
  | true =>
    simp only [prefixPoints,if_true,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false,or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [sourceStoreY]

private theorem low_y (p : Pt) (hp : p ∈ lowPoints) : p.2.1=1 := by
  simp only [lowPoints,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

/-- The unique raw source index immediately below the north-shift line.
The proof isolates one range-map index; it does not enumerate path indices. -/
private theorem below_index_get (w : Bool) (n : Nat) (p : Pt)
    (hn : n < (returnPoints false w).length)
    (he : (returnPoints false w)[n]? = some p)
    (hy : p.2.1=sourceStoreY w-1) : n=if w then 8 else 4 := by
  rw [returnPoints_sections_nat,List.append_assoc] at he
  by_cases hp : n < (prefixPoints w).length
  · rw [List.getElem?_append_left hp,List.getElem?_eq_getElem hp] at he
    have hm : p ∈ prefixPoints w := by
      rw [←Option.some.inj he]
      exact List.getElem_mem hp
    have h := prefix_y w _ hm
    omega
  · have hp' : (prefixPoints w).length ≤ n := Nat.le_of_not_gt hp
    rw [List.getElem?_append_right hp'] at he
    by_cases hm : n-(prefixPoints w).length < 17
    · have hm' : n-(prefixPoints w).length <
          ((List.range 17).map (fun k : Nat => ((3 : Int),17-(k : Int),(3 : Int)))).length := by
        simpa using hm
      rw [List.getElem?_append_left hm',List.getElem?_eq_getElem hm'] at he
      simp only [List.getElem_map,List.getElem_range] at he
      have hy' := congrArg (fun p : Pt => p.2.1) (Option.some.inj he)
      rw [hy] at hy'
      have hlen := prefix_length w
      cases w <;> simp only [sourceStoreY,Bool.false_eq_true,if_false,if_true] at hy' hlen ⊢ <;> omega
    · have hm' : ((List.range 17).map
          (fun k : Nat => ((3 : Int),17-(k : Int),(3 : Int)))).length ≤
          n-(prefixPoints w).length := by
        simpa using Nat.le_of_not_gt hm
      rw [List.getElem?_append_right hm'] at he
      have hlow : n-(prefixPoints w).length-17 < lowPoints.length := by
        have hi := hn
        rw [returnPoints_sections_nat] at hi
        simp only [List.length_append,List.length_map,List.length_range] at hi
        omega
      simp only [List.length_map,List.length_range] at he
      rw [List.getElem?_eq_getElem hlow] at he
      have hly := low_y _ (List.getElem_mem hlow)
      rw [Option.some.inj he,hy] at hly
      cases w <;> norm_num [sourceStoreY] at hly


theorem below_index (w : Bool) (i : Fin (returnPoints false w).length)
    (hy : (returnPoint false w i).2.1=sourceStoreY w-1) :
    i.val = if w then 8 else 4 := by
  exact below_index_get w i.val (returnPoint false w i) i.isLt
    (List.getElem?_eq_getElem i.isLt) hy

theorem crossed_index (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesIn false w i=true) : i.val=if w then 8 else 4 := by
  have hh : (returnPoint false w i).2.1=sourceStoreY w-1 ∧
      (predecessor false w i).2.1=sourceStoreY w := by
    simpa only [crossesIn,decide_eq_true_eq] using hc
  exact below_index w i hh.1

theorem crossing_index (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true) : i.val=if w then 7 else 3 := by
  have hh : (returnPoint false w i).2.1=sourceStoreY w ∧
      (successor false w i).2.1=sourceStoreY w-1 := by
    simpa only [crossesDown,decide_eq_true_eq] using hc
  by_cases hn : i.val+1<(returnPoints false w).length
  · have hn' : (returnPoint false w ⟨i.val+1,hn⟩).2.1=sourceStoreY w-1 := by
      simpa only [successor,dif_pos hn] using hh.2
    have hi := below_index w ⟨i.val+1,hn⟩ hn'
    change i.val+1=(if w then 8 else 4) at hi
    cases w <;> simp only [Bool.false_eq_true,if_false,if_true] at hi ⊢ <;> omega
  · have he : (1 : Int)=sourceStoreY w-1 := by
      simpa only [successor,dif_neg hn,Bool.false_eq_true,if_false] using hh.2
    cases w <;> norm_num [sourceStoreY] at he


/-- The final two raw points are kept explicit for the RETURN-to-LO seam. -/
def stemPoints (w : Bool) : List Pt :=
  prefixPoints w ++ (List.range 17).map (fun k => (3,17-(k : Int),3)) ++
    [(3,1,2),(3,1,1)]

theorem returnPoints_suffix (w : Bool) :
    returnPoints false w = stemPoints w ++ [(3,1,0),(4,1,0)] := by
  simp only [returnPoints_sections,stemPoints,lowPoints,List.append_assoc,
    List.cons_append,List.nil_append]

theorem last_point (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) :
    returnPoint false w i=(4,1,0) := by
  have hlen : (returnPoints false w).length=(stemPoints w).length+2 := by
    rw [returnPoints_suffix]
    simp only [List.length_append,List.length_cons,List.length_nil]
  have hv : i.val=(stemPoints w).length+1 := by omega
  have he : (returnPoints false w)[i.val]?=some ((4 : Int),(1 : Int),(0 : Int)) := by
    rw [hv,returnPoints_suffix,List.getElem?_append_right (by omega)]
    simp only [show (stemPoints w).length+1-(stemPoints w).length=1 by omega]
    rfl
  rw [List.getElem?_eq_getElem i.isLt] at he
  exact Option.some.inj he

theorem last_successor (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) : successor false w i=(5,1,0) := by
  have hn : ¬ i.val+1<(returnPoints false w).length := by omega
  simp only [successor,dif_neg hn,Bool.false_eq_true,if_false]

theorem last_predecessor (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) : predecessor false w i=(3,1,0) := by
  have hlen : (returnPoints false w).length=(stemPoints w).length+2 := by
    rw [returnPoints_suffix]
    simp only [List.length_append,List.length_cons,List.length_nil]
  have hv : i.val=(stemPoints w).length+1 := by omega
  have hz : i.val≠0 := by omega
  have hp : i.val-1<(returnPoints false w).length := by omega
  have he : (returnPoints false w)[i.val-1]?=some ((3 : Int),(1 : Int),(0 : Int)) := by
    rw [show i.val-1=(stemPoints w).length by omega,
      returnPoints_suffix,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  rw [List.getElem?_eq_getElem hp] at he
  simpa only [predecessor,if_neg hz,returnPoint] using Option.some.inj he

/-- Exact raw last RETURN direction, used in the LO receiver exclusion. -/
theorem last_direction (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) :
    toward (returnPoint false w i) (successor false w i)=xp := by
  rw [last_point w i hl,last_successor w i hl]
  simp [toward]

theorem last_crossesDown (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) : crossesDown false w i=false := by
  simp only [crossesDown,last_point w i hl,last_successor w i hl]
  cases w <;> norm_num [sourceStoreY]

theorem last_crossesIn (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) : crossesIn false w i=false := by
  simp only [crossesIn,last_point w i hl,last_predecessor w i hl]
  cases w <;> norm_num [sourceStoreY]

theorem last_shifted_tile (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    shiftedReturnTile false s b i =
      tile2 xm (.north (.returnPath (transition false s b) i.val))
        xp (.north (.lo false (step s b).2 0)) := by
  have hn : ¬ i.val+1<(returnPoints false (step s b).1).length := by omega
  funext d
  simp [shiftedReturnTile,last_crossesDown _ i hl,last_crossesIn _ i hl,
    returnTile,last_point _ i hl,last_predecessor _ i hl,last_successor _ i hl,
    hn,toward,tile2]

theorem low_shift (w : Bool) (x z : Int) :
    northShift (sourceStoreY w) (pos x 1 z)=pos x 1 z := by
  cases w <;> simp [northShift,sourceStoreY,pos]

theorem native_return_away (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hq : q≠returnSite s b) :
    nativeReturnTile false s b q t=wrapNative s t := by
  funext d
  simp [nativeReturnTile,hq]

theorem last_position (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    (pathMove s b i).1=pos 4 1 0 := by
  simp only [pathMove,R5StarQ6EvenStoreReceivers.NativeFibre.returnMove,
    last_point _ i hl,height,low_shift]

theorem last_tile (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    (pathMove s b i).2=
      tile2 xm (wrapped s (.north (.returnPath (transition false s b) i.val)))
        xp (wrapped s (.north (.lo false (step s b).2 0))) := by
  have hq : pos 4 1 0 ≠ returnSite s b := by
    intro he
    have hx := congrArg (fun q : Position 3 => q 0) he
    norm_num [returnSite,pos] at hx
  simp only [pathMove,R5StarQ6EvenStoreReceivers.NativeFibre.returnMove,
    last_point _ i hl,height,low_shift,native_return_away s b _ _ hq,
    last_shifted_tile s b i hl,R5StarQ6EvenStoreReceivers.NativeGeometry.wrap_pair]

def loFirst (s : State) (b : Bool) : PhysicalMove 3 Label :=
  (pos 5 1 0,
    tile2 xm (wrapped s (.north (.lo false (step s b).2 0)))
      xp (wrapped s (.north (.lo false (step s b).2 1))))

theorem loFirst_input (s : State) (b : Bool) :
    (loFirst s b).2 xm=some (wrapped s (.north (.lo false (step s b).2 0))) := by
  simp [loFirst,tile2]

theorem last_output (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    (pathMove s b i).2 xp=some (wrapped s (.north (.lo false (step s b).2 0))) := by
  rw [last_tile s b i hl]
  simp [tile2,xp,xm]

theorem last_to_lo_geometry (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    nbr (pathMove s b i).1 xp=(loFirst s b).1 := by
  rw [last_position s b i hl]
  change nbr (pos 4 1 0) xp=pos 5 1 0
  decide


/-- The two crossing endpoints are obtained from their already identified
source indices, rather than by an index census. -/
theorem crossing_point (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true) :
    returnPoint false w i=(3,sourceStoreY w,3) := by
  have hv := crossing_index w i hc
  cases w with
  | false =>
    rcases i with ⟨n,hn⟩
    change n=3 at hv
    subst n
    rfl
  | true =>
    rcases i with ⟨n,hn⟩
    change n=7 at hv
    subst n
    rfl

theorem crossed_point (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesIn false w i=true) :
    returnPoint false w i=(3,sourceStoreY w-1,3) := by
  have hv := crossed_index w i hc
  cases w with
  | false =>
    rcases i with ⟨n,hn⟩
    change n=4 at hv
    subst n
    rfl
  | true =>
    rcases i with ⟨n,hn⟩
    change n=8 at hv
    subst n
    rfl

theorem crossing_has_next (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true) : i.val+1<(returnPoints false w).length := by
  have hv := crossing_index w i hc
  cases w <;> simp [returnPoints,evenReturnPoints] at hv ⊢ <;> omega

theorem crossesIn_next (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true)
    (hn : i.val+1<(returnPoints false w).length) :
    crossesIn false w ⟨i.val+1,hn⟩=true := by
  have hv := crossing_index w i hc
  cases w with
  | false =>
    rcases i with ⟨n,hi⟩
    change n=3 at hv
    subst n
    rfl
  | true =>
    rcases i with ⟨n,hi⟩
    change n=7 at hv
    subst n
    rfl

theorem bridge_tile (s : State) (b : Bool) :
    (bridgeMove s b).2=
      tile2 yp (wrapped s (.north (.bridge (transition false s b) 1 false)))
        ym (wrapped s (.north (.bridge (transition false s b) 1 true))) := by
  have hq : (returnBridge false s b).1≠returnSite s b := by
    intro he
    have hz := congrArg (fun q : Position 3 => q 2) he
    norm_num [returnBridge,returnSite,pos] at hz
  change nativeReturnTile false s b (returnBridge false s b).1
    (returnBridge false s b).2=_
  rw [native_return_away s b _ _ hq]
  change wrapNative s
    (tile2 yp (.north (.bridge (transition false s b) 1 false))
      ym (.north (.bridge (transition false s b) 1 true)))=_
  exact R5StarQ6EvenStoreReceivers.NativeGeometry.wrap_pair s yp ym _ _

theorem path_bridge_geometry (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown false (step s b).1 i=true) :
    nbr (pathMove s b i).1 ym=(bridgeMove s b).1 := by
  simp only [pathMove,R5StarQ6EvenStoreReceivers.NativeFibre.returnMove,
    crossing_point _ i hc,bridgeMove,returnBridge,Bool.false_eq_true,if_false,height]
  ext axis
  fin_cases axis <;>
    simp [northShift,nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
      xp,xm,yp,ym,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega

theorem bridge_path_geometry (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown false (step s b).1 i=true)
    (hn : i.val+1<(returnPoints false (step s b).1).length) :
    nbr (bridgeMove s b).1 ym=(pathMove s b ⟨i.val+1,hn⟩).1 := by
  have hi := crossesIn_next (step s b).1 i hc hn
  simp only [pathMove,R5StarQ6EvenStoreReceivers.NativeFibre.returnMove,
    crossed_point _ _ hi,bridgeMove,returnBridge,Bool.false_eq_true,if_false,height]
  ext axis
  fin_cases axis <;>
    simp [northShift,nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
      xp,xm,yp,ym,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega

private theorem index_of_mem {α : Type} (xs : List α) (a : α) (ha : a ∈ xs) :
    ∃ j, j < xs.length ∧ xs[j]?=some a := by
  revert ha
  induction xs with
  | nil => intro ha; simp at ha
  | cons x xs ih =>
    intro ha
    rcases List.mem_cons.mp ha with he | hm
    · subst x
      exact ⟨0,by simp,rfl⟩
    · obtain ⟨j,hj,he⟩ := ih hm
      exact ⟨j+1,by simpa using Nat.succ_lt_succ hj,by
        simpa only [List.getElem?_cons_succ] using he⟩

/-- Every source role carries a tile of the unchanged even station family. -/
theorem role_mem (s : State) (b : Bool) (r : ReturnRole s b) (hr : r ∈ roles s b) :
    spellTile (roleMove s b r).2 ∈ Q6StructuralEvenStation.family.stock := by
  obtain ⟨j,hj,he⟩ := index_of_mem (roles s b) r hr
  have hj' : j < (seg s b .ret).length := by
    simpa only [return_length_roles] using hj
  rw [List.getElem?_eq_getElem hj] at he
  have hc := cell_ordinal s b j hj'
  rw [Option.some.inj he] at hc
  have hm := cell_mem s b (segStart s b .ret+j) (segStart_le s b .ret j hj')
  rw [hc] at hm
  exact hm

theorem bridge_role_mem (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown false (step s b).1 i=true) :
    ReturnRole.bridge ∈ roles s b := by
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp,?_⟩
  simp [roleBlock,hc]

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource

/-!
Source-only segment seams for xiangyazi24/tile@fcec5af0000dd99161a49e562bf138f7b8282f9d.
UNCOMPILED. Every segment and next-cell index is the installed original source.
No source list, native patch, family, or frozen frame is replaced.
-/


namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation (spellTile evenSpell)
open Q6StructuralEvenRoute
open R5StarQ6EvenStoreReceivers.NativeGeometry
open OwnedFrame (turnJ)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

/-- The authentic no-tail branch contributes no DOUBLE occurrence. -/
theorem double_segment_empty (s : State) (b : Bool) (ht : hasTail s=false) :
    seg s b .double=[] := by
  simp only [seg,ht,Bool.false_eq_true,if_false,spellMoves_nil]

/-- The authentic tail branch retains all twenty-eight original DOUBLE cells. -/
theorem double_segment_length (s : State) (b : Bool) (ht : hasTail s=true) :
    (seg s b .double).length=28 := by
  simp only [seg,ht,if_true,spellMoves_length,Q6StructuralEvenStation.double_source_size]

/-- Original source concatenation, independently of tail presence. -/
theorem double_start_eq_store_end (s : State) (b : Bool) :
    segStart s b .double=segStart s b .store+(seg s b .store).length := by
  simp only [segStart,before,List.length_append]

/-- Original source concatenation, independently of tail presence. -/
theorem return_start_eq_double_end (s : State) (b : Bool) :
    segStart s b .ret=segStart s b .double+(seg s b .double).length := by
  simp only [segStart,before,List.length_append]

/-- Empty DOUBLE makes RETURN the next original nonempty source segment. -/
theorem return_start_eq_store_end (s : State) (b : Bool) (ht : hasTail s=false) :
    segStart s b .ret=segStart s b .store+(seg s b .store).length := by
  rw [return_start_eq_double_end,double_segment_empty s b ht]
  simp only [List.length_nil,Nat.add_zero,double_start_eq_store_end]

/-- All twenty-eight original DOUBLE occurrences precede the RETURN head. -/
theorem return_start_eq_double_add28 (s : State) (b : Bool) (ht : hasTail s=true) :
    segStart s b .ret=segStart s b .double+28 := by
  rw [return_start_eq_double_end,double_segment_length s b ht]

/-- Generic head indexing, with its actual source bound derived from the prefix. -/
theorem segment_first_cell (s : State) (b : Bool) (X : Seg)
    (m : PhysicalMove 3 String) (rest : List (PhysicalMove 3 String))
    (hp : seg s b X=m::rest) : cell s b (segStart s b X)=m := by
  have hi : 0<(seg s b X).length := by rw [hp]; simp
  have hc := cell_seg s b X 0 hi
  simpa only [Nat.add_zero,hp,List.getElem_cons_zero] using hc

/-- The native, shifted RETURN source always begins with the installed returnFirst. -/
theorem return_segment_prefix (s : State) (b : Bool) :
    ∃ rest,seg s b .ret=spellMove (returnFirst s b)::rest := by
  obtain ⟨rest,he⟩ := return_prefix s b
  refine ⟨spellMoves rest,?_⟩
  simp only [seg,he,spellMoves,List.map_cons,spellMove]

/-- First RETURN cell, retaining both written-bit cases and the actual native patch. -/
theorem return_first_cell (s : State) (b : Bool) :
    cell s b (segStart s b .ret)=spellMove (returnFirst s b) := by
  obtain ⟨rest,he⟩ := return_segment_prefix s b
  exact segment_first_cell s b .ret _ rest he

/-- RETURN is nonempty in every original state and read bit. -/
theorem return_segment_positive (s : State) (b : Bool) :
    0<(seg s b .ret).length := by
  obtain ⟨rest,he⟩ := return_segment_prefix s b
  rw [he]
  simp

/-- The first RETURN cell is an actual occurrence, not the getD default. -/
theorem return_first_bound (s : State) (b : Bool) :
    segStart s b .ret<(route s b).length := by
  simpa only [Nat.add_zero] using segStart_le s b .ret 0 (return_segment_positive s b)

/-- The tail branch's first DOUBLE cell is the original native doubleFirst. -/
theorem double_first_cell (s : State) (b : Bool) (ht : hasTail s=true) :
    cell s b (segStart s b .double)=spellMove (doubleFirst s b) := by
  rw [double_start_eq_store_end,R5StarQ6EvenStoreReceivers.last_next_cell]
  simp only [exitMove,ht,if_true]

/-- Last STORE followed by nonempty DOUBLE agrees with its actual route index. -/
theorem last_store_next_double (s : State) (b : Bool) (ht : hasTail s=true) :
    cell s b (segStart s b .store+(seg s b .store).length)=
      cell s b (segStart s b .double) := by
  rw [double_start_eq_store_end]

/-- Last STORE followed by RETURN agrees with its actual route index. -/
theorem last_store_next_return (s : State) (b : Bool) (ht : hasTail s=false) :
    cell s b (segStart s b .store+(seg s b .store).length)=
      cell s b (segStart s b .ret) := by
  rw [return_start_eq_store_end s b ht]

/-- Installed whole-star STORE exit, rewritten to the authentic DOUBLE head. -/
theorem last_store_double_receiver (turn : Fin 4) (s : State) (b : Bool)
    (ht : hasTail s=true) (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn zm).opposite=
      some (FrozenFrames.label turn (evenSpell (.doubleIn false s b)))) :
    u=FrozenFrames.tile turn (cell s b (segStart s b .double)).2 := by
  have hr := R5StarQ6EvenStoreReceivers.last_output_receiver turn s b u hu
    (by simpa only [ht,if_true] using hf)
  rw [double_first_cell s b ht]
  simpa only [exitMove,ht,if_true,spellMove] using hr

/-- Installed whole-star no-tail STORE exit, rewritten to the authentic RETURN head. -/
theorem last_store_return_receiver (turn : Fin 4) (s : State) (b : Bool)
    (ht : hasTail s=false) (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn xp).opposite=
      some (FrozenFrames.label turn
        (evenSpell (.north (.returnPath (transition false s b) 0))))) :
    u=FrozenFrames.tile turn (cell s b (segStart s b .ret)).2 := by
  have hr := R5StarQ6EvenStoreReceivers.last_output_receiver turn s b u hu
    (by simpa only [ht,Bool.false_eq_true,if_false] using hf)
  rw [return_first_cell]
  simpa only [exitMove,ht,Bool.false_eq_true,if_false,spellMove] using hr

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers

namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.Transfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation (spellTile evenSpell)
open Q6StructuralEvenRoute
open R5StarQ6EvenStoreReceivers.NativeGeometry (wrapped)
open R5StarQ6EvenStoreReceivers (pre_app self_pre north_prefix)
open OwnedFrame (turnJ turnJ_opp tile_face)
open P5TOwnStrings (HeadIn not_headIn_of_sep)
open R5StarQ6EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

/-- Output namespaces of the unchanged DOUBLE and RETURN source pieces. -/
inductive Port where
  | doubleEdge (i : Fin 29)
  | doubleOut
  | ret (i : Nat)
  | bridge (outgoing : Bool)
  | lo

def label (s : State) (b : Bool) : Port → Label
  | .doubleEdge i => .doubleEdge false s b i
  | .doubleOut => .doubleOut false s b
  | .ret i => wrapped s (.north (.returnPath (transition false s b) i))
  | .bridge outgoing => wrapped s (.north (.bridge (transition false s b) 1 outgoing))
  | .lo => wrapped s (.north (.lo false (step s b).2 0))

theorem not_launch (s : State) (b : Bool) (p : Port) (n : Nat) :
    label s b p ≠ .north (.lo false .head n) := by
  cases p with
  | doubleEdge i => intro h; cases h
  | doubleOut => intro h; cases h
  | ret i =>
      cases hs : hasTail s <;> simp [label, wrapped, hs]
  | bridge outgoing =>
      cases hs : hasTail s <;> simp [label, wrapped, hs]
  | lo =>
      cases hs : hasTail s <;>
        simp [label, wrapped, hs, OwnedFrame.step_ne_head s b]

theorem not_head (s : State) (b : Bool) (p : Port) :
    evenSpell (label s b p) ≠ R5StarOrientationHeads.outputLabel false := by
  intro he
  have typed : label s b p = .north (.ln false .head 0) := evenSpell_injective he
  cases p with
  | doubleEdge i => cases typed
  | doubleOut => cases typed
  | ret i =>
      cases hs : hasTail s <;> simp [label, wrapped, hs] at typed
  | bridge outgoing =>
      cases hs : hasTail s <;> simp [label, wrapped, hs] at typed
  | lo =>
      cases hs : hasTail s <;> simp [label, wrapped, hs] at typed

/-- Typed constructors avoid dynamic string reduction at the spelling boundary. -/
theorem port_spells (s : State) (b : Bool) (p : Port) :
    evenSpell (label s b p)=Q6StructuralSpelling.labelSpell (label s b p) := by
  cases p with
  | doubleEdge i => rfl
  | doubleOut => rfl
  | ret i =>
    cases ht : hasTail s <;>
      simp only [label,wrapped,ht,Bool.false_eq_true,if_false,if_true] <;> rfl
  | bridge outgoing =>
    cases ht : hasTail s <;>
      simp only [label,wrapped,ht,Bool.false_eq_true,if_false,if_true] <;> rfl
  | lo =>
    cases ht : hasTail s <;>
      simp only [label,wrapped,ht,Bool.false_eq_true,if_false,if_true] <;> rfl

/-- A four-prefix grammar, propagated only through append associativity. -/
theorem «prefix» (s : State) (b : Bool) (p : Port) :
    (∃ r, evenSpell (label s b p) = "c43-r1-edge[Q6SER,double-store," ++ r) ∨
    (∃ r, evenSpell (label s b p) = "c43-r1-Q6SER-double-out[" ++ r) ∨
    (∃ r, evenSpell (label s b p) = "c43-r1-north[" ++ r) ∨
    (∃ r, evenSpell (label s b p) = "z9-down[z9-down[" ++ r) := by
  rw [port_spells]
  cases p with
  | doubleEdge i =>
      left
      exact pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _
        (pre_app _ (pre_app _ (self_pre "c43-r1-edge[Q6SER,double-store,"))))))))
  | doubleOut =>
      right; left
      exact pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _
        (self_pre "c43-r1-Q6SER-double-out["))))))
  | ret i =>
      cases hs : hasTail s with
      | false =>
          right; right; left
          simp only [label,wrapped,hs,Bool.false_eq_true,if_false]
          exact north_prefix (.returnPath (transition false s b) i)
      | true =>
          right; right; right
          simp only [label,wrapped,hs,if_true]
          exact ⟨Q6StructuralSpelling.northPortSpell
            (.returnPath (transition false s b) i) ++ "]]",String.append_assoc⟩
  | bridge outgoing =>
      cases hs : hasTail s with
      | false =>
          right; right; left
          simp only [label,wrapped,hs,Bool.false_eq_true,if_false]
          exact north_prefix (.bridge (transition false s b) 1 outgoing)
      | true =>
          right; right; right
          simp only [label,wrapped,hs,if_true]
          exact ⟨Q6StructuralSpelling.northPortSpell
            (.bridge (transition false s b) 1 outgoing) ++ "]]",String.append_assoc⟩
  | lo =>
      cases hs : hasTail s with
      | false =>
          right; right; left
          simp only [label,wrapped,hs,Bool.false_eq_true,if_false]
          exact north_prefix (.lo false (step s b).2 0)
      | true =>
          right; right; right
          simp only [label,wrapped,hs,if_true]
          exact ⟨Q6StructuralSpelling.northPortSpell (.lo false (step s b).2 0) ++ "]]",
            String.append_assoc⟩

theorem not_done (s : State) (b : Bool) (p : Port) :
    ¬ HeadIn [doneE] (evenSpell (label s b p)) := by
  rcases «prefix» s b p with ⟨suffix, he⟩ | ⟨suffix, he⟩ | ⟨suffix, he⟩ | ⟨suffix, he⟩
  all_goals rw [he]
  all_goals exact not_headIn_of_sep (by dsimp only [doneE]; decide)

/-- Namespace facts are derived from an actual original source face. -/
theorem evenNs (s : State) (b : Bool) (p : Port)
    (t : PhysicalTile 3 String) (ht : t ∈ Q6StructuralEvenStation.family.stock)
    (d : Direction 3) (hf : t d = some (evenSpell (label s b p))) :
    EvenNs (evenSpell (label s b p)) := by
  rcases R5StarQ6EvenStationHeads.station_label t ht d _ hf with ⟨n, he⟩ | hns
  · exact (not_launch s b p n (evenSpell_injective he)).elim
  · exact hns

/-- Shared lift. Concrete segment theorems discharge the family premise internally. -/
theorem receiver (turn : Fin 4) (s : State) (b : Bool) (p : Port)
    (t next : PhysicalTile 3 String) (d : Direction 3)
    (ht : t ∈ Q6StructuralEvenStation.family.stock)
    (hs : t d = some (evenSpell (label s b p)))
    (hfamily : ∀ y ∈ Q6StructuralEvenStation.family.stock,
      y d.opposite = some (evenSpell (label s b p)) → y = next)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn d).opposite =
      some (FrozenFrames.label turn (evenSpell (label s b p)))) :
    u = FrozenFrames.tile turn next := by
  have hf' : u (turnJ turn d.opposite) =
      some (FrozenFrames.label turn (evenSpell (label s b p))) := by
    simpa only [turnJ_opp] using hf
  rcases R5StarQ6EvenStationOwnership.star_owned turn t ht d _ hs
    (evenNs s b p t ht d hs) d.opposite u hu hf' with
    ⟨y, hy, he⟩ | ⟨hdone, _⟩ | ⟨_, _, hhead⟩
  · obtain ⟨hmem, hface⟩ := Family.mem_fibre.mp hy
    exact he.trans (congrArg (FrozenFrames.tile turn) (hfamily y hmem hface))
  · exact (not_done s b p hdone).elim
  · exact (not_head s b p hhead).elim

/-- A two-face original occurrence needs no additional positive-contact certificate. -/
theorem positive_contact (turn : Fin 4) (s : State) (b : Bool) (k : Nat)
    (hsupport : ∀ d, (cell s b k).2 d ≠ none →
      d = inDir s b k ∨ d = outDir s b k)
    (hreceiver : ∀ u ∈ DelayDepositRepairStock.starInventory.stock,
      u (turnJ turn (outDir s b k)).opposite =
        ((cell s b k).2 (outDir s b k)).map (FrozenFrames.label turn) →
      u = FrozenFrames.tile turn (cell s b (k + 1)).2)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (cell s b k).2) u e) :
    e = turnJ turn (inDir s b k) ∨
      (u = FrozenFrames.tile turn (cell s b (k + 1)).2 ∧
        e.opposite = turnJ turn (inDir s b (k + 1))) := by
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  obtain ⟨l, hs, hf⟩ := R5StarOrientationProjection.positive_faces _ _ _ hp
  have hnonblank : (cell s b k).2 d ≠ none := by
    intro hn
    rw [tile_face, hn] at hs
    cases hs
  rcases hsupport d hnonblank with hin | hout
  · exact Or.inl (congrArg (turnJ turn) hin)
  · subst d
    right
    constructor
    · apply hreceiver u hu
      rw [tile_face] at hs
      exact hf.trans hs.symm
    · change (turnJ turn (outDir s b k)).opposite = turnJ turn (outDir s b k).opposite
      exact (turnJ_opp turn (outDir s b k)).symm

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.Transfer

/-!
Append after NativeDouble and ReturnSource in the combined candidate.
Pin: xiangyazi24/tile@fcec5af0000dd99161a49e562bf138f7b8282f9d.
Source-only/uncompiled: original doubleOut false s b receiver on zm.
-/
namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralStation (wrapNative nativeReturnTile nativeLoTile returnSite
  firstGuideTile patchedGuidePiece forkTile)
open Q6StructuralEvenStation (spellTile evenSpell family)
open Q6StructuralEvenRoute
open R5StarQ6EvenStoreReceivers.NativeGeometry

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

/-- Only the original unwrapped tail-return constructor is selected. -/
def tailKey : Label → Option (Bool × State × Bool)
  | .doubleOut p s b => some (p,s,b)
  | _ => none

def NoTail (t : PhysicalTile 3 Label) : Prop := ∀ d,(t d).bind tailKey=none

theorem no_tail_contra (s : State) (b : Bool) (t : PhysicalTile 3 Label)
    (d : Direction 3) (hn : NoTail t) (hf : t d=some (.doubleOut false s b)) : False := by
  have h := hn d
  rw [hf] at h
  cases h

theorem wrap_noTail (s : State) (t : PhysicalTile 3 Label) (h : NoTail t) :
    NoTail (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d <;> simp [ht,tailKey]
  · exact h d

theorem raw_reader_noTail (s : State) (b : Bool) (r : Role) :
    NoTail (rawTile false s b r) := by
  intro d
  cases r <;> simp only [rawTile]
  all_goals try split_ifs
  all_goals rfl

theorem down_noTail (v : Option Label) :
    (v.map Label.downDown).bind tailKey=none := by
  cases v <;> rfl

theorem reader_noTail (s : State) (b : Bool) (r : Role) :
    NoTail (Q6StructuralEvenStation.reader s b r) := by
  intro d
  unfold Q6StructuralEvenStation.reader
  split_ifs
  · exact raw_reader_noTail s b r d
  · unfold readerTile
    split_ifs
    · rfl
    · rfl
    · exact down_noTail _
    · exact raw_reader_noTail s b r d

theorem store_noTail (s : State) (b : Bool) (r : StoreRole) :
    NoTail (tile s b r) := by
  intro d
  cases r <;> simp only [tile,tile2,inputPort,query,wrapped]
  all_goals split_ifs <;> rfl

theorem nativeLo_noTail (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : NoTail t) : NoTail (nativeLoTile false s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noTail s t ht d

theorem lo_noTail (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ shiftedLoTail false s b) :
    NoTail (nativeLoTile false s b q t) := by
  apply nativeLo_noTail
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,List.map_cons,
    List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    intro d <;> simp only [tile2] <;> split_ifs <;> rfl

theorem marker_noTail (s : State) (i : Fin 90) :
    NoTail (Q6StructuralTail.markerTile false s i) := by
  intro d
  unfold Q6StructuralTail.markerTile Q6StructuralTail.markerIncoming Q6StructuralTail.markerOutgoing
  split_ifs <;> rfl

theorem guide_noTail (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoTail (firstGuideTile false s b q (Q6StructuralGuide.guideTile false (step s b).2 i)) := by
  intro d
  unfold firstGuideTile Q6StructuralGuide.guideTile
  split_ifs <;> rfl

theorem fork_noTail (s : State) (b : Bool) : NoTail (forkTile false s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

def TypedCase (s : State) (b : Bool) (t : PhysicalTile 3 Label) : Prop :=
  (∃ i : Fin 28,t=Q6StructuralEvenStation.doubleTile s b i) ∨
  (∃ (q0 : Position 3) (t0 : PhysicalTile 3 Label),
    (q0,t0) ∈ shiftedReturnPiece false s b ∧ t=nativeReturnTile false s b q0 t0) ∨ NoTail t

/-- Actual even native components, with original RETURN source membership retained. -/
theorem native_cases (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ Q6StructuralEvenStation.native s b) : TypedCase s b t := by
  simp only [Q6StructuralEvenStation.native,List.mem_append,or_assoc] at hm
  rcases hm with hr | hs | hd | ht | hl
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact Or.inr (Or.inr (reader_noTail s b r))
  · obtain ⟨r,hr,he⟩ := R5StarQ6EvenStoreReceivers.NativeFibre.store_source_cases s b q t hs
    rw [he]
    exact Or.inr (Or.inr (store_noTail s b r))
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      exact Or.inl ⟨i,(congrArg Prod.snd he).symm⟩
    · simp at hd
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    exact Or.inr (Or.inl ⟨q0,t0,hm,rfl⟩)
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hl
    cases he
    exact Or.inr (Or.inr (lo_noTail s b q0 t0 hm))

/-- The original shifted source before the native patch carries only north ports. -/
theorem shiftedReturn_noTail (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece false s b) : NoTail t := by
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  have hn : NoTail (shiftedReturnTile false s b i) := by
    intro d
    unfold shiftedReturnTile returnTile
    split_ifs <;> rfl
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact hn
    · cases hm
      intro d
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases hm; exact hn

/-- A source occurrence at the native return site is exactly source index zero.
The conditional inserted bridge has z=3 and cannot occupy that site. -/
theorem return_at_start (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece false s b)
    (hq : q=returnSite s b) : nativeReturnTile false s b q t=(returnFirst s b).2 := by
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  have hn : ∀ (he : (northShift (sourceStoreY (step s b).1)
      (pos (returnPoint false (step s b).1 i).1 (returnPoint false (step s b).1 i).2.1
        (returnPoint false (step s b).1 i).2.2),shiftedReturnTile false s b i)=(q,t)),
      nativeReturnTile false s b q t=(returnFirst s b).2 := by
    intro he
    cases he
    have hz := ReturnSource.return_first_index (step s b).1 i hq
    have hei : i=(⟨0,return_count_pos _⟩ : Fin (returnPoints false (step s b).1).length) :=
      Fin.ext hz
    subst i
    rfl
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · exact hn hm.symm
    · cases hm
      have hz := congrArg (fun p : Position 3 => p 2) hq
      simp [returnBridge,returnSite,pos] at hz
  · exact hn hm.symm

/-- The actual native doubleOut patch recovers state, bit, source site and full tile. -/
theorem return_tail_unique (s s' : State) (b b' : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece false s' b')
    (hf : nativeReturnTile false s' b' q t zm=some (.doubleOut false s b)) :
    nativeReturnTile false s' b' q t=(returnFirst s b).2 := by
  have hn := wrap_noTail s' t (shiftedReturn_noTail s' b' q t h) zm
  by_cases hs : hasTail s'=true
  · by_cases hq : q=returnSite s' b'
    · have he : s'=s ∧ b'=b := by
        simpa [nativeReturnTile,hs,hq,zm,xm] using hf
      obtain ⟨hss,hbb⟩ := he
      subst s'
      subst b'
      exact return_at_start s b q t h hq
    · have he : wrapNative s' t zm=some (.doubleOut false s b) := by
        simpa [nativeReturnTile,hs,hq,zm,xm] using hf
      rw [he] at hn
      cases hn
  · have he : wrapNative s' t zm=some (.doubleOut false s b) := by
      simpa [nativeReturnTile,hs,zm,xm] using hf
    rw [he] at hn
    cases hn

/-- The original terminal DOUBLE emits upward, so cannot receive its own port downward. -/
theorem double_no_tail_return (s s' : State) (b b' : Bool) (i : Fin 28)
    (hf : Q6StructuralEvenStation.doubleTile s' b' i zm=some (.doubleOut false s b)) : False := by
  rw [NativeDouble.tile_eq] at hf
  by_cases hin : zm=NativeDouble.input i
  · simp only [tile2,if_pos hin] at hf
    by_cases hzero : i.val=0 <;> simp [NativeDouble.inputPort,hzero] at hf
  · by_cases hout : zm=NativeDouble.output i
    · simp only [tile2,if_neg hin,if_pos hout] at hf
      by_cases hi : i.val+1<28
      · simp [NativeDouble.query,hi] at hf
      · have hv : i.val=27 := by have := i.isLt; omega
        have he : i=(27 : Fin 28) := Fin.ext hv
        subst i
        simp [NativeDouble.output,zm,zp] at hout
    · simp only [tile2,if_neg hin,if_neg hout] at hf
      cases hf

theorem typed_receiver (s s' : State) (b b' : Bool) (t : PhysicalTile 3 Label)
    (ht : TypedCase s' b' t) (hf : t zm=some (.doubleOut false s b)) :
    t=(returnFirst s b).2 := by
  rcases ht with ⟨i,rfl⟩ | ⟨q0,t0,hm,rfl⟩ | hn
  · exact (double_no_tail_return s s' b b' i hf).elim
  · exact return_tail_unique s s' b b' q0 t0 hm hf
  · exact (no_tail_contra s b t zm hn hf).elim

/-- String-only detour edges cannot spell the original typed tail-return port. -/
theorem detour_no_tail (s : State) (b : Bool)
    (i : Fin Q6StructuralEvenStation.detour.length) (d : Direction 3) :
    Q6StructuralEvenStation.detourTile i d≠some (evenSpell (.doubleOut false s b)) := by
  intro hf
  rcases detour_face i d _ hf with he | he | ⟨n,he⟩
  · exact labelSpell_ne_backwriteIn _ he
  · exact labelSpell_ne_backwriteResume _ he
  · change Q6StructuralSpelling.labelSpell (.doubleOut false s b)=_ at he
    rw [Q6StructuralEvenStoreStart.evenEdge_spell] at he
    have hc := congrArg String.toList he
    rw [OwnedSpellInjChars.labelSpell_eq,String.toList_ofList,String.toList_ofList] at hc
    have hk := congrArg OwnedSpellInj.labelKey hc
    rw [OwnedSpellInj.labelKey_eq,Q6StructuralEvenStoreStart.evenEdge_key] at hk
    simp [OwnedSpellInj.labelIdx] at hk

/-- No native/marker/guide/fork/detour source other than the original RETURN
head accepts doubleOut on zm. Source state and read bit remain arbitrary. -/
theorem station_receiver (s s' : State) (b b' : Bool) (m : PhysicalMove 3 String)
    (hm : m ∈ Q6StructuralEvenStation.stationPiece s' b')
    (hf : m.2 zm=some (evenSpell (.doubleOut false s b))) :
    m.2=spellTile (returnFirst s b).2 := by
  simp only [Q6StructuralEvenStation.stationPiece,List.mem_append,or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hn | hmark
    · exact congrArg spellTile (typed_receiver s s' b b' t (native_cases s' b' q t hn) typed)
    · split_ifs at hmark
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hmark
        cases he
        exact (no_tail_contra s b _ _ (marker_noTail (step s' b').2 i) typed).elim
      · simp at hmark
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact (detour_no_tail s b i _ hf).elim
    · simp at hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hg | hfork
    · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
      cases he0; cases he
      exact (no_tail_contra s b _ _ (guide_noTail s' b' _ i) typed).elim
    · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
      dsimp only at he
      rw [he] at typed
      exact (no_tail_contra s b _ _ (fork_noTail s' b') typed).elim

/-- Full-tile family receiver for the authentic final DOUBLE output.
No tail, same-state, index-zero, source-site or component premise is supplied. -/
theorem family_receiver (s : State) (b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralEvenStation.family.stock)
    (hf : t zm=some (evenSpell (.doubleOut false s b))) :
    t=spellTile (returnFirst s b).2 := by
  obtain ⟨s',b',j,hj,rfl⟩ := (mem_family_iff t).mp ht
  exact station_receiver s s' b b' _ (List.getElem_mem hj) hf

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn

namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation (spellTile evenSpell doubleTile)
open Q6StructuralEvenRoute
open OwnedFrame (turnJ turnJ_opp tile_face)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

/-- Tail presence is recovered from an actual DOUBLE ordinal. -/
theorem double_hasTail (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .double).length) : hasTail s = true := by
  cases ht : hasTail s with
  | false => rw [double_segment_empty s b ht] at hi; simp at hi
  | true => rfl

theorem double_source_mem (s : State) (b : Bool) (ht : hasTail s = true)
    (i : Fin 28) : spellTile (doubleTile s b i) ∈ Q6StructuralEvenStation.family.stock := by
  have hk := segStart_le s b .double i.val
    (by rw [double_segment_length s b ht]; exact i.isLt)
  have hm := cell_mem s b (segStart s b .double + i.val) hk
  rw [NativeDouble.source_spec s b ht i] at hm
  exact hm

/-- Every DOUBLE successor, including the original RETURN head, is in bounds. -/
theorem double_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .double).length) :
    segStart s b .double + i + 1 < (route s b).length := by
  have ht := double_hasTail s b i hi
  rw [double_segment_length s b ht] at hi
  have hret := return_first_bound s b
  rw [return_start_eq_double_add28 s b ht] at hret
  omega

/-- Original internal DOUBLE receivers over the repaired whole-star stock. -/
theorem double_internal_role_receiver (turn : Fin 4) (s : State) (b : Bool)
    (ht : hasTail s = true) (i : Fin 28) (hi : i.val < 27)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (NativeDouble.output i)).opposite =
      some (FrozenFrames.label turn (evenSpell (NativeDouble.query s b i)))) :
    u = FrozenFrames.tile turn (spellTile (doubleTile s b ⟨i.val + 1, by omega⟩)) := by
  let p : Transfer.Port := .doubleEdge ⟨i.val, by omega⟩
  have hquery : NativeDouble.query s b i = Transfer.label s b p :=
    NativeDouble.query_internal s b i hi
  apply Transfer.receiver turn s b p (spellTile (doubleTile s b i))
    (spellTile (doubleTile s b ⟨i.val + 1, by omega⟩)) (NativeDouble.output i)
    (double_source_mem s b ht i)
  · rw [← hquery]
    exact (spell_face_iff _ _ _).mpr (NativeDouble.output_face s b i)
  · intro y hy hface
    rw [← hquery] at hface
    exact NativeDouble.family_internal_receiver s b i hi y hy hface
  · exact hu
  · simpa only [hquery] using hf

/-- Actual-source-output form for the twenty-seven internal DOUBLE edges. -/
theorem double_internal_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i + 1 < (seg s b .double).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b (segStart s b .double + i))).opposite =
      ((cell s b (segStart s b .double + i)).2
        (outDir s b (segStart s b .double + i))).map (FrozenFrames.label turn)) :
    u = FrozenFrames.tile turn (cell s b (segStart s b .double + i + 1)).2 := by
  have ht := double_hasTail s b i (by omega)
  rw [double_segment_length s b ht] at hi
  let j : Fin 28 := ⟨i, by omega⟩
  have hj : j.val < 27 := by dsimp only [j]; omega
  have hdir : outDir s b (segStart s b .double+i)=NativeDouble.output j :=
    NativeDouble.source_outDir s b ht j
  have hcell : cell s b (segStart s b .double+i)=NativeDouble.spelledMove s b j :=
    NativeDouble.source_spec s b ht j
  have hface : (cell s b (segStart s b .double+i)).2
      (outDir s b (segStart s b .double+i))=
      some (evenSpell (NativeDouble.query s b j)) := by
    rw [hdir,hcell]
    exact (spell_face_iff _ _ _).mpr (NativeDouble.output_face s b j)
  have hf' : u (turnJ turn (NativeDouble.output j)).opposite =
      some (FrozenFrames.label turn (evenSpell (NativeDouble.query s b j))) := by
    rw [hface,Option.map_some,hdir] at hf
    exact hf
  have hr := double_internal_role_receiver turn s b ht j hj u hu hf'
  rw [show segStart s b .double + i + 1 = segStart s b .double + (i + 1) by omega,
    NativeDouble.source_spec s b ht ⟨i + 1, by omega⟩]
  exact hr

theorem double_two_face_support (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .double).length) :
    ∀ d, (cell s b (segStart s b .double + i)).2 d ≠ none →
      d = inDir s b (segStart s b .double + i) ∨
      d = outDir s b (segStart s b .double + i) := by
  have ht := double_hasTail s b i hi
  rw [double_segment_length s b ht] at hi
  have hs := NativeDouble.source_support s b ht ⟨i, hi⟩
  intro d hd
  rcases hs d hd with hin | hout | ⟨hbad, _⟩
  · exact Or.inl hin
  · exact Or.inr hout
  · rw [NativeDouble.start_index] at hbad
    omega

/-- Every positive contact on an internal DOUBLE occurrence is its original
input or its exact original successor, on the successor's original input. -/
theorem double_internal_positive_contact (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i + 1 < (seg s b .double).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (cell s b (segStart s b .double + i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .double + i)) ∨
      (u = FrozenFrames.tile turn (cell s b (segStart s b .double + i + 1)).2 ∧
        e.opposite = turnJ turn (inDir s b (segStart s b .double + i + 1))) :=
  Transfer.positive_contact turn s b (segStart s b .double + i)
    (double_two_face_support s b i (by omega))
    (fun v hv hface => double_internal_output_receiver turn s b i hi v hv hface)
    u e hu hp

/-- Last DOUBLE output at its original upward face, over the whole-star stock. -/
theorem double_last_role_receiver (turn : Fin 4) (s : State) (b : Bool)
    (ht : hasTail s = true) (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn zp).opposite =
      some (FrozenFrames.label turn (evenSpell (.doubleOut false s b)))) :
    u = FrozenFrames.tile turn
      (spellTile (R5StarQ6EvenStoreReceivers.NativeGeometry.returnFirst s b).2) := by
  apply Transfer.receiver turn s b .doubleOut (spellTile (doubleTile s b 27))
    (spellTile (R5StarQ6EvenStoreReceivers.NativeGeometry.returnFirst s b).2) zp
    (double_source_mem s b ht 27)
  · exact (spell_face_iff _ _ _).mpr (NativeDouble.output_face s b 27)
  · intro y hy hface
    exact NativeTailReturn.family_receiver s b y hy hface
  · exact hu
  · exact hf

/-- The last original DOUBLE tile feeds the first original RETURN tile. -/
theorem last_double_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (ht : hasTail s = true) (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn zp).opposite =
      some (FrozenFrames.label turn (evenSpell (.doubleOut false s b)))) :
    u = FrozenFrames.tile turn (cell s b (segStart s b .ret)).2 := by
  rw [return_first_cell]
  exact double_last_role_receiver turn s b ht u hu hf

/-- Every DOUBLE output has its exact chronological whole-star receiver.
The tail condition is derived from the original segment's ordinal bound. -/
theorem double_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (seg s b .double).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b (segStart s b .double + i))).opposite =
      ((cell s b (segStart s b .double + i)).2
        (outDir s b (segStart s b .double + i))).map (FrozenFrames.label turn)) :
    u = FrozenFrames.tile turn (cell s b (segStart s b .double + i + 1)).2 := by
  by_cases hn : i + 1 < (seg s b .double).length
  · exact double_internal_output_receiver turn s b i hn u hu hf
  · have ht := double_hasTail s b i hi
    rw [double_segment_length s b ht] at hi hn
    have he : i = 27 := by omega
    subst i
    have hdir : outDir s b (segStart s b .double+27)=zp := by
      exact NativeDouble.source_outDir s b ht (⟨27,by decide⟩ : Fin 28)
    have hcell : cell s b (segStart s b .double+27)=
        NativeDouble.spelledMove s b (27 : Fin 28) :=
      NativeDouble.source_spec s b ht (27 : Fin 28)
    have hface : (cell s b (segStart s b .double+27)).2
        (outDir s b (segStart s b .double+27))=
        some (evenSpell (.doubleOut false s b)) := by
      rw [hdir,hcell]
      exact (spell_face_iff _ _ _).mpr (NativeDouble.output_face s b 27)
    have hf' : u (turnJ turn zp).opposite =
        some (FrozenFrames.label turn (evenSpell (.doubleOut false s b))) := by
      rw [hface,Option.map_some,hdir] at hf
      exact hf
    rw [show segStart s b .double + 27 + 1 = segStart s b .double + 28 by omega,
      ← return_start_eq_double_add28 s b ht]
    exact last_double_output_receiver turn s b ht u hu hf'

/-- Full original DOUBLE positive-contact split, including its RETURN hand-off. -/
theorem double_positive_contact (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (seg s b .double).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (cell s b (segStart s b .double + i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .double + i)) ∨
      (u = FrozenFrames.tile turn (cell s b (segStart s b .double + i + 1)).2 ∧
        e.opposite = turnJ turn (inDir s b (segStart s b .double + i + 1))) :=
  Transfer.positive_contact turn s b (segStart s b .double + i)
    (double_two_face_support s b i hi)
    (fun v hv hface => double_output_receiver turn s b i hi v hv hface)
    u e hu hp

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers

/-!
# Original even RETURN source isolation

Source-only candidate against xiangyazi24/tile
fcec5af0000dd99161a49e562bf138f7b8282f9d. Not compiler checked.

Internal path indices begin at 1. Path zero is an entrance seam and is
excluded. The return bridge has index 1; STORE's bridge has index 0.
The decoder retains parity, so a false-parity query cannot identify a
true-parity transition. Only the native optional downDown layer is decoded.
The original shiftedReturnPiece membership, state, bit and native patch
are retained in the final theorem. LO ports are deliberately excluded.
-/

namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralStation (wrapNative nativeReturnTile nativeLoTile firstGuideTile
  patchedGuidePiece forkTile)
open Q6StructuralEvenStation (reader native spellTile evenSpell family)
open Q6StructuralEvenRoute

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

/-- A path tag k denotes original returnPath(k+1). -/
inductive Port where
  | path (k : Nat)
  | bridge (out : Bool)
  deriving DecidableEq

def northKey : NorthPort → Option (Bool × State × Bool × Port)
  | .returnPath tr (k+1) => some (tr.parity,tr.current,tr.readBit,.path k)
  | .bridge tr 1 out => some (tr.parity,tr.current,tr.readBit,.bridge out)
  | _ => none

/-- Decode precisely the native label and its optional downDown layer. -/
def internalKey : Label → Option (Bool × State × Bool × Port)
  | .north n => northKey n
  | .downDown (.north n) => northKey n
  | _ => none

def internalLabel (s : State) (b : Bool) (k : Port) : Label :=
  let raw := match k with
    | .path n => Label.north (.returnPath (transition false s b) (n+1))
    | .bridge out => Label.north (.bridge (transition false s b) 1 out)
  if hasTail s then .downDown raw else raw

theorem internalLabel_key (s : State) (b : Bool) (k : Port) :
    internalKey (internalLabel s b k)=some (false,s,b,k) := by
  cases k <;> unfold internalLabel <;> split_ifs <;> rfl

/-- Exact original occurrence before spelling, after the authentic native patch. -/
def ReturnOccurrence (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) : Prop :=
  ∃ t0 : PhysicalTile 3 Label, (q,t0) ∈ shiftedReturnPiece false s b ∧
    nativeReturnTile false s b q t0=t

def NoInternal (t : PhysicalTile 3 Label) : Prop :=
  ∀ d, (t d).bind internalKey=none

theorem no_internal_contra (s : State) (b : Bool) (k : Port)
    (t : PhysicalTile 3 Label) (d : Direction 3) (hn : NoInternal t)
    (hf : t d=some (internalLabel s b k)) : False := by
  have h := hn d
  rw [hf,Option.bind_some,internalLabel_key] at h
  cases h

theorem downDown_none (l : Label) (h : internalKey l=none) :
    internalKey (.downDown l)=none := by
  cases l <;> simp_all [internalKey]

theorem wrap_noInternal (s : State) (t : PhysicalTile 3 Label) (h : NoInternal t) :
    NoInternal (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d with
    | none => simp [ht]
    | some l =>
      have hl := h d
      simp only [ht,Option.bind_some] at hl
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none l hl
  · exact h d

private theorem rawReader_noInternal (s : State) (b : Bool) (r : Role) :
    NoInternal (rawTile false s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

private theorem readerTile_noInternal (s : State) (b : Bool) (r : Role) :
    NoInternal (readerTile false s b r) := by
  intro d
  have hr := rawReader_noInternal s b r d
  have hm : ((rawTile false s b r d).map Label.downDown).bind internalKey=none := by
    cases ht : rawTile false s b r d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at hr
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none l hr
  unfold readerTile
  split_ifs <;> first | exact hr | exact hm | rfl

theorem reader_noInternal (s : State) (b : Bool) (r : Role) :
    NoInternal (reader s b r) := by
  unfold Q6StructuralEvenStation.reader
  split_ifs
  · exact rawReader_noInternal s b r
  · exact readerTile_noInternal s b r

/-- Use the accepted original STORE role model, including its two exit cases. -/
theorem store_input_noInternal (s : State) (b : Bool)
    (r : R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole) :
    internalKey (R5StarQ6EvenStoreReceivers.NativeGeometry.inputPort s b r)=none := by
  cases r <;> simp only [R5StarQ6EvenStoreReceivers.NativeGeometry.inputPort,
    R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped]
  all_goals split_ifs <;> rfl

theorem store_query_noInternal (s : State) (b : Bool)
    (r : R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole) :
    internalKey (R5StarQ6EvenStoreReceivers.NativeGeometry.query s b r)=none := by
  cases r <;> simp only [R5StarQ6EvenStoreReceivers.NativeGeometry.query,
    R5StarQ6EvenStoreReceivers.NativeGeometry.inputPort,
    R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped]
  all_goals split_ifs <;> rfl

theorem store_role_noInternal (s : State) (b : Bool)
    (r : R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole) :
    NoInternal (R5StarQ6EvenStoreReceivers.NativeGeometry.tile s b r) := by
  intro d
  unfold R5StarQ6EvenStoreReceivers.NativeGeometry.tile tile2
  split_ifs
  · exact store_input_noInternal s b r
  · exact store_query_noInternal s b r
  · rfl

theorem double_noInternal (s : State) (b : Bool) (i : Fin 28) :
    NoInternal (Q6StructuralEvenStation.doubleTile s b i) := by
  intro d
  unfold Q6StructuralEvenStation.doubleTile
  split_ifs <;> rfl

theorem nativeLo_noInternal (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : NoInternal t) :
    NoInternal (nativeLoTile false s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noInternal s t ht d

theorem lo_noInternal (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ shiftedLoTail false s b) :
    NoInternal (nativeLoTile false s b q t) := by
  apply nativeLo_noInternal
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,List.map_cons,
    List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    intro d <;> simp only [tile2] <;> split_ifs <;> rfl

theorem marker_noInternal (s : State) (i : Fin 90) :
    NoInternal (Q6StructuralTail.markerTile false s i) := by
  intro d
  unfold Q6StructuralTail.markerTile Q6StructuralTail.markerIncoming Q6StructuralTail.markerOutgoing
  split_ifs <;> rfl

theorem guide_noInternal (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoInternal (firstGuideTile false s b q (Q6StructuralGuide.guideTile false (step s b).2 i)) := by
  intro d
  unfold firstGuideTile Q6StructuralGuide.guideTile
  split_ifs <;> rfl

theorem fork_noInternal (s : State) (b : Bool) : NoInternal (forkTile false s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

/-- Every typed native source either is an original RETURN occurrence or
has no internal return key. In particular no STORE source is enumerated. -/
theorem native_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ native s b) :
    ReturnOccurrence s b q t ∨ NoInternal t := by
  simp only [Q6StructuralEvenStation.native,List.mem_append,or_assoc] at hm
  rcases hm with hr | hs | hd | ht | hl
  · right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_noInternal s b r
  · right
    obtain ⟨r,hr,rfl⟩ := R5StarQ6EvenStoreReceivers.NativeFibre.store_source_cases s b q t hs
    exact store_role_noInternal s b r
  · right
    split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact double_noInternal s b i
    · simp at hd
  · left
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    exact ⟨t0,hm,rfl⟩
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hl
    cases he
    exact lo_noInternal s b q0 t0 hm

/-- The state range of an internal even-return key retains false parity. -/
def FromState (s : State) (b : Bool)
    (key : Option (Bool × State × Bool × Port)) : Prop :=
  key=none ∨ ∃ k,key=some (false,s,b,k)

theorem downDown_key (l : Label) :
    internalKey (.downDown l)=internalKey l ∨ internalKey (.downDown l)=none := by
  cases l <;> simp [internalKey]

theorem wrap_range (s : State) (b : Bool) (t : PhysicalTile 3 Label)
    (h : ∀ d,FromState s b ((t d).bind internalKey)) :
    ∀ d,FromState s b (((wrapNative s t) d).bind internalKey) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d with
    | none =>
      simp only [ht,Option.map_none,Option.bind_none]
      exact Or.inl rfl
    | some l =>
      simp only [ht,Option.map_some,Option.bind_some]
      have hr := h d
      simp only [ht,Option.bind_some] at hr
      rcases downDown_key l with he | he
      · simpa only [Option.map_some,Option.bind_some,he] using hr
      · exact Or.inl he
  · exact h d

theorem nativeReturn_range (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : ∀ d,FromState s b ((t d).bind internalKey)) :
    ∀ d,FromState s b (((nativeReturnTile false s b q t) d).bind internalKey) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | exact Or.inl rfl | exact wrap_range s b t h d

theorem northPath_range (s : State) (b : Bool) (n : Nat) :
    FromState s b (internalKey (.north (.returnPath (transition false s b) n))) := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr ⟨.path n,rfl⟩

theorem shiftedReturn_range (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    ∀ d,FromState s b (((shiftedReturnTile false s b i) d).bind internalKey) := by
  intro d
  dsimp only [shiftedReturnTile,returnTile]
  split_ifs <;> first
    | exact northPath_range s b i.val
    | exact northPath_range s b (i.val+1)
    | exact Or.inl rfl
    | exact Or.inr ⟨.bridge false,rfl⟩
    | exact Or.inr ⟨.bridge true,rfl⟩

theorem returnBridge_range (s : State) (b : Bool) :
    ∀ d,FromState s b (((returnBridge false s b).2 d).bind internalKey) := by
  intro d
  dsimp only [returnBridge,tile2]
  split_ifs <;> first
    | exact Or.inl rfl
    | exact Or.inr ⟨.bridge false,rfl⟩
    | exact Or.inr ⟨.bridge true,rfl⟩

theorem returnSource_range (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece false s b) :
    ∀ d,FromState s b (((nativeReturnTile false s b q t) d).bind internalKey) := by
  apply nativeReturn_range
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact shiftedReturn_range s b i
    · cases hm; exact returnBridge_range s b
  · cases hm; exact shiftedReturn_range s b i

/-- A typed internal face determines the authentic original source state/bit. -/
theorem occurrence_state (s s' : State) (b b' : Bool) (k : Port)
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : ReturnOccurrence s' b' q t)
    (d : Direction 3) (hf : t d=some (internalLabel s b k)) : s'=s ∧ b'=b := by
  obtain ⟨t0,hm,he⟩ := hr
  rw [←he] at hf
  have hk := returnSource_range s' b' q t0 hm d
  rw [hf] at hk
  change FromState s' b' (internalKey (internalLabel s b k)) at hk
  rw [internalLabel_key] at hk
  rcases hk with hk | ⟨k',hk⟩
  · cases hk
  · have heq := Option.some.inj hk
    exact ⟨(congrArg (fun v : Bool × State × Bool × Port => v.2.1) heq).symm,
      (congrArg (fun v : Bool × State × Bool × Port => v.2.2.1) heq).symm⟩

theorem internalLabel_spells (s : State) (b : Bool) (k : Port) :
    evenSpell (internalLabel s b k)=Q6StructuralSpelling.labelSpell (internalLabel s b k) := by
  cases k <;> unfold internalLabel <;> split_ifs <;> rfl

theorem internalLabel_idx (s : State) (b : Bool) (k : Port) :
    OwnedSpellInj.labelIdx (internalLabel s b k)=0 ∨
    OwnedSpellInj.labelIdx (internalLabel s b k)=1 := by
  cases k <;> unfold internalLabel <;> split_ifs <;> simp [OwnedSpellInj.labelIdx]

/-- The detour has private spellings: entry, resume or edge constructor 11.
Use fixed-position character keys, never recursive String computation. -/
theorem detour_no_internal (s : State) (b : Bool) (k : Port)
    (i : Fin Q6StructuralEvenStation.detour.length) (d : Direction 3) :
    Q6StructuralEvenStation.detourTile i d ≠ some (evenSpell (internalLabel s b k)) := by
  intro hf
  rcases detour_face i d _ hf with he | he | ⟨n,he⟩
  · rw [internalLabel_spells] at he
    exact labelSpell_ne_backwriteIn _ he
  · rw [internalLabel_spells] at he
    exact labelSpell_ne_backwriteResume _ he
  · rw [internalLabel_spells,Q6StructuralEvenStoreStart.evenEdge_spell] at he
    have hc := congrArg String.toList he
    rw [OwnedSpellInjChars.labelSpell_eq,String.toList_ofList,String.toList_ofList] at hc
    have hk := congrArg OwnedSpellInj.labelKey hc
    rw [OwnedSpellInj.labelKey_eq,Q6StructuralEvenStoreStart.evenEdge_key] at hk
    rcases internalLabel_idx s b k with h | h <;> omega

/-- Original native occurrence behind an internal face in one actual even station. -/
theorem station_internal_source (s s' : State) (b b' : Bool) (k : Port)
    (m : PhysicalMove 3 String) (hm : m ∈ Q6StructuralEvenStation.stationPiece s' b')
    (d : Direction 3) (hf : m.2 d=some (evenSpell (internalLabel s b k))) :
    ∃ (q : Position 3) (u : PhysicalTile 3 Label),
      ReturnOccurrence s' b' q u ∧ spellTile u=m.2 ∧ u d=some (internalLabel s b k) := by
  simp only [Q6StructuralEvenStation.stationPiece,List.mem_append,or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hn | hmark
    · rcases native_source_cases s' b' q t hn with hr | hn
      · exact ⟨q,t,hr,rfl,typed⟩
      · exact (no_internal_contra s b k t d hn typed).elim
    · split_ifs at hmark
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hmark
        cases he
        exact (no_internal_contra s b k _ d (marker_noInternal (step s' b').2 i) typed).elim
      · simp at hmark
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact (detour_no_internal s b k i d hf).elim
    · simp at hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hg | hfork
    · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
      cases he0; cases he
      exact (no_internal_contra s b k _ d (guide_noInternal s' b' _ i) typed).elim
    · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
      dsimp only at he
      rw [he] at typed
      exact (no_internal_contra s b k _ d (fork_noInternal s' b') typed).elim

/-- Exact original RETURN source, with the query's original state and bit,
inside the actual even station stock. No source census or replacement model. -/
theorem family_internal_source_state (s : State) (b : Bool) (k : Port)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (d : Direction 3) (hf : t d=some (evenSpell (internalLabel s b k))) :
    ∃ (q : Position 3) (u : PhysicalTile 3 Label),
      (q,u) ∈ shiftedReturnPiece false s b ∧
      t=spellTile (nativeReturnTile false s b q u) := by
  obtain ⟨s',b',j,hj,rfl⟩ := (mem_family_iff t).mp ht
  obtain ⟨q,u,hr,he,hu⟩ := station_internal_source s s' b b' k _ (List.getElem_mem hj) d hf
  obtain ⟨hs,hb⟩ := occurrence_state s s' b b' k q u hr d hu
  subst s'; subst b'
  obtain ⟨u0,hm,hpatch⟩ := hr
  exact ⟨q,u0,hm,he.symm.trans (congrArg spellTile hpatch.symm)⟩

/-- The native patch can remove an entrance or add doubleOut, but cannot
create a wrapped north label. Recover its exact unwrapped original face. -/
theorem raw_of_native (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (d : Direction 3) (n : NorthPort)
    (h : nativeReturnTile false s b q t d =
      some (R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped s (.north n))) :
    t d=some (.north n) := by
  exact ReturnSource.raw_of_native s b q t d n h

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre

/-!
Source-only continuation, to concatenate after RETURN and RETURN_KEYS.
Internal family receiver uniqueness for the original even RETURN source.
-/
namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift Q6StructuralStation
open Q6StructuralEvenStation (spellTile evenSpell family)
open Q6StructuralEvenRoute
open ReturnSource

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

/-- An internal path label has only its original receiving source index and
its predecessor's emitting face.  Bridge replacement creates no path label. -/
theorem path_occurrence (s : State) (b : Bool) (k : Nat) (i : PathIndex s b)
    (d : Direction 3)
    (hf : (pathMove s b i).2 d=some (internalLabel s b (.path k))) :
    (i.val=k+1 ∧ d=toward (returnPoint false (step s b).1 i)
      (predecessor false (step s b).1 i)) ∨
    (i.val=k ∧ d=toward (returnPoint false (step s b).1 i)
      (successor false (step s b).1 i)) := by
  have hr := raw_of_native s b _ _ d
    (.returnPath (transition false s b) (k+1)) hf
  dsimp only [shiftedReturnTile,returnTile] at hr
  split_ifs at hr <;> simp_all

theorem bridge_no_path (s : State) (b : Bool) (k : Nat) (d : Direction 3) :
    (bridgeMove s b).2 d ≠ some (internalLabel s b (.path k)) := by
  intro hf
  have hr := raw_of_native s b _ _ d
    (.returnPath (transition false s b) (k+1)) hf
  dsimp only [returnBridge,tile2] at hr
  split_ifs at hr <;> simp_all

/-- Every family receiver of an internal RETURN label is an authentic source
path cell or the authentic inserted bridge of the query's own state and bit. -/
theorem family_internal_cells (s : State) (b : Bool) (k : Port)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (d : Direction 3) (hf : t d=some (evenSpell (internalLabel s b k))) :
    (∃ i : PathIndex s b,t=spellTile (pathMove s b i).2) ∨
      t=spellTile (bridgeMove s b).2 := by
  obtain ⟨q,u,hm,he⟩ := family_internal_source_state s b k t ht d hf
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      exact Or.inl ⟨i,he⟩
    · cases hm
      exact Or.inr he
  · cases hm
    exact Or.inl ⟨i,he⟩

theorem family_path_source (s : State) (b : Bool) (k : Nat)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (d : Direction 3) (hf : t d=some (evenSpell (internalLabel s b (.path k)))) :
    ∃ i : PathIndex s b,t=spellTile (pathMove s b i).2 := by
  rcases family_internal_cells s b (.path k) t ht d hf with hp | hb
  · exact hp
  · rw [hb] at hf
    exact (bridge_no_path s b k d ((spell_face_iff _ _ _).mp hf)).elim

/-- Family-wide uniqueness at every ordinary raw RETURN edge.
The reversed-face requirement removes the emitting predecessor. -/
theorem family_path_unique (s : State) (b : Bool) (i : PathIndex s b)
    (hn : i.val+1<(returnPoints false (step s b).1).length)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t (toward (returnPoint false (step s b).1 i)
        (successor false (step s b).1 i)).opposite=
      some (evenSpell (internalLabel s b (.path i.val)))) :
    t=spellTile (pathMove s b ⟨i.val+1,hn⟩).2 := by
  obtain ⟨j,hj⟩ := family_path_source s b i.val t ht _ hf
  rw [hj] at hf
  have htyped := (spell_face_iff _ _ _).mp hf
  rcases path_occurrence s b i.val j _ htyped with ⟨hv,hd⟩ | ⟨hv,hd⟩
  · have he : j=⟨i.val+1,hn⟩ := Fin.ext hv
    cases he
    exact hj
  · have he : j=i := Fin.ext hv
    subst j
    exact (Direction.opposite_ne_self _ hd).elim

theorem path_bridge_occurrence (s : State) (b : Bool) (v : Bool)
    (i : PathIndex s b) (d : Direction 3)
    (hf : (pathMove s b i).2 d=some (internalLabel s b (.bridge v))) :
    if v then crossesIn false (step s b).1 i=true ∧ d=yp
    else crossesDown false (step s b).1 i=true ∧ d=ym := by
  have hr := raw_of_native s b _ _ d (.bridge (transition false s b) 1 v) hf
  cases v <;> dsimp only [shiftedReturnTile,returnTile] at hr <;>
    split_ifs at hr <;> simp_all

theorem bridge_occurrence (s : State) (b : Bool) (v : Bool) (d : Direction 3)
    (hf : (bridgeMove s b).2 d=some (internalLabel s b (.bridge v))) :
    d=if v then ym else yp := by
  have hr := raw_of_native s b _ _ d (.bridge (transition false s b) 1 v) hf
  cases v <;> dsimp only [returnBridge,tile2] at hr <;>
    split_ifs at hr <;> simp_all

/-- The bridge-in port has one receiver over the complete original even stock. -/
theorem family_bridge_in_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t yp=some (evenSpell (internalLabel s b (.bridge false)))) :
    t=spellTile (bridgeMove s b).2 := by
  rcases family_internal_cells s b (.bridge false) t ht yp hf with ⟨j,hj⟩ | hb
  · rw [hj] at hf
    have hh := path_bridge_occurrence s b false j yp ((spell_face_iff _ _ _).mp hf)
    have hne : yp≠ym := by decide
    exact (hne hh.2).elim
  · exact hb

/-- The bridge-out port has the original next raw index as its unique receiver.
The source crossing indices are proved by arithmetic range isolation. -/
theorem family_bridge_out_unique (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown false (step s b).1 i=true)
    (hn : i.val+1<(returnPoints false (step s b).1).length)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t yp=some (evenSpell (internalLabel s b (.bridge true)))) :
    t=spellTile (pathMove s b ⟨i.val+1,hn⟩).2 := by
  rcases family_internal_cells s b (.bridge true) t ht yp hf with ⟨j,hj⟩ | hb
  · rw [hj] at hf
    have hh := path_bridge_occurrence s b true j yp ((spell_face_iff _ _ _).mp hf)
    have hi := crossing_index (step s b).1 i hc
    have hjv := crossed_index (step s b).1 j hh.1
    have he : j=⟨i.val+1,hn⟩ := by
      apply Fin.ext
      change j.val=i.val+1
      by_cases hw : (step s b).1=true
      · simp only [hw,if_true] at hi hjv
        omega
      · simp only [hw,Bool.false_eq_true,if_false] at hi hjv
        omega
    cases he
    exact hj
  · rw [hb] at hf
    have hd := bridge_occurrence s b true yp ((spell_face_iff _ _ _).mp hf)
    have hne : yp≠ym := by decide
    exact (hne hd).elim


/-- The native entrance patch does not touch either north/south side face. -/
theorem nativeReturn_side (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (d : Direction 3) (hx : d≠xm) (hz : d≠zm) :
    nativeReturnTile false s b q t d=
      (t d).map (R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped s) := by
  cases hs : hasTail s <;> cases ht : t d <;>
    simp [nativeReturnTile,wrapNative,
      R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped,hs,ht,hx,hz]

theorem path_bridge_output (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown false (step s b).1 i=true) :
    (pathMove s b i).2 ym=some (internalLabel s b (.bridge false)) := by
  change nativeReturnTile false s b _ (shiftedReturnTile false s b i) ym=_
  rw [nativeReturn_side s b _ _ ym (by decide) (by decide)]
  have he : shiftedReturnTile false s b i ym=
      some (.north (.bridge (transition false s b) 1 false)) := by
    simp [shiftedReturnTile,hc]
  rw [he]
  rfl

theorem path_bridge_input (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesIn false (step s b).1 i=true) :
    (pathMove s b i).2 yp=some (internalLabel s b (.bridge true)) := by
  change nativeReturnTile false s b _ (shiftedReturnTile false s b i) yp=_
  rw [nativeReturn_side s b _ _ yp (by decide) (by decide)]
  have he : shiftedReturnTile false s b i yp=
      some (.north (.bridge (transition false s b) 1 true)) := by
    simp [shiftedReturnTile,hc,yp,ym]
  rw [he]
  rfl

theorem bridge_input (s : State) (b : Bool) :
    (bridgeMove s b).2 yp=some (internalLabel s b (.bridge false)) := by
  rw [bridge_tile]
  simp only [tile2,if_pos rfl]
  rfl

theorem bridge_output (s : State) (b : Bool) :
    (bridgeMove s b).2 ym=some (internalLabel s b (.bridge true)) := by
  rw [bridge_tile]
  simp only [tile2,show ym≠yp from by decide,if_false,if_pos rfl]
  rfl

theorem family_bridge_in_fibre (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown false (step s b).1 i=true) :
    family.fibre yp (some (evenSpell (internalLabel s b (.bridge false))))=
      {spellTile (bridgeMove s b).2} := by
  ext t
  simp only [Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact family_bridge_in_unique s b t ht hf
  · rintro rfl
    exact ⟨role_mem s b .bridge (bridge_role_mem s b i hc),
      (spell_face_iff _ _ _).mpr (bridge_input s b)⟩

theorem family_bridge_out_fibre (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown false (step s b).1 i=true)
    (hn : i.val+1<(returnPoints false (step s b).1).length) :
    family.fibre yp (some (evenSpell (internalLabel s b (.bridge true))))=
      {spellTile (pathMove s b ⟨i.val+1,hn⟩).2} := by
  ext t
  simp only [Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact family_bridge_out_unique s b i hc hn t ht hf
  · rintro rfl
    exact ⟨role_mem s b (.path ⟨i.val+1,hn⟩) (path_role_mem s b _),
      (spell_face_iff _ _ _).mpr (path_bridge_input s b _
        (crossesIn_next (step s b).1 i hc hn))⟩

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre

/-!
Source-only candidate, not compiler checked, for the original even RETURN→LO0
receiver. Concatenate after ReturnSource.last_direction, with its signature:
(w : Bool) (i : Fin (returnPoints false w).length)
(hi : i.val+1=(returnPoints false w).length) :
toward (returnPoint false w i) (successor false w i)=xp.

The decoder preserves the optional native wrapper and the successor state.
It excludes all nonzero LO indices and all non-even parities. The original
LO source match is proved here; the parent may also use it for source geometry.
-/
namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralStation (wrapNative nativeReturnTile nativeLoTile firstGuideTile
  patchedGuidePiece forkTile)
open Q6StructuralEvenStation (reader native spellTile evenSpell family)
open Q6StructuralEvenRoute
open R5StarQ6EvenStoreReceivers.NativeGeometry (wrapped)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

def northLoKey : NorthPort → Option State
  | .lo false q 0 => some q
  | _ => none

/-- The first component records the authentic optional downDown layer. -/
def loKey : Label → Option (Bool × State)
  | .north n => (northLoKey n).map (fun q => (false,q))
  | .downDown (.north n) => (northLoKey n).map (fun q => (true,q))
  | _ => none

def queryLabel (s : State) (b : Bool) : Label :=
  wrapped s (.north (.lo false (step s b).2 0))

def loFirst (s : State) (b : Bool) : PhysicalMove 3 Label :=
  (pos 5 1 0,tile2 xm (queryLabel s b)
    xp (wrapped s (.north (.lo false (step s b).2 1))))

theorem loFirst_eq (s : State) (b : Bool) :
    loFirst s b=ReturnSource.loFirst s b := rfl

theorem query_key (s : State) (b : Bool) :
    loKey (queryLabel s b)=some (hasTail s,(step s b).2) := by
  cases ht : hasTail s <;> simp [queryLabel,wrapped,ht,loKey,northLoKey]

theorem loFirst_input (s : State) (b : Bool) :
    (loFirst s b).2 xm=some (queryLabel s b) := by
  simp [loFirst,tile2]

/-- The input determines the whole first LO tile, even when source states
share a successor. No original-state injectivity is assumed here. -/
theorem loFirst_eq_of_query (s s' : State) (b b' : Bool)
    (he : queryLabel s' b'=queryLabel s b) : (loFirst s' b').2=(loFirst s b).2 := by
  have hk := congrArg loKey he
  rw [query_key,query_key] at hk
  have heq := Option.some.inj hk
  have ht : hasTail s'=hasTail s := congrArg (fun x : Bool × State => x.1) heq
  have hn := congrArg (fun x : Bool × State => x.2) heq
  change (step s' b').2=(step s b).2 at hn
  simp only [loFirst,queryLabel,wrapped,ht,hn]

def NoLo (t : PhysicalTile 3 Label) : Prop := ∀ d,(t d).bind loKey=none

theorem no_lo_contra (s : State) (b : Bool) (t : PhysicalTile 3 Label)
    (d : Direction 3) (hn : (t d).bind loKey=none)
    (hf : t d=some (queryLabel s b)) : False := by
  rw [hf,Option.bind_some,query_key] at hn
  cases hn

theorem downDown_none (l : Label) (h : loKey l=none) :
    loKey (.downDown l)=none := by
  cases l <;> try rfl
  rename_i n
  cases hn : northLoKey n <;> simp_all [loKey]

theorem wrap_none (s : State) (t : PhysicalTile 3 Label) (d : Direction 3)
    (h : (t d).bind loKey=none) : (wrapNative s t d).bind loKey=none := by
  unfold wrapNative
  split_ifs
  · cases ht : t d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at h
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none l h
  · exact h

theorem wrap_noLo (s : State) (t : PhysicalTile 3 Label) (h : NoLo t) :
    NoLo (wrapNative s t) := by intro d; exact wrap_none s t d (h d)

private theorem rawReader_noLo (s : State) (b : Bool) (r : Role) :
    NoLo (rawTile false s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

private theorem readerTile_noLo (s : State) (b : Bool) (r : Role) :
    NoLo (readerTile false s b r) := by
  intro d
  have hr := rawReader_noLo s b r d
  have hm : ((rawTile false s b r d).map Label.downDown).bind loKey=none := by
    cases ht : rawTile false s b r d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at hr
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none l hr
  unfold readerTile
  split_ifs <;> first | exact hr | exact hm | rfl

theorem reader_noLo (s : State) (b : Bool) (r : Role) : NoLo (reader s b r) := by
  unfold Q6StructuralEvenStation.reader
  split_ifs
  · exact rawReader_noLo s b r
  · exact readerTile_noLo s b r

theorem store_input_noLo (s : State) (b : Bool)
    (r : R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole) :
    loKey (R5StarQ6EvenStoreReceivers.NativeGeometry.inputPort s b r)=none := by
  cases r <;> simp only [R5StarQ6EvenStoreReceivers.NativeGeometry.inputPort,wrapped]
  all_goals split_ifs <;> rfl

theorem store_query_noLo (s : State) (b : Bool)
    (r : R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole) :
    loKey (R5StarQ6EvenStoreReceivers.NativeGeometry.query s b r)=none := by
  cases r <;> simp only [R5StarQ6EvenStoreReceivers.NativeGeometry.query,
    R5StarQ6EvenStoreReceivers.NativeGeometry.inputPort,wrapped]
  all_goals split_ifs <;> rfl

theorem store_role_noLo (s : State) (b : Bool)
    (r : R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole) :
    NoLo (R5StarQ6EvenStoreReceivers.NativeGeometry.tile s b r) := by
  intro d
  unfold R5StarQ6EvenStoreReceivers.NativeGeometry.tile tile2
  split_ifs
  · exact store_input_noLo s b r
  · exact store_query_noLo s b r
  · rfl

theorem double_noLo (s : State) (b : Bool) (i : Fin 28) :
    NoLo (Q6StructuralEvenStation.doubleTile s b i) := by
  intro d
  unfold Q6StructuralEvenStation.doubleTile
  split_ifs <;> rfl

theorem nativeLo_noLo (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : NoLo t) :
    NoLo (nativeLoTile false s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noLo s t ht d

theorem marker_noLo (s : State) (i : Fin 90) :
    NoLo (Q6StructuralTail.markerTile false s i) := by
  intro d
  unfold Q6StructuralTail.markerTile Q6StructuralTail.markerIncoming Q6StructuralTail.markerOutgoing
  split_ifs <;> rfl

theorem guide_noLo (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoLo (firstGuideTile false s b q (Q6StructuralGuide.guideTile false (step s b).2 i)) := by
  intro d
  unfold firstGuideTile Q6StructuralGuide.guideTile
  split_ifs <;> rfl

theorem fork_noLo (s : State) (b : Bool) : NoLo (forkTile false s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

/-- The last RETURN output points east, so it cannot receive its own LO0
output on the west-facing receiving face. All other return labels are paths. -/
theorem returnTile_xm_noLo (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    (returnTile false s b i xm).bind loKey=none := by
  dsimp only [returnTile]
  by_cases hi : xm=toward (returnPoint false (step s b).1 i) (predecessor false (step s b).1 i)
  · simp only [if_pos hi] <;> rfl
  · simp only [if_neg hi]
    by_cases ho : xm=toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i)
    · simp only [if_pos ho]
      by_cases hn : i.val+1<(returnPoints false (step s b).1).length
      · simp only [if_pos hn] <;> rfl
      · have he : i.val+1=(returnPoints false (step s b).1).length := by
          have hb := i.isLt
          omega
        have hd := ReturnSource.last_direction (step s b).1 i he
        exact ((show xm≠xp by decide) (ho.trans hd)).elim
    · simp only [if_neg ho] <;> rfl

theorem shiftedReturn_xm_noLo (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    (shiftedReturnTile false s b i xm).bind loKey=none := by
  simp only [shiftedReturnTile,show ¬xm=ym from by decide,
    show ¬xm=yp from by decide,and_false,if_false]
  exact returnTile_xm_noLo s b i

theorem nativeReturn_xm_noLo (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (t xm).bind loKey=none) :
    (nativeReturnTile false s b q t xm).bind loKey=none := by
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_none s t xm h

theorem returnSource_xm_noLo (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece false s b) :
    (nativeReturnTile false s b q t xm).bind loKey=none := by
  apply nativeReturn_xm_noLo
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact shiftedReturn_xm_noLo s b i
    · cases hm; rfl
  · cases hm; exact shiftedReturn_xm_noLo s b i

/-- The first actual even LO source lies below the north shift and outside
the native LO3 patch. Its original tile is exactly the canonical pair. -/
theorem nativeLo_first (s : State) (b : Bool) :
    nativeLoTile false s b
      (northShift (sourceStoreY (step s b).1) (pos 5 1 0))
      (tile2 xm (.north (.lo false (step s b).2 0))
        xp (.north (.lo false (step s b).2 1))) = (loFirst s b).2 := by
  have hs : northShift (sourceStoreY (step s b).1) (pos 5 1 0)=pos 5 1 0 := by
    cases hw : (step s b).1 <;> rfl
  have hq : pos 5 1 0 ≠ pos 7 1 0 := by
    intro he
    have hc := congrFun he 0
    norm_num [pos] at hc
  rw [hs]
  have away (t : PhysicalTile 3 Label) :
      nativeLoTile false s b (pos 5 1 0) t=wrapNative s t := by
    funext d
    simp [nativeLoTile,hq]
  rw [away,R5StarQ6EvenStoreReceivers.NativeGeometry.wrap_pair]
  rfl

theorem lo_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ shiftedLoTail false s b) :
    nativeLoTile false s b q t=(loFirst s b).2 ∨
      NoLo (nativeLoTile false s b q t) := by
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,List.map_cons,
    List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl (nativeLo_first s b)
  · right
    apply nativeLo_noLo
    intro d
    simp only [tile2]
    split_ifs <;> rfl
  · right
    apply nativeLo_noLo
    intro d
    simp only [tile2]
    split_ifs <;> rfl

/-- Original-source case split. The weaker second branch is deliberately
restricted to xm because RETURN exposes LO0 on its output face xp. -/
theorem native_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ native s b) :
    t=(loFirst s b).2 ∨ (t xm).bind loKey=none := by
  simp only [Q6StructuralEvenStation.native,List.mem_append,or_assoc] at hm
  rcases hm with hr | hs | hd | ht | hl
  · right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_noLo s b r xm
  · right
    obtain ⟨r,hr,rfl⟩ := R5StarQ6EvenStoreReceivers.NativeFibre.store_source_cases s b q t hs
    exact store_role_noLo s b r xm
  · right
    split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact double_noLo s b i xm
    · simp at hd
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    exact returnSource_xm_noLo s b q0 t0 hm
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hl
    cases he
    rcases lo_source_cases s b q0 t0 hm with he | hn
    · exact Or.inl he
    · exact Or.inr (hn xm)

theorem query_spells (s : State) (b : Bool) :
    evenSpell (queryLabel s b)=Q6StructuralSpelling.labelSpell (queryLabel s b) := by
  unfold queryLabel wrapped
  split_ifs <;> rfl

theorem query_idx (s : State) (b : Bool) :
    OwnedSpellInj.labelIdx (queryLabel s b)=0 ∨
    OwnedSpellInj.labelIdx (queryLabel s b)=1 := by
  unfold queryLabel wrapped
  split_ifs <;> simp [OwnedSpellInj.labelIdx]

theorem detour_no_query (s : State) (b : Bool)
    (i : Fin Q6StructuralEvenStation.detour.length) :
    Q6StructuralEvenStation.detourTile i xm ≠ some (evenSpell (queryLabel s b)) := by
  intro hf
  rcases detour_face i xm _ hf with he | he | ⟨n,he⟩
  · rw [query_spells] at he
    exact labelSpell_ne_backwriteIn _ he
  · rw [query_spells] at he
    exact labelSpell_ne_backwriteResume _ he
  · rw [query_spells,Q6StructuralEvenStoreStart.evenEdge_spell] at he
    have hc := congrArg String.toList he
    rw [OwnedSpellInjChars.labelSpell_eq,String.toList_ofList,String.toList_ofList] at hc
    have hk := congrArg OwnedSpellInj.labelKey hc
    rw [OwnedSpellInj.labelKey_eq,Q6StructuralEvenStoreStart.evenEdge_key] at hk
    rcases query_idx s b with h | h <;> omega

theorem native_lo_unique (s s' : State) (b b' : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ native s' b')
    (hf : t xm=some (queryLabel s b)) : t=(loFirst s b).2 := by
  rcases native_source_cases s' b' q t hm with he | hn
  · rw [he,loFirst_input] at hf
    exact he.trans (loFirst_eq_of_query s s' b b' (Option.some.inj hf))
  · exact (no_lo_contra s b t xm hn hf).elim

theorem station_lo_unique (s s' : State) (b b' : Bool)
    (m : PhysicalMove 3 String) (hm : m ∈ Q6StructuralEvenStation.stationPiece s' b')
    (hf : m.2 xm=some (evenSpell (queryLabel s b))) :
    m.2=spellTile (loFirst s b).2 := by
  simp only [Q6StructuralEvenStation.stationPiece,List.mem_append,or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hn | hmark
    · exact congrArg spellTile (native_lo_unique s s' b b' q t hn typed)
    · split_ifs at hmark
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hmark
        cases he
        exact (no_lo_contra s b _ xm (marker_noLo (step s' b').2 i xm) typed).elim
      · simp at hmark
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact (detour_no_query s b i hf).elim
    · simp at hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hg | hfork
    · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
      cases he0; cases he
      exact (no_lo_contra s b _ xm (guide_noLo s' b' _ i xm) typed).elim
    · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
      dsimp only at he
      rw [he] at typed
      exact (no_lo_contra s b _ xm (fork_noLo s' b' xm) typed).elim

/-- Every even-stock receiver of the original RETURN→LO0 output is the
actual first LO tile. Wrapper and successor are recovered from the label. -/
theorem family_lo_unique (s : State) (b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ family.stock)
    (hf : t xm=some (evenSpell (wrapped s (.north (.lo false (step s b).2 0))))) :
    t=spellTile (loFirst s b).2 := by
  obtain ⟨s',b',j,hj,rfl⟩ := (mem_family_iff t).mp ht
  exact station_lo_unique s s' b b' _ (List.getElem_mem hj) hf

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre

/-!
Append after ReturnSource. Source-only/uncompiled RETURN-to-LO source seam.
Pin: xiangyazi24/tile@fcec5af0000dd99161a49e562bf138f7b8282f9d.
-/
namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift Q6StructuralStation
open Q6StructuralEvenStation (spellTile evenSpell)
open Q6StructuralEvenRoute
open ReturnSource
open R5StarQ6EvenStoreReceivers.NativeGeometry (height wrapped pos_eq_iff)

/-- The original shifted/native LO list begins at x=5 with both original labels. -/
theorem native_lo_prefix (s : State) (b : Bool) :
    ∃ rest,(shiftedLoTail false s b).map (fun (q,t) =>
      (q,nativeLoTile false s b q t))=loFirst s b::rest := by
  have firstAway : nativeLoTile false s b (pos 5 1 0)
      (tile2 xm (.north (.lo false (step s b).2 0))
        xp (.north (.lo false (step s b).2 1)))=
      wrapNative s (tile2 xm (.north (.lo false (step s b).2 0))
        xp (.north (.lo false (step s b).2 1))) := by
    funext d
    simp [nativeLoTile,pos_eq_iff]
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,List.map_cons,
    List.map_nil,low_shift,firstAway,R5StarQ6EvenStoreReceivers.NativeGeometry.wrap_pair]
  exact ⟨_,rfl⟩

/-- The actual route suffix after RETURN starts with the original native LO head. -/
theorem after_return_prefix (s : State) (b : Bool) :
    ∃ rest,after s b .ret=spellMove (loFirst s b)::rest := by
  obtain ⟨rest,he⟩ := native_lo_prefix s b
  simp only [after,seg,spellMoves,he,List.map_cons,List.cons_append]
  exact ⟨_,rfl⟩

/-- The exact source cell after the full original RETURN segment. -/
theorem cell_after_return (s : State) (b : Bool) :
    cell s b (segStart s b .ret+(seg s b .ret).length)=spellMove (loFirst s b) := by
  obtain ⟨rest,he⟩ := after_return_prefix s b
  unfold cell segStart
  rw [route_split s b .ret,he,List.getD_eq_getElem?_getD,List.append_assoc,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero] <;> rfl

/-- The successor after every RETURN ordinal, including the last, is an actual cell. -/
theorem return_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i<(seg s b .ret).length) :
    segStart s b .ret+i+1<(route s b).length := by
  obtain ⟨rest,he⟩ := after_return_prefix s b
  have hlen : (route s b).length=(before s b .ret).length+(seg s b .ret).length+
      (rest.length+1) := by
    rw [route_split s b .ret,he]
    simp only [List.length_append,List.length_cons] <;> omega
  dsimp only [segStart]
  omega

theorem after_return_bound (s : State) (b : Bool) :
    segStart s b .ret+(seg s b .ret).length<(route s b).length := by
  obtain ⟨rest,he⟩ := after_return_prefix s b
  rw [route_split s b .ret,he]
  simp only [List.length_append,List.length_cons,segStart]
  omega

theorem lo_start_eq_return_end (s : State) (b : Bool) :
    segStart s b .lo=segStart s b .ret+(seg s b .ret).length := by
  simp only [segStart,before,List.length_append]

theorem lo_first_cell (s : State) (b : Bool) :
    cell s b (segStart s b .lo)=spellMove (loFirst s b) := by
  rw [lo_start_eq_return_end,cell_after_return]

/-- A flatMap of an original finRange preserves a singleton final source block.
The proof is induction on the list producer, not source-index enumeration. -/
theorem finRange_flatMap_suffix {α : Type} : ∀ (n : Nat)
    (f : Fin (n+1) → List α) (a : α),
    f ⟨n,by omega⟩=[a] →
    ∃ pre,(List.finRange (n+1)).flatMap f=pre++[a] := by
  intro n
  induction n with
  | zero =>
    intro f a hf
    refine ⟨[],?_⟩
    have hzero : (⟨0,by omega⟩ : Fin 1)=0 := by apply Fin.ext; rfl
    rw [hzero] at hf
    simpa only [List.finRange_succ,show List.finRange 0=[] from rfl,
      List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append] using hf
  | succ n ih =>
    intro f a hf
    let f' : Fin (n+1) → List α := fun i => f i.succ
    have hf' : f' ⟨n,by omega⟩=[a] := hf
    obtain ⟨pre,he⟩ := ih f' a hf'
    refine ⟨f 0++pre,?_⟩
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    change f 0++(List.finRange (n+1)).flatMap f'=(f 0++pre)++[a]
    rw [he,List.append_assoc]

theorem finRange_flatMap_last {α : Type} (n : Nat)
    (f : Fin n → List α) (a : α) (i : Fin n)
    (hl : i.val+1=n) (hf : f i=[a]) :
    ∃ pre,(List.finRange n).flatMap f=pre++[a] := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have he : i=(⟨n,by omega⟩ : Fin (n+1)) := by
      apply Fin.ext
      change i.val=n
      omega
    rw [he] at hf
    exact finRange_flatMap_suffix n f a hf

/-- The actual final raw RETURN source block has no inserted bridge. -/
theorem return_roles_suffix (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    ∃ pre,roles s b=pre++[ReturnRole.path i] := by
  apply finRange_flatMap_last _ (roleBlock s b) (ReturnRole.path i) i hl
  simp only [roleBlock,last_crossesDown _ i hl,Bool.false_eq_true,if_false]

/-- The full original native RETURN list ends at its original final raw path cell. -/
theorem native_return_suffix (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    ∃ pre,nativeSource s b=pre++[pathMove s b i] := by
  obtain ⟨pre,he⟩ := return_roles_suffix s b i hl
  rw [return_source,he,List.map_append,List.map_cons,List.map_nil]
  exact ⟨pre.map (roleMove s b),rfl⟩

theorem return_segment_suffix (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    ∃ pre,seg s b .ret=pre++[spellMove (pathMove s b i)] := by
  obtain ⟨pre,he⟩ := native_return_suffix s b i hl
  change ∃ pre',(nativeSource s b).map spellMove=pre'++[spellMove (pathMove s b i)]
  rw [he,List.map_append,List.map_cons,List.map_nil]
  exact ⟨pre.map spellMove,rfl⟩

/-- Last original RETURN ordinal, derived from the actual source suffix. -/
theorem last_return_cell (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    cell s b (segStart s b .ret+((seg s b .ret).length-1))=
      spellMove (pathMove s b i) := by
  obtain ⟨pre,he⟩ := return_segment_suffix s b i hl
  have hlen : (seg s b .ret).length=pre.length+1 := by
    rw [he]
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero]
  have hi : (seg s b .ret).length-1<(seg s b .ret).length := by omega
  rw [cell_seg s b .ret _ hi]
  have hm : (seg s b .ret)[(seg s b .ret).length-1]?=
      some (spellMove (pathMove s b i)) := by
    rw [show (seg s b .ret).length-1=pre.length by omega,he,
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] <;> rfl
  rw [List.getElem?_eq_getElem hi] at hm
  exact Option.some.inj hm

/-- The output direction of the last actual RETURN occurrence is xp. -/
theorem last_return_outDir (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    outDir s b (segStart s b .ret+((seg s b .ret).length-1))=xp := by
  have hpos := return_segment_positive s b
  apply outDir_eq
  rw [last_return_cell s b i hl,
    show segStart s b .ret+((seg s b .ret).length-1)+1=
      segStart s b .ret+(seg s b .ret).length by omega,
    cell_after_return]
  exact last_to_lo_geometry s b i hl

/-- A source-only two-block suffix lemma, proved by finRange's list recursion. -/
theorem finRange_flatMap_suffix_two {α : Type} : ∀ (n : Nat)
    (f : Fin (n+2) → List α) (a b : α),
    f ⟨n,by omega⟩=[a] → f ⟨n+1,by omega⟩=[b] →
    ∃ pre,(List.finRange (n+2)).flatMap f=pre++[a,b] := by
  intro n
  induction n with
  | zero =>
    intro f a b ha hb
    refine ⟨[],?_⟩
    have h0 : f 0=[a] := ha
    have h1 : f 1=[b] := hb
    simp [List.finRange_succ,h0,h1]
  | succ n ih =>
    intro f a b ha hb
    let f' : Fin (n+2) → List α := fun i => f i.succ
    have ha' : f' ⟨n,by omega⟩=[a] := ha
    have hb' : f' ⟨n+1,by omega⟩=[b] := hb
    obtain ⟨pre,he⟩ := ih f' a b ha' hb'
    refine ⟨f 0++pre,?_⟩
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    change f 0++(List.finRange (n+2)).flatMap f'=(f 0++pre)++[a,b]
    rw [he,List.append_assoc]

theorem finRange_flatMap_last_two {α : Type} (n : Nat)
    (f : Fin n → List α) (a b : α) (i j : Fin n)
    (hi : i.val+2=n) (hj : j.val+1=n) (ha : f i=[a]) (hb : f j=[b]) :
    ∃ pre,(List.finRange n).flatMap f=pre++[a,b] := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      have hei : i=(⟨n,by omega⟩ : Fin (n+2)) := by
        apply Fin.ext
        change i.val=n
        omega
      have hej : j=(⟨n+1,by omega⟩ : Fin (n+2)) := by
        apply Fin.ext
        change j.val=n+1
        omega
      rw [hei] at ha
      rw [hej] at hb
      exact finRange_flatMap_suffix_two n f a b ha hb

theorem raw_last_positive (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) : 0 < i.val := by
  have hlen : (returnPoints false w).length=(stemPoints w).length+2 := by
    simpa only [List.length_append,List.length_cons,List.length_nil] using
      congrArg List.length (returnPoints_suffix w)
  omega

def previousIndex (s : State) (b : Bool) (i : PathIndex s b) : PathIndex s b :=
  ⟨i.val-1,by have hi := i.isLt; omega⟩

theorem penultimate_point (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    returnPoint false (step s b).1 (previousIndex s b i)=(3,1,0) := by
  have hzero : i.val≠0 := Nat.ne_of_gt (raw_last_positive _ i hl)
  simpa only [predecessor,if_neg hzero,previousIndex] using last_predecessor _ i hl

theorem penultimate_crossesDown (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    crossesDown false (step s b).1 (previousIndex s b i)=false := by
  have hy (w : Bool) : (1 : Int) ≠ sourceStoreY w := by
    cases w <;> norm_num [sourceStoreY]
  simp [crossesDown,penultimate_point s b i hl,hy]

theorem penultimate_position (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    (pathMove s b (previousIndex s b i)).1=pos 3 1 0 := by
  simp only [pathMove,R5StarQ6EvenStoreReceivers.NativeFibre.returnMove,
    penultimate_point s b i hl,height,low_shift]

/-- Both original final path cells survive in order; neither appends a bridge. -/
theorem return_roles_suffix_two (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    ∃ pre,roles s b=pre++
      [ReturnRole.path (previousIndex s b i),ReturnRole.path i] := by
  have hpos := raw_last_positive _ i hl
  apply finRange_flatMap_last_two _ (roleBlock s b) _ _
    (previousIndex s b i) i (by dsimp only [previousIndex]; omega) hl
  · simp only [roleBlock,penultimate_crossesDown s b i hl,Bool.false_eq_true,if_false]
  · simp only [roleBlock,last_crossesDown _ i hl,Bool.false_eq_true,if_false]

theorem return_segment_suffix_two (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    ∃ pre,seg s b .ret=pre++
      [spellMove (pathMove s b (previousIndex s b i)),spellMove (pathMove s b i)] := by
  obtain ⟨pre,he⟩ := return_roles_suffix_two s b i hl
  rw [return_segment,he,List.map_append,List.map_cons,List.map_cons,List.map_nil]
  exact ⟨pre.map (fun r => spellMove (roleMove s b r)),rfl⟩

theorem penultimate_return_cell (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    cell s b (segStart s b .ret+((seg s b .ret).length-2))=
      spellMove (pathMove s b (previousIndex s b i)) := by
  obtain ⟨pre,he⟩ := return_segment_suffix_two s b i hl
  have hlen : (seg s b .ret).length=pre.length+2 := by
    rw [he]
    simp only [List.length_append,List.length_cons,List.length_nil]
  have hi : (seg s b .ret).length-2<(seg s b .ret).length := by omega
  rw [cell_seg s b .ret _ hi]
  have hm : (seg s b .ret)[(seg s b .ret).length-2]?=
      some (spellMove (pathMove s b (previousIndex s b i))) := by
    rw [show (seg s b .ret).length-2=pre.length by omega,he,
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] <;> rfl
  rw [List.getElem?_eq_getElem hi] at hm
  exact Option.some.inj hm

/-- The input of the actual last RETURN cell is the authentic prior xp edge's opposite. -/
theorem last_return_inDir (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    inDir s b (segStart s b .ret+((seg s b .ret).length-1))=xm := by
  obtain ⟨pre,he⟩ := return_segment_suffix_two s b i hl
  have hlen : 2≤(seg s b .ret).length := by
    rw [he]
    simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
  have hp : nbr (cell s b (segStart s b .ret+((seg s b .ret).length-2))).1 xp=
      (cell s b (segStart s b .ret+((seg s b .ret).length-2)+1)).1 := by
    rw [penultimate_return_cell s b i hl,
      show segStart s b .ret+((seg s b .ret).length-2)+1=
        segStart s b .ret+((seg s b .ret).length-1) by omega,last_return_cell s b i hl]
    change nbr (pathMove s b (previousIndex s b i)).1 xp=(pathMove s b i).1
    rw [penultimate_position s b i hl,last_position s b i hl] <;> decide
  have hd := outDir_eq hp
  rw [show segStart s b .ret+((seg s b .ret).length-1)=
    (segStart s b .ret+((seg s b .ret).length-2))+1 by omega]
  change (outDir s b (segStart s b .ret+((seg s b .ret).length-2))).opposite=xm
  rw [hd] <;> rfl

/-- The final RETURN cell has only its authentic chronological input/output. -/
theorem last_return_two_face_support (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    ∀ d,(cell s b (segStart s b .ret+((seg s b .ret).length-1))).2 d≠none →
      d=inDir s b (segStart s b .ret+((seg s b .ret).length-1)) ∨
      d=outDir s b (segStart s b .ret+((seg s b .ret).length-1)) := by
  intro d hd
  rw [last_return_cell s b i hl] at hd
  have ht : (pathMove s b i).2 d≠none := (spellTile_blank _ _).not.mp hd
  rw [last_tile s b i hl] at ht
  by_cases hin : d=xm
  · left
    rw [last_return_inDir s b i hl]
    exact hin
  · right
    rw [last_return_outDir s b i hl]
    by_contra hout
    simp [tile2,hin,hout] at ht

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit

namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation (spellTile evenSpell)
open Q6StructuralEvenRoute
open OwnedFrame (turnJ turnJ_opp tile_face)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

/-- A move of any original source segment belongs to the original even family. -/
theorem segment_move_mem (s : State) (b : Bool) (X : Seg)
    (m : PhysicalMove 3 String) (hm : m ∈ seg s b X) :
    m.2 ∈ Q6StructuralEvenStation.family.stock := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
  have hc := cell_mem s b (segStart s b X + i) (segStart_le s b X i hi)
  rw [cell_seg s b X i hi, he] at hc
  exact hc

/-- The actual original RETURN role, with its native patch and both faces. -/
theorem return_role_mem (s : State) (b : Bool) (r : ReturnSource.ReturnRole s b)
    (hr : r ∈ ReturnSource.roles s b) :
    spellTile (ReturnSource.roleMove s b r).2 ∈ Q6StructuralEvenStation.family.stock := by
  apply segment_move_mem s b .ret (ReturnSource.spellMove (ReturnSource.roleMove s b r))
  rw [ReturnSource.return_segment]
  exact List.mem_map.mpr ⟨r, hr, rfl⟩

theorem return_path_mem (s : State) (b : Bool) (i : ReturnSource.PathIndex s b) :
    spellTile (ReturnSource.pathMove s b i).2 ∈ Q6StructuralEvenStation.family.stock :=
  return_role_mem s b (.path i) (ReturnSource.path_role_mem s b i)

/-- The original last raw source index exists in every written-bit branch. -/
def lastReturnIndex (s : State) (b : Bool) : ReturnSource.PathIndex s b :=
  ⟨(Q6StructuralNativeReturn.returnPoints false (step s b).1).length - 1, by
    have h := R5StarQ6EvenStoreReceivers.NativeGeometry.return_count_pos (step s b).1
    omega⟩

theorem lastReturnIndex_spec (s : State) (b : Bool) :
    (lastReturnIndex s b).val + 1 =
      (Q6StructuralNativeReturn.returnPoints false (step s b).1).length := by
  have h := R5StarQ6EvenStoreReceivers.NativeGeometry.return_count_pos (step s b).1
  dsimp only [lastReturnIndex]
  omega

/-- Whole-star receiver of the authentic last RETURN port. The original
successor and optional wrapper are retained, without source-state injectivity. -/
theorem last_return_label_receiver (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn xp).opposite =
      some (FrozenFrames.label turn (evenSpell (Transfer.label s b .lo)))) :
    u = FrozenFrames.tile turn (cell s b (segStart s b .lo)).2 := by
  rw [ReturnExit.lo_first_cell]
  apply Transfer.receiver turn s b .lo
    (spellTile (ReturnSource.pathMove s b (lastReturnIndex s b)).2)
    (spellTile (ReturnSource.loFirst s b).2) xp
    (return_path_mem s b (lastReturnIndex s b))
  · exact (spell_face_iff _ _ _).mpr
      (ReturnSource.last_output s b (lastReturnIndex s b) (lastReturnIndex_spec s b))
  · intro y hy hface
    exact ReturnLoFibre.family_lo_unique s b y hy hface
  · exact hu
  · exact hf

/-- Actual source label/output form of the last original RETURN occurrence. -/
theorem last_return_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b
        (segStart s b .ret + ((seg s b .ret).length - 1)))).opposite =
      ((cell s b (segStart s b .ret + ((seg s b .ret).length - 1))).2
        (outDir s b (segStart s b .ret + ((seg s b .ret).length - 1)))).map
          (FrozenFrames.label turn)) :
    u = FrozenFrames.tile turn (cell s b (segStart s b .lo)).2 := by
  have hf' : u (turnJ turn xp).opposite =
      some (FrozenFrames.label turn (evenSpell (Transfer.label s b .lo))) := by
    simpa only [ReturnExit.last_return_outDir s b (lastReturnIndex s b)
        (lastReturnIndex_spec s b),
      ReturnExit.last_return_cell s b (lastReturnIndex s b) (lastReturnIndex_spec s b),
      ReturnSource.spellMove, spellTile_face,
      ReturnSource.last_output s b (lastReturnIndex s b) (lastReturnIndex_spec s b),
      Option.map_some,Transfer.label] using hf
  exact last_return_label_receiver turn s b u hu hf'

/-- The final RETURN successor index is exactly the first original LO index. -/
theorem last_return_next_index (s : State) (b : Bool) :
    segStart s b .ret + ((seg s b .ret).length - 1) + 1 = segStart s b .lo := by
  have hp := return_segment_positive s b
  rw [ReturnExit.lo_start_eq_return_end]
  omega

theorem last_return_two_face_support (s : State) (b : Bool) :
    ∀ d, (cell s b (segStart s b .ret + ((seg s b .ret).length - 1))).2 d ≠ none →
      d = inDir s b (segStart s b .ret + ((seg s b .ret).length - 1)) ∨
      d = outDir s b (segStart s b .ret + ((seg s b .ret).length - 1)) :=
  ReturnExit.last_return_two_face_support s b (lastReturnIndex s b) (lastReturnIndex_spec s b)

/-- Full positive-contact split at the actual last RETURN occurrence. -/
theorem last_return_positive_contact (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn
        (cell s b (segStart s b .ret + ((seg s b .ret).length - 1))).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .ret + ((seg s b .ret).length - 1))) ∨
      (u = FrozenFrames.tile turn (cell s b (segStart s b .lo)).2 ∧
        e.opposite = turnJ turn (inDir s b (segStart s b .lo))) := by
  have h := Transfer.positive_contact turn s b
    (segStart s b .ret + ((seg s b .ret).length - 1))
    (last_return_two_face_support s b)
    (fun v hv hface => by
      rw [last_return_next_index]
      exact last_return_output_receiver turn s b v hv hface)
    u e hu hp
  simpa only [last_return_next_index] using h

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers

/-! Source-only ordinary RETURN geometry, after ReturnSource. Uncompiled. -/
namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift Q6StructuralStation
open Q6StructuralEvenStation (spellTile evenSpell)
open Q6StructuralEvenRoute
open R5StarQ6EvenStoreReceivers.NativeGeometry (height wrapped)
open ReturnSource

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

def rise (w : Bool) : Nat := if w then 2 else 0

def point (w : Bool) (n : Nat) : Pt :=
  if n≤rise w then (3,sourceStoreY w+(n:Int),0)
  else if n≤rise w+3 then (3,18,(n:Int)-(rise w:Int))
  else if n≤rise w+20 then (3,21+(rise w:Int)-(n:Int),3)
  else if n≤rise w+23 then (3,1,(rise w:Int)+23-(n:Int))
  else (4,1,0)

theorem length_eq (w : Bool) : (returnPoints false w).length=rise w+25 := by
  cases w <;> simp [returnPoints,evenReturnPoints,rise]

theorem prefix_length_eq (w : Bool) : (prefixPoints w).length=rise w+4 := by
  cases w <;> simp [prefixPoints,rise]

/-- Only the short literal corner blocks are split. The seventeen-cell
straight section is handled by its arbitrary source range index. -/
theorem point_eq (w : Bool) (i : Fin (returnPoints false w).length) :
    returnPoint false w i=point w i.val := by
  rcases i with ⟨n,hn⟩
  apply Option.some.inj
  change some ((returnPoints false w)[n]'hn)=some (point w n)
  rw [← List.getElem?_eq_getElem hn,returnPoints_sections_nat,List.append_assoc]
  by_cases hp : n<(prefixPoints w).length
  · rw [List.getElem?_append_left hp,List.getElem?_eq_getElem hp]
    apply congrArg some
    cases w with
    | false =>
      have hc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by
        simp only [prefix_length_eq,rise,Bool.false_eq_true,if_false] at hp
        omega
      rcases hc with rfl | rfl | rfl | rfl <;>
        simp [prefixPoints,point,rise,sourceStoreY]
    | true =>
      have hc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by
        simp only [prefix_length_eq,rise,if_true] at hp
        omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [prefixPoints,point,rise,sourceStoreY]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hp)]
    by_cases hm : n-(prefixPoints w).length<17
    · have hm' : n-(prefixPoints w).length <
          ((List.range 17).map (fun (k : Nat) => ((3:Int),17-(k:Int),(3:Int)))).length := by
        simpa only [List.length_map,List.length_range] using hm
      rw [List.getElem?_append_left hm',List.getElem?_eq_getElem hm']
      apply congrArg some
      simp only [List.getElem_map,List.getElem_range,prefix_length_eq]
      have hlo : rise w+4≤n := by rw [prefix_length_eq] at hp; omega
      have hhi : n≤rise w+20 := by rw [prefix_length_eq] at hm; omega
      have h0 : ¬n≤rise w := by omega
      have h1 : ¬n≤rise w+3 := by omega
      simp only [point,h0,h1,hhi,if_false,if_true]
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · dsimp only
          omega
        · rfl
    · have hm' : ((List.range 17).map
          (fun (k : Nat) => ((3:Int),17-(k:Int),(3:Int)))).length ≤ n-(prefixPoints w).length := by
        simpa only [List.length_map,List.length_range] using Nat.le_of_not_gt hm
      rw [List.getElem?_append_right hm']
      simp only [List.length_map,List.length_range,prefix_length_eq]
      have hlo : rise w+21≤n := by rw [prefix_length_eq] at hp hm; omega
      have hhi : n<rise w+25 := by simpa only [length_eq] using hn
      have hc : n=rise w+21 ∨ n=rise w+22 ∨ n=rise w+23 ∨ n=rise w+24 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;>
        cases w <;> simp [lowPoints,point,rise,sourceStoreY]

def rawOut (w : Bool) (n : Nat) : Direction 3 :=
  if n<rise w then yp else if n<rise w+3 then zp
  else if n<rise w+20 then ym else if n<rise w+23 then zm else xp

/-- Raw source successor and predecessor use the very same original indices. -/
theorem predecessor_next (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) :
    predecessor false w ⟨i.val+1,hn⟩=returnPoint false w i := by
  simp only [predecessor,Nat.add_eq_zero_iff,one_ne_zero,and_false,if_false]
  congr 1

/-- The two raw faces on an ordinary edge are genuinely opposite. -/
theorem raw_direction_opposite (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) :
    (toward (returnPoint false w i) (successor false w i)).opposite=
      toward (returnPoint false w ⟨i.val+1,hn⟩)
        (predecessor false w ⟨i.val+1,hn⟩) := by
  rw [predecessor_next w i hn]
  simp only [successor,dif_pos hn,point_eq,Fin.val_mk]
  have hb : i.val<rise w+24 := by have hlen := length_eq w; omega
  have hy : sourceStoreY w+(rise w:Int)=18 := by cases w <;> simp [sourceStoreY,rise]
  unfold point
  split_ifs <;> try omega
  all_goals simp only [toward]
  all_goals split_ifs <;>
    simp [xp,xm,yp,ym,zp,zm,Direction.opposite,AxisSign.opposite] <;> omega

/-- Ordinary raw source positions are neighboring lattice cells. -/
theorem raw_geometry (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) :
    let q := returnPoint false w i
    let r := returnPoint false w ⟨i.val+1,hn⟩
    nbr (pos q.1 q.2.1 q.2.2) (toward q r)=pos r.1 r.2.1 r.2.2 := by
  have hb : i.val<rise w+24 := by have hlen := length_eq w; omega
  have hy : sourceStoreY w+(rise w:Int)=18 := by cases w <;> simp [sourceStoreY,rise]
  simp only [point_eq,Fin.val_mk]
  unfold point
  split_ifs <;> try omega
  all_goals simp only [toward]
  all_goals split_ifs <;> try omega
  all_goals (ext axis; fin_cases axis <;>
    simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
      xp,xm,yp,ym,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)

/-- No ordinary edge arrives through the bridge's replaced input. -/
theorem successor_not_crossed (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) (hc : crossesDown false w i=false) :
    crossesIn false w ⟨i.val+1,hn⟩=false := by
  simpa only [crossesIn,crossesDown,successor,dif_pos hn,predecessor_next w i hn,
    and_comm] using hc

/-- The outgoing bridge edit never removes its own cell's original input. -/
theorem crossing_input_ne (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true) :
    toward (returnPoint false w i) (predecessor false w i) ≠ ym := by
  have hv := crossing_index w i hc
  rcases i with ⟨n,hn⟩
  cases w <;> simp only [Bool.false_eq_true,if_false,if_true] at hv
  · subst n
    simp [predecessor,point_eq,point,rise,toward,sourceStoreY,ym,zm,yp]
  · subst n
    simp [predecessor,point_eq,point,rise,toward,sourceStoreY,ym,yp,zm]

theorem shifted_input (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesIn false (step s b).1 i=false) :
    shiftedReturnTile false s b i
      (toward (returnPoint false (step s b).1 i) (predecessor false (step s b).1 i))=
      some (.north (.returnPath (transition false s b) i.val)) := by
  have hout : ¬(crossesDown false (step s b).1 i=true ∧
      toward (returnPoint false (step s b).1 i) (predecessor false (step s b).1 i)=ym) := by
    rintro ⟨hd,he⟩
    exact crossing_input_ne _ i hd he
  simp [shiftedReturnTile,hout,hc,returnTile]

/-- The entire native patch is inactive away from source index zero. -/
theorem native_path_away (s : State) (b : Bool) (i : PathIndex s b) (hi : i.val≠0) :
    (pathMove s b i).2=wrapNative s (shiftedReturnTile false s b i) := by
  apply native_return_away
  intro hq
  exact hi (return_first_index (step s b).1 i hq)

/-- The actual next native RETURN tile accepts every ordinary internal path port. -/
theorem ordinary_edge_input (s : State) (b : Bool) (i : PathIndex s b)
    (hn : i.val+1<(returnPoints false (step s b).1).length)
    (hc : crossesDown false (step s b).1 i=false) :
    (pathMove s b ⟨i.val+1,hn⟩).2
      (toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i)).opposite=
      some (wrapped s (.north (.returnPath (transition false s b) (i.val+1)))) := by
  rw [raw_direction_opposite _ i hn,native_path_away s b ⟨i.val+1,hn⟩ (by change i.val+1≠0; omega)]
  have hf := shifted_input s b ⟨i.val+1,hn⟩ (successor_not_crossed _ i hn hc)
  cases ht : hasTail s <;> simp [wrapNative,wrapped,ht,hf]


/-- An ordinary edge stays on one side of the source's north-shift threshold. -/
theorem same_shift_band (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) (hc : crossesDown false w i=false) :
    (sourceStoreY w≤(returnPoint false w i).2.1) ↔
      sourceStoreY w≤(returnPoint false w ⟨i.val+1,hn⟩).2.1 := by
  have hb : i.val<rise w+24 := by have hlen := length_eq w; omega
  have hy : sourceStoreY w+(rise w:Int)=18 := by cases w <;> simp [sourceStoreY,rise]
  have hlo : 1<sourceStoreY w := by cases w <;> simp [sourceStoreY]
  have hnc : ¬((point w i.val).2.1=sourceStoreY w ∧
      (point w (i.val+1)).2.1=sourceStoreY w-1) := by
    intro he
    have ht : crossesDown false w i=true := by
      simpa only [crossesDown,successor,dif_pos hn,point_eq,decide_eq_true_eq] using he
    rw [hc] at ht
    cases ht
  simp only [point_eq,Fin.val_mk]
  unfold point at hnc ⊢
  split_ifs at hnc ⊢ <;> dsimp only at hnc ⊢ <;> omega

/-- Equal north-shift decisions commute with any one-step lattice translation. -/
theorem shift_geometry (y : Int) (p q : Pt) (d : Direction 3)
    (hgeo : nbr (pos p.1 p.2.1 p.2.2) d=pos q.1 q.2.1 q.2.2)
    (hband : (y≤p.2.1) ↔ y≤q.2.1) :
    nbr (northShift y (pos p.1 p.2.1 p.2.2)) d=
      northShift y (pos q.1 q.2.1 q.2.2) := by
  have h0 := congrFun hgeo 0
  have h1 := congrFun hgeo 1
  have h2 := congrFun hgeo 2
  by_cases hp : y≤p.2.1
  · have hq : y≤q.2.1 := hband.mp hp
    ext axis; fin_cases axis <;>
      simp [nbr,Position.translate,northShift,pos,hp,hq] at h0 h1 h2 ⊢ <;> omega
  · have hq : ¬y≤q.2.1 := fun h => hp (hband.mpr h)
    ext axis; fin_cases axis <;>
      simp [nbr,Position.translate,northShift,pos,hp,hq] at h0 h1 h2 ⊢ <;> omega

/-- The actual shifted/native placements are adjacent across every ordinary edge. -/
theorem ordinary_geometry (s : State) (b : Bool) (i : PathIndex s b)
    (hn : i.val+1<(returnPoints false (step s b).1).length)
    (hc : crossesDown false (step s b).1 i=false) :
    nbr (pathMove s b i).1
      (toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i))=
      (pathMove s b ⟨i.val+1,hn⟩).1 := by
  simp only [pathMove,R5StarQ6EvenStoreReceivers.NativeFibre.returnMove,height,
    successor,dif_pos hn]
  exact shift_geometry _ _ _ _ (raw_geometry _ i hn) (same_shift_band _ i hn hc)


theorem crossing_direction (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true) :
    toward (returnPoint false w i) (successor false w i)=ym := by
  have hv := crossing_index w i hc
  rcases i with ⟨n,hn⟩
  cases w <;> simp only [Bool.false_eq_true,if_false,if_true] at hv
  · subst n
    simp [successor,point_eq,point,rise,length_eq,toward,sourceStoreY]
  · subst n
    simp [successor,point_eq,point,rise,length_eq,toward,sourceStoreY]

theorem crossed_direction (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesIn false w i=true) :
    toward (returnPoint false w i) (predecessor false w i)=yp := by
  have hv := crossed_index w i hc
  rcases i with ⟨n,hn⟩
  cases w <;> simp only [Bool.false_eq_true,if_false,if_true] at hv
  · subst n
    simp [predecessor,point_eq,point,rise,toward,sourceStoreY]
  · subst n
    simp [predecessor,point_eq,point,rise,toward,sourceStoreY]

theorem shifted_support (s : State) (b : Bool) (i : PathIndex s b) (d : Direction 3)
    (hd : shiftedReturnTile false s b i d≠none) :
    d=toward (returnPoint false (step s b).1 i) (predecessor false (step s b).1 i) ∨
    d=toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i) := by
  by_cases ho : crossesDown false (step s b).1 i=true ∧ d=ym
  · exact Or.inr (ho.2.trans (crossing_direction _ i ho.1).symm)
  by_cases hi : crossesIn false (step s b).1 i=true ∧ d=yp
  · exact Or.inl (hi.2.trans (crossed_direction _ i hi.1).symm)
  have hr : returnTile false s b i d≠none := by
    simpa only [shiftedReturnTile,ho,hi,if_false] using hd
  by_cases hin : d=toward (returnPoint false (step s b).1 i)
      (predecessor false (step s b).1 i)
  · exact Or.inl hin
  by_cases hout : d=toward (returnPoint false (step s b).1 i)
      (successor false (step s b).1 i)
  · exact Or.inr hout
  · simp only [returnTile,hin,hout,if_false] at hr
    exact (hr rfl).elim

theorem wrap_nonblank (s : State) (t : PhysicalTile 3 Label) (d : Direction 3)
    (hd : wrapNative s t d≠none) : t d≠none := by
  intro he
  cases ht : hasTail s <;> simp [wrapNative,ht,he] at hd

def sourceInput (s : State) (b : Bool) (i : PathIndex s b) : Direction 3 :=
  if i.val=0 ∧ hasTail s=true then zm
  else toward (returnPoint false (step s b).1 i) (predecessor false (step s b).1 i)

theorem raw_first_input (w : Bool) (i : Fin (returnPoints false w).length) (hi : i.val=0) :
    toward (returnPoint false w i) (predecessor false w i)=xm := by
  simp [predecessor,point_eq,point,hi,toward]

theorem zero_site (s : State) (b : Bool) (i : PathIndex s b) (hi : i.val=0) :
    (pathMove s b i).1=returnSite s b := by
  have he : i=(⟨0,R5StarQ6EvenStoreReceivers.NativeGeometry.return_count_pos _⟩ : PathIndex s b) :=
    Fin.ext hi
  subst i
  exact R5StarQ6EvenStoreReceivers.NativeGeometry.returnFirst_position s b

/-- Native support keeps the first tail input edit and all bridge face edits. -/
theorem native_path_support (s : State) (b : Bool) (i : PathIndex s b) (d : Direction 3)
    (hd : (pathMove s b i).2 d≠none) :
    d=sourceInput s b i ∨
      d=toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i) := by
  let q := (pathMove s b i).1
  have htile : (pathMove s b i).2=nativeReturnTile false s b q (shiftedReturnTile false s b i) := rfl
  rw [htile] at hd
  by_cases hq : q=returnSite s b
  · have hi : i.val=0 := return_first_index (step s b).1 i hq
    by_cases ht : hasTail s=true
    · by_cases hz : d=zm
      · left
        simpa [sourceInput,hi,ht] using hz
      · have hx : d≠xm := by
          intro he
          simp [nativeReturnTile,ht,hq,he] at hd
        have hw : wrapNative s (shiftedReturnTile false s b i) d≠none := by
          simpa [nativeReturnTile,ht,hq,hz,hx] using hd
        rcases shifted_support s b i d (wrap_nonblank s _ d hw) with hin | hout
        · rw [raw_first_input _ i hi] at hin
          exact (hx hin).elim
        · exact Or.inr hout
    · have hw : wrapNative s (shiftedReturnTile false s b i) d≠none := by
        simpa [nativeReturnTile,ht] using hd
      rcases shifted_support s b i d (wrap_nonblank s _ d hw) with hin | hout
      · left
        simpa [sourceInput,ht] using hin
      · exact Or.inr hout
  · have hi : i.val≠0 := fun hi => hq (zero_site s b i hi)
    rw [native_return_away s b q _ hq] at hd
    rcases shifted_support s b i d (wrap_nonblank s _ d hd) with hin | hout
    · left
      simpa only [sourceInput,hi,false_and,if_false] using hin
    · exact Or.inr hout


/-- Classify a single internal edge before comparing the two incident faces.
This keeps proof search to two adjacent points rather than three points at once. -/
private theorem raw_out_internal (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) :
    toward (returnPoint false w i) (successor false w i)=rawOut w i.val := by
  have hb : i.val<rise w+24 := by have hlen := length_eq w; omega
  have hy : sourceStoreY w+(rise w:Int)=18 := by cases w <;> simp [sourceStoreY,rise]
  rw [successor,dif_pos hn]
  simp only [point_eq,Fin.val_mk]
  -- Select both point branches with explicit facts before exposing toward.
  -- Only the three junctions need separate cases within an outgoing band.
  by_cases h0 : i.val<rise w
  · have hp0 : i.val≤rise w := by omega
    have hq0 : i.val+1≤rise w := by omega
    simp only [rawOut,if_pos h0]
    simp only [point,if_pos hp0,if_pos hq0] <;>
      simp only [toward] <;> split_ifs <;> (first | rfl | omega)
  by_cases h1 : i.val<rise w+3
  · simp only [rawOut,if_neg h0,if_pos h1]
    have hq0 : ¬i.val+1≤rise w := by omega
    have hq1 : i.val+1≤rise w+3 := by omega
    by_cases he : i.val=rise w
    · have hp0 : i.val≤rise w := by omega
      simp only [point,if_pos hp0,if_neg hq0,if_pos hq1] <;>
        simp only [toward] <;> split_ifs <;> (first | rfl | omega)
    · have hp0 : ¬i.val≤rise w := by omega
      have hp1 : i.val≤rise w+3 := by omega
      simp only [point,if_neg hp0,if_pos hp1,if_neg hq0,if_pos hq1] <;>
        simp only [toward] <;> split_ifs <;> (first | rfl | omega)
  by_cases h2 : i.val<rise w+20
  · simp only [rawOut,if_neg h0,if_neg h1,if_pos h2]
    have hp0 : ¬i.val≤rise w := by omega
    have hq0 : ¬i.val+1≤rise w := by omega
    have hq1 : ¬i.val+1≤rise w+3 := by omega
    have hq2 : i.val+1≤rise w+20 := by omega
    by_cases he : i.val=rise w+3
    · have hp1 : i.val≤rise w+3 := by omega
      simp only [point,if_neg hp0,if_pos hp1,
        if_neg hq0,if_neg hq1,if_pos hq2] <;>
        simp only [toward] <;> split_ifs <;> (first | rfl | omega)
    · have hp1 : ¬i.val≤rise w+3 := by omega
      have hp2 : i.val≤rise w+20 := by omega
      simp only [point,if_neg hp0,if_neg hp1,if_pos hp2,
        if_neg hq0,if_neg hq1,if_pos hq2] <;>
        simp only [toward] <;> split_ifs <;> (first | rfl | omega)
  by_cases h3 : i.val<rise w+23
  · simp only [rawOut,if_neg h0,if_neg h1,if_neg h2,if_pos h3]
    have hp0 : ¬i.val≤rise w := by omega
    have hp1 : ¬i.val≤rise w+3 := by omega
    have hq0 : ¬i.val+1≤rise w := by omega
    have hq1 : ¬i.val+1≤rise w+3 := by omega
    have hq2 : ¬i.val+1≤rise w+20 := by omega
    have hq3 : i.val+1≤rise w+23 := by omega
    by_cases he : i.val=rise w+20
    · have hp2 : i.val≤rise w+20 := by omega
      simp only [point,if_neg hp0,if_neg hp1,if_pos hp2,
        if_neg hq0,if_neg hq1,if_neg hq2,if_pos hq3] <;>
        simp only [toward] <;> split_ifs <;> (first | rfl | omega)
    · have hp2 : ¬i.val≤rise w+20 := by omega
      have hp3 : i.val≤rise w+23 := by omega
      simp only [point,if_neg hp0,if_neg hp1,if_neg hp2,if_pos hp3,
        if_neg hq0,if_neg hq1,if_neg hq2,if_pos hq3] <;>
        simp only [toward] <;> split_ifs <;> (first | rfl | omega)
  · simp only [rawOut,if_neg h0,if_neg h1,if_neg h2,if_neg h3]
    have hp0 : ¬i.val≤rise w := by omega
    have hp1 : ¬i.val≤rise w+3 := by omega
    have hp2 : ¬i.val≤rise w+20 := by omega
    have hp3 : i.val≤rise w+23 := by omega
    have hq0 : ¬i.val+1≤rise w := by omega
    have hq1 : ¬i.val+1≤rise w+3 := by omega
    have hq2 : ¬i.val+1≤rise w+20 := by omega
    have hq3 : ¬i.val+1≤rise w+23 := by omega
    simp only [point,if_neg hp0,if_neg hp1,if_neg hp2,if_pos hp3,
      if_neg hq0,if_neg hq1,if_neg hq2,if_neg hq3] <;>
      simp only [toward] <;> split_ifs <;> (first | rfl | omega)

/-- Consecutive source bands never make an immediate reversal. -/
private theorem rawOut_previous_ne (w : Bool) (n : Nat) (hn : 0<n) :
    (rawOut w (n-1)).opposite ≠ rawOut w n := by
  unfold rawOut
  split_ifs <;>
    simp [xp,xm,yp,ym,zp,zm,Direction.opposite,AxisSign.opposite] <;> omega

theorem raw_turns (w : Bool) (i : Fin (returnPoints false w).length) :
    toward (returnPoint false w i) (predecessor false w i) ≠
      toward (returnPoint false w i) (successor false w i) := by
  by_cases hz : i.val=0
  · rw [raw_first_input w i hz]
    have hn : i.val+1<(returnPoints false w).length := by
      have hlen := length_eq w
      omega
    rw [raw_out_internal w i hn]
    cases w <;> simp [rawOut,rise,hz,xm,yp,zp]
  by_cases hn : i.val+1<(returnPoints false w).length
  · have hp : i.val-1<(returnPoints false w).length := by have hi := i.isLt; omega
    let j : Fin (returnPoints false w).length := ⟨i.val-1,hp⟩
    have hj : j.val+1<(returnPoints false w).length := by
      dsimp only [j]
      have hi := i.isLt
      omega
    have hij : (⟨j.val+1,hj⟩ : Fin (returnPoints false w).length)=i := by
      apply Fin.ext
      dsimp only [j]
      omega
    have hreverse := raw_direction_opposite w j hj
    rw [hij,raw_out_internal w j hj] at hreverse
    rw [←hreverse,raw_out_internal w i hn]
    exact rawOut_previous_ne w i.val (by omega)
  · have hl : i.val+1=(returnPoints false w).length := by have hi := i.isLt; omega
    rw [last_point w i hl,last_predecessor w i hl,last_successor w i hl]
    simp [toward,xp,xm]

theorem crossed_output_ne (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesIn false w i=true) :
    toward (returnPoint false w i) (successor false w i) ≠ yp := by
  have hv := crossed_index w i hc
  rcases i with ⟨n,hn⟩
  cases w <;> simp only [Bool.false_eq_true,if_false,if_true] at hv
  · subst n
    simp [successor,point_eq,point,rise,length_eq,toward,sourceStoreY,ym,yp]
  · subst n
    simp [successor,point_eq,point,rise,length_eq,toward,sourceStoreY,ym,yp]

theorem first_output_safe (w : Bool) (i : Fin (returnPoints false w).length) (hz : i.val=0) :
    toward (returnPoint false w i) (successor false w i) ≠ xm ∧
    toward (returnPoint false w i) (successor false w i) ≠ zm := by
  have hn : i.val+1<(returnPoints false w).length := by
    have hlen := length_eq w
    omega
  rw [raw_out_internal w i hn]
  cases w <;> simp [rawOut,rise,hz,xm,yp,zm,zp]

/-- The actual ordinary emitting tile retains the exact wrapped raw path label. -/
theorem ordinary_edge_output (s : State) (b : Bool) (i : PathIndex s b)
    (hn : i.val+1<(returnPoints false (step s b).1).length)
    (hc : crossesDown false (step s b).1 i=false) :
    (pathMove s b i).2
      (toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i))=
      some (wrapped s (.north (.returnPath (transition false s b) (i.val+1)))) := by
  let d := toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i)
  have hi : ¬(crossesIn false (step s b).1 i=true ∧ d=yp) := by
    rintro ⟨h,he⟩
    exact crossed_output_ne _ i h he
  have hraw : returnTile false s b i d=
      some (.north (.returnPath (transition false s b) (i.val+1))) := by
    simp [d,returnTile,Ne.symm (raw_turns _ i),hn]
  have hshift : shiftedReturnTile false s b i d=
      some (.north (.returnPath (transition false s b) (i.val+1))) := by
    simp only [shiftedReturnTile,hc,Bool.false_eq_true,false_and,if_false,hi,hraw]
  let q := (pathMove s b i).1
  have htile : (pathMove s b i).2=nativeReturnTile false s b q (shiftedReturnTile false s b i) := rfl
  have hnative : nativeReturnTile false s b q (shiftedReturnTile false s b i) d=
      wrapNative s (shiftedReturnTile false s b i) d := by
    by_cases hq : q=returnSite s b
    · have hz := return_first_index (step s b).1 i hq
      have hd := first_output_safe _ i hz
      simp [nativeReturnTile,hq,show d≠xm from hd.1,show d≠zm from hd.2]
    · simp [nativeReturnTile,hq]
  change (pathMove s b i).2 d=_
  rw [htile,hnative]
  cases ht : hasTail s <;> simp [wrapNative,wrapped,ht,hshift]

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary

/-! Append after ReturnOrdinary, ReturnFibre, ReturnLoFibre, and ReturnExit.
Source-only exact even family fibres; not compiler checked. -/
namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralEvenStation (spellTile evenSpell family)
open Q6StructuralEvenRoute ReturnSource
open R5StarQ6EvenStoreReceivers.NativeGeometry (wrapped)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

/-- Exact ordinary-edge fibre in the complete original even family.
Both singleton membership and the target's actual opposite input are proved. -/
theorem family_path_fibre (s : State) (b : Bool) (i : PathIndex s b)
    (hn : i.val+1<(returnPoints false (step s b).1).length)
    (hc : crossesDown false (step s b).1 i=false) :
    family.fibre (toward (returnPoint false (step s b).1 i)
        (successor false (step s b).1 i)).opposite
      (some (evenSpell (internalLabel s b (.path i.val))))=
      {spellTile (pathMove s b ⟨i.val+1,hn⟩).2} := by
  ext t
  simp only [Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact family_path_unique s b i hn t ht hf
  · rintro rfl
    exact ⟨role_mem s b (.path ⟨i.val+1,hn⟩) (path_role_mem s b _),
      (spell_face_iff _ _ _).mpr (ReturnOrdinary.ordinary_edge_input s b i hn hc)⟩

/-- Exact final-edge fibre, with the real LO head taken from the route suffix. -/
theorem family_lo_fibre (s : State) (b : Bool) :
    family.fibre xm (some (evenSpell (wrapped s (.north (.lo false (step s b).2 0)))))=
      {spellTile (loFirst s b).2} := by
  ext t
  simp only [Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact ReturnLoFibre.family_lo_unique s b t ht hf
  · rintro rfl
    have hm := cell_mem s b (segStart s b .ret+(seg s b .ret).length)
      (ReturnExit.after_return_bound s b)
    rw [ReturnExit.cell_after_return] at hm
    exact ⟨hm,(spell_face_iff _ _ _).mpr (ReturnSource.loFirst_input s b)⟩

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre

/-!
Source-only semantic edge interface. Append after ReturnFibre/ReturnOrdinary
and RETURN_FIBRES. The chronological identification of `next` with the next
original segment ordinal is intentionally not asserted by this interface.
-/
namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnEdges

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralEvenStation (spellTile evenSpell family)
open Q6StructuralEvenRoute ReturnSource
open R5StarQ6EvenStoreReceivers.NativeGeometry (wrapped)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

inductive Edge (s : State) (b : Bool) where
  | ordinary (i : PathIndex s b)
      (hn : i.val+1<(returnPoints false (step s b).1).length)
      (hc : crossesDown false (step s b).1 i=false)
  | intoBridge (i : PathIndex s b) (hc : crossesDown false (step s b).1 i=true)
  | outOfBridge (i : PathIndex s b) (hc : crossesDown false (step s b).1 i=true)
  | toLo (i : PathIndex s b) (hl : i.val+1=(returnPoints false (step s b).1).length)

def current (s : State) (b : Bool) : Edge s b → PhysicalMove 3 Label
  | .ordinary i _ _ => pathMove s b i
  | .intoBridge i _ => pathMove s b i
  | .outOfBridge _ _ => bridgeMove s b
  | .toLo i _ => pathMove s b i

def next (s : State) (b : Bool) : Edge s b → PhysicalMove 3 Label
  | .ordinary i hn _ => pathMove s b ⟨i.val+1,hn⟩
  | .intoBridge _ _ => bridgeMove s b
  | .outOfBridge i hc => pathMove s b ⟨i.val+1,crossing_has_next _ i hc⟩
  | .toLo _ _ => loFirst s b

def out (s : State) (b : Bool) : Edge s b → Direction 3
  | .ordinary i _ _ =>
      toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i)
  | .intoBridge _ _ => ym
  | .outOfBridge _ _ => ym
  | .toLo _ _ => xp

def port (s : State) (b : Bool) : Edge s b → Label
  | .ordinary i _ _ => ReturnFibre.internalLabel s b (.path i.val)
  | .intoBridge _ _ => ReturnFibre.internalLabel s b (.bridge false)
  | .outOfBridge _ _ => ReturnFibre.internalLabel s b (.bridge true)
  | .toLo _ _ => wrapped s (.north (.lo false (step s b).2 0))

theorem edge_geometry (s : State) (b : Bool) (e : Edge s b) :
    nbr (current s b e).1 (out s b e)=(next s b e).1 := by
  cases e with
  | ordinary i hn hc => exact ReturnOrdinary.ordinary_geometry s b i hn hc
  | intoBridge i hc => exact path_bridge_geometry s b i hc
  | outOfBridge i hc => exact bridge_path_geometry s b i hc _
  | toLo i hl => exact last_to_lo_geometry s b i hl

theorem edge_input (s : State) (b : Bool) (e : Edge s b) :
    (next s b e).2 (out s b e).opposite=some (port s b e) := by
  cases e with
  | ordinary i hn hc => exact ReturnOrdinary.ordinary_edge_input s b i hn hc
  | intoBridge i hc => exact ReturnFibre.bridge_input s b
  | outOfBridge i hc =>
      exact ReturnFibre.path_bridge_input s b _ (crossesIn_next _ i hc _)
  | toLo i hl => exact ReturnSource.loFirst_input s b

theorem edge_fibre (s : State) (b : Bool) (e : Edge s b) :
    family.fibre (out s b e).opposite (some (evenSpell (port s b e)))=
      {spellTile (next s b e).2} := by
  cases e with
  | ordinary i hn hc => exact ReturnFibre.family_path_fibre s b i hn hc
  | intoBridge i hc => exact ReturnFibre.family_bridge_in_fibre s b i hc
  | outOfBridge i hc => exact ReturnFibre.family_bridge_out_fibre s b i hc _
  | toLo i hl => exact ReturnFibre.family_lo_fibre s b

/-- Every actual role has one of the authentic semantic source continuations. -/
theorem role_edge (s : State) (b : Bool) (r : ReturnRole s b) (hr : r ∈ roles s b) :
    ∃ e : Edge s b,current s b e=roleMove s b r := by
  cases r with
  | path i =>
    by_cases hn : i.val+1<(returnPoints false (step s b).1).length
    · cases hc : crossesDown false (step s b).1 i with
      | false => exact ⟨.ordinary i hn hc,rfl⟩
      | true => exact ⟨.intoBridge i hc,rfl⟩
    · have hl : i.val+1=(returnPoints false (step s b).1).length := by
        have hi := i.isLt
        omega
      exact ⟨.toLo i hl,rfl⟩
  | bridge =>
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hr
    unfold roleBlock at hm
    split_ifs at hm with hc
    · exact ⟨.outOfBridge i hc,rfl⟩
    · simp at hm

/-- Every original RETURN ordinal is the current cell of an exact source edge.
The further chronological `next = cell(k+1)` identity remains a separate task. -/
theorem source_ordinal_edge (s : State) (b : Bool) (j : Nat)
    (hj : j<(seg s b .ret).length) :
    ∃ e : Edge s b,
      cell s b (segStart s b .ret+j)=spellMove (current s b e) ∧
      nbr (current s b e).1 (out s b e)=(next s b e).1 ∧
      family.fibre (out s b e).opposite (some (evenSpell (port s b e)))=
        {spellTile (next s b e).2} := by
  obtain ⟨r,hr,hcell⟩ := source_ordinal s b j hj
  obtain ⟨e,he⟩ := role_edge s b r hr
  exact ⟨e,hcell.trans (congrArg spellMove he.symm),edge_geometry s b e,edge_fibre s b e⟩


def input (s : State) (b : Bool) : Edge s b → Direction 3
  | .ordinary i _ _ => ReturnOrdinary.sourceInput s b i
  | .intoBridge i _ => ReturnOrdinary.sourceInput s b i
  | .outOfBridge _ _ => yp
  | .toLo i _ => ReturnOrdinary.sourceInput s b i

/-- Every semantic source edge has the exact original output port. -/
theorem edge_output (s : State) (b : Bool) (e : Edge s b) :
    (current s b e).2 (out s b e)=some (port s b e) := by
  cases e with
  | ordinary i hn hc => exact ReturnOrdinary.ordinary_edge_output s b i hn hc
  | intoBridge i hc => exact ReturnFibre.path_bridge_output s b i hc
  | outOfBridge i hc => exact ReturnFibre.bridge_output s b
  | toLo i hl => exact last_output s b i hl

/-- Face support of the authentic source current, including the native head
edit and both bridge edits. `input` is still a semantic direction here. -/
theorem edge_support (s : State) (b : Bool) (e : Edge s b) (d : Direction 3)
    (hd : (current s b e).2 d≠none) : d=input s b e ∨ d=out s b e := by
  cases e with
  | ordinary i hn hc => exact ReturnOrdinary.native_path_support s b i d hd
  | intoBridge i hc =>
    have h := ReturnOrdinary.native_path_support s b i d hd
    simpa only [input,out,ReturnOrdinary.crossing_direction _ i hc] using h
  | outOfBridge i hc =>
    change (bridgeMove s b).2 d≠none at hd
    rw [bridge_tile] at hd
    by_cases hi : d=yp
    · exact Or.inl hi
    · right
      change d=ym
      by_contra ho
      simp [Q6StructuralStore.tile2,hi,ho] at hd
  | toLo i hl =>
    have h := ReturnOrdinary.native_path_support s b i d hd
    simpa only [input,out,last_direction _ i hl] using h

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnEdges

/-!
Source-only CP02 chronology candidate. Append after the frozen CP01 module.
Pin: xiangyazi24/tile@fcec5af0000dd99161a49e562bf138f7b8282f9d.
No Lean execution or build has been performed. Original source order is kept.
-/
namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnChronology

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralEvenRoute ReturnSource ReturnEdges

/-- The role occupied by an authentic semantic source edge. -/
def currentRole (s : State) (b : Bool) : Edge s b → ReturnRole s b
  | .ordinary i _ _ => .path i
  | .intoBridge i _ => .path i
  | .outOfBridge _ _ => .bridge
  | .toLo i _ => .path i

/-- The next original RETURN role, or the original LO boundary at `none`. -/
def nextRole (s : State) (b : Bool) : Edge s b → Option (ReturnRole s b)
  | .ordinary i hn _ => some (.path ⟨i.val+1,hn⟩)
  | .intoBridge _ _ => some .bridge
  | .outOfBridge i hc => some (.path ⟨i.val+1,crossing_has_next _ i hc⟩)
  | .toLo _ _ => none

theorem current_role_move (s : State) (b : Bool) (e : Edge s b) :
    roleMove s b (currentRole s b e)=current s b e := by
  cases e <;> rfl

theorem next_role_move (s : State) (b : Bool) (e : Edge s b)
    (r : ReturnRole s b) (hr : nextRole s b e=some r) :
    roleMove s b r=next s b e := by
  cases e with
  | ordinary i hn hc =>
    have he : ReturnRole.path ⟨i.val+1,hn⟩=r := Option.some.inj hr
    subst r
    rfl
  | intoBridge i hc =>
    have he : ReturnRole.bridge=r := Option.some.inj hr
    subst r
    rfl
  | outOfBridge i hc =>
    have he : ReturnRole.path ⟨i.val+1,crossing_has_next _ i hc⟩=r :=
      Option.some.inj hr
    subst r
    rfl
  | toLo i hl => cases hr

theorem terminal_next_move (s : State) (b : Bool) (e : Edge s b)
    (he : nextRole s b e=none) : next s b e=loFirst s b := by
  cases e with
  | ordinary i hn hc => cases he
  | intoBridge i hc => cases he
  | outOfBridge i hc => cases he
  | toLo i hl => rfl

/-- A finite directed chain with its actual successor at the right boundary.
This auxiliary proposition does not change the source list or public premises. -/
private def ChainTo {α : Type} (R : α → α → Prop) (stop : α) : List α → Prop
  | [] => True
  | a::xs => R a (xs.headD stop) ∧ ChainTo R stop xs

private theorem chainTo_append {α : Type} (R : α → α → Prop) (stop : α)
    (xs ys : List α) : ChainTo R (ys.headD stop) xs →
    ChainTo R stop ys → ChainTo R stop (xs++ys) := by
  induction xs with
  | nil => intro hx hy; exact hy
  | cons a xs ih =>
    intro hx hy
    rcases hx with ⟨hfirst,hrest⟩
    refine ⟨?_,ih hrest hy⟩
    cases xs with
    | nil => exact hfirst
    | cons c cs => exact hfirst

/-- List-recursive index elimination for the finite chain. -/
private theorem chainTo_get {α : Type} (R : α → α → Prop) (stop : α)
    (xs : List α) : ChainTo R stop xs →
    ∀ (j : Nat) (hj : j<xs.length),R xs[j] ((xs[j+1]?).getD stop) := by
  induction xs with
  | nil => intro h j hj; simp at hj
  | cons a xs ih =>
    intro h j hj
    rcases h with ⟨hfirst,hrest⟩
    cases j with
    | zero =>
      cases xs with
      | nil => exact hfirst
      | cons c cs => exact hfirst
    | succ j =>
      have hj' : j<xs.length := by
        simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hj
      simpa only [List.getElem_cons_succ,List.getElem?_cons_succ] using
        ih hrest j hj'

private theorem map_flatMap {α β γ : Type} (xs : List α)
    (f : α → List β) (g : β → γ) :
    (xs.flatMap f).map g=xs.flatMap (fun x => (f x).map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.map_append,ih]

/-- The head is inherited from the first nonempty block of the original range. -/
private theorem finRange_flatMap_head {α : Type} (n : Nat)
    (f : Fin (n+1) → List α) (a stop : α) (tail : List α)
    (hf : f 0=a::tail) : ((List.finRange (n+1)).flatMap f).headD stop=a := by
  rw [List.finRange_succ,List.flatMap_cons,hf,List.cons_append]
  rfl

/-- Structural composition of consecutive nonempty source blocks.
The induction follows `List.finRange_succ`; no raw-index census is used. -/
private theorem chainTo_finRange {α : Type} (R : α → α → Prop) (stop : α) :
    ∀ (n : Nat) (entry : Fin n → α) (f : Fin n → List α),
    (∀ i,∃ tail,f i=entry i::tail) →
    (∀ i,ChainTo R (if hn : i.val+1<n then entry ⟨i.val+1,hn⟩ else stop) (f i)) →
    ChainTo R stop ((List.finRange n).flatMap f) := by
  intro n
  induction n with
  | zero =>
    intro entry f hf hc
    change True
    trivial
  | succ n ih =>
    intro entry f hf hc
    let entry' : Fin n → α := fun i => entry i.succ
    let f' : Fin n → List α := fun i => f i.succ
    have hf' : ∀ i,∃ tail,f' i=entry' i::tail := fun i => hf i.succ
    have hc' : ∀ i,ChainTo R
        (if hn : i.val+1<n then entry' ⟨i.val+1,hn⟩ else stop) (f' i) := by
      intro i
      by_cases hn : i.val+1<n
      · have hn' : i.succ.val+1<n+1 := by
          change i.val+1+1<n+1
          omega
        have he : (⟨i.succ.val+1,hn'⟩ : Fin (n+1))=
            (⟨i.val+1,hn⟩ : Fin n).succ := by
          apply Fin.ext
          rfl
        simpa only [entry',f',dif_pos hn,dif_pos hn',he] using hc i.succ
      · have hn' : ¬i.succ.val+1<n+1 := by
          change ¬i.val+1+1<n+1
          omega
        simpa only [entry',f',dif_neg hn,dif_neg hn'] using hc i.succ
    have htail := ih entry' f' hf' hc'
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    change ChainTo R stop (f 0++(List.finRange n).flatMap f')
    apply chainTo_append R stop _ _ ?_ htail
    cases n with
    | zero =>
      change ChainTo R stop (f 0)
      have hn : ¬(0 : Fin 1).val+1<1 := by decide
      simpa only [dif_neg hn] using hc 0
    | succ n =>
      obtain ⟨tail,he⟩ := hf' 0
      have hhead : ((List.finRange (n+1)).flatMap f').headD stop=entry' 0 :=
        finRange_flatMap_head n f' (entry' 0) stop tail he
      rw [hhead]
      have hn : (0 : Fin (n+1+1)).val+1<n+1+1 := by simp
      have he : (⟨(0 : Fin (n+1+1)).val+1,hn⟩ : Fin (n+1+1))=
          (0 : Fin (n+1)).succ := by
        apply Fin.ext
        change (0 : Fin (n+1+1)).val+1=(0 : Fin (n+1)).val+1
        simp only [Fin.val_zero]
      simpa only [dif_pos hn,entry',he] using hc 0

private def RoleEdge (s : State) (b : Bool)
    (a c : Option (ReturnRole s b)) : Prop :=
  ∃ e : Edge s b,a=some (currentRole s b e) ∧ c=nextRole s b e

/-- Every source block retains its original path role at the front. -/
theorem roleBlock_prefix (s : State) (b : Bool) (i : PathIndex s b) :
    ∃ tail,roleBlock s b i=ReturnRole.path i::tail := by
  cases hc : crossesDown false (step s b).1 i with
  | false => exact ⟨[],by simp [roleBlock,hc]⟩
  | true => exact ⟨[.bridge],by simp [roleBlock,hc]⟩

/-- The actual original RETURN list starts with raw path index zero. -/
theorem roles_prefix (s : State) (b : Bool) :
    ∃ tail,roles s b=ReturnRole.path
      ⟨0,R5StarQ6EvenStoreReceivers.NativeGeometry.return_count_pos _⟩::tail := by
  let i : PathIndex s b :=
    ⟨0,R5StarQ6EvenStoreReceivers.NativeGeometry.return_count_pos _⟩
  obtain ⟨tail,he⟩ := roleBlock_prefix s b i
  exact R5StarQ6EvenStoreReceivers.NativeGeometry.finRange_flatMap_prefix _
    (R5StarQ6EvenStoreReceivers.NativeGeometry.return_count_pos _) (roleBlock s b)
    (ReturnRole.path i) tail he

/-- Authentic source-edge adjacency for the unchanged flattened role list. -/
private theorem roles_chain (s : State) (b : Bool) :
    ChainTo (RoleEdge s b) none ((roles s b).map some) := by
  unfold roles
  rw [map_flatMap]
  apply chainTo_finRange (RoleEdge s b) none _ (fun i => some (.path i))
  · intro i
    obtain ⟨tail,he⟩ := roleBlock_prefix s b i
    exact ⟨tail.map some,by rw [he,List.map_cons]⟩
  · intro i
    cases hc : crossesDown false (step s b).1 i with
    | false =>
      simp only [roleBlock,hc,Bool.false_eq_true,if_false,List.map_cons,List.map_nil]
      by_cases hn : i.val+1<(returnPoints false (step s b).1).length
      · rw [dif_pos hn]
        exact ⟨⟨.ordinary i hn hc,rfl,rfl⟩,True.intro⟩
      · rw [dif_neg hn]
        have hl : i.val+1=(returnPoints false (step s b).1).length := by
          have hi := i.isLt
          omega
        exact ⟨⟨.toLo i hl,rfl,rfl⟩,True.intro⟩
    | true =>
      have hn := crossing_has_next (step s b).1 i hc
      simp only [roleBlock,hc,if_true,List.map_cons,List.map_nil,dif_pos hn]
      exact ⟨⟨.intoBridge i hc,rfl,rfl⟩,
        ⟨⟨.outOfBridge i hc,rfl,rfl⟩,True.intro⟩⟩

private theorem option_some_getD_none {α : Type} (o : Option α) :
    (o.map some).getD none=o := by cases o <;> rfl

/-- Every original ordinal has its own actual next role, including the sole
LO boundary at the end. Both identities refer to the same authentic edge. -/
theorem ordinal_role_edge (s : State) (b : Bool) (j : Nat)
    (hj : j<(roles s b).length) :
    ∃ e : Edge s b,(roles s b)[j]=currentRole s b e ∧
      (roles s b)[j+1]?=nextRole s b e := by
  have hm : j<((roles s b).map some).length := by simpa only [List.length_map] using hj
  have he := chainTo_get (RoleEdge s b) none ((roles s b).map some)
    (roles_chain s b) j hm
  simp only [List.getElem_map,List.getElem?_map,option_some_getD_none] at he
  obtain ⟨e,hcurrent,hnext⟩ := he
  exact ⟨e,Option.some.inj hcurrent,hnext⟩

private theorem index_past_end {α : Type} (xs : List α) :
    ∀ (j : Nat),xs.length≤j → xs[j]?=none := by
  induction xs with
  | nil => intro j hj; cases j <;> rfl
  | cons a xs ih =>
    intro j hj
    cases j with
    | zero => simp only [List.length_cons] at hj; omega
    | succ j =>
      have hj' : xs.length≤j := by simp only [List.length_cons] at hj; omega
      simpa only [List.getElem?_cons_succ] using ih j hj'

/-- Convert both exact role identities for one edge to both actual route
cells. The final ordinal uses the already derived original native LO head. -/
theorem cells_of_roles (s : State) (b : Bool) (j : Nat)
    (hj : j<(seg s b .ret).length) (e : Edge s b)
    (hcurrent : (roles s b)[j]'(by simpa only [return_length_roles] using hj)=
      currentRole s b e)
    (hnext : (roles s b)[j+1]?=nextRole s b e) :
    cell s b (segStart s b .ret+j)=spellMove (current s b e) ∧
    cell s b (segStart s b .ret+j+1)=spellMove (next s b e) := by
  constructor
  · rw [cell_ordinal s b j hj,hcurrent,current_role_move]
  · by_cases hn : j+1<(seg s b .ret).length
    · have hn' : j+1<(roles s b).length := by
        simpa only [return_length_roles] using hn
      have he : nextRole s b e=some ((roles s b)[j+1]) :=
        hnext.symm.trans (List.getElem?_eq_getElem hn')
      rw [show segStart s b .ret+j+1=segStart s b .ret+(j+1) by omega,
        cell_ordinal s b (j+1) hn,next_role_move s b e _ he]
    · have hl : j+1=(seg s b .ret).length := by omega
      have hnone : nextRole s b e=none := hnext.symm.trans
        (index_past_end (roles s b) (j+1) (by rw [←return_length_roles]; omega))
      rw [show segStart s b .ret+j+1=
          segStart s b .ret+(seg s b .ret).length by omega,
        ReturnExit.cell_after_return,terminal_next_move s b e hnone]

/-- Full original-ordinal chronology. No certificate or extra assumption is
required: both role identities and both cell identities follow from source. -/
theorem ordinal_edge (s : State) (b : Bool) (j : Nat)
    (hj : j<(seg s b .ret).length) :
    ∃ e : Edge s b,
      (roles s b)[j]'(by simpa only [return_length_roles] using hj)=currentRole s b e ∧
      (roles s b)[j+1]?=nextRole s b e ∧
      cell s b (segStart s b .ret+j)=spellMove (current s b e) ∧
      cell s b (segStart s b .ret+j+1)=spellMove (next s b e) := by
  have hr : j<(roles s b).length := by simpa only [return_length_roles] using hj
  obtain ⟨e,hcurrent,hnext⟩ := ordinal_role_edge s b j hr
  obtain ⟨hc,hn⟩ := cells_of_roles s b j hj e hcurrent hnext
  exact ⟨e,hcurrent,hnext,hc,hn⟩

/-- Requested move-only view of the same original-ordinal chronology. -/
theorem source_ordinal_edge (s : State) (b : Bool) (j : Nat)
    (hj : j<(seg s b .ret).length) :
    ∃ e : Edge s b,
      cell s b (segStart s b .ret+j)=spellMove (current s b e) ∧
      cell s b (segStart s b .ret+j+1)=spellMove (next s b e) := by
  obtain ⟨e,_,_,hc,hn⟩ := ordinal_edge s b j hj
  exact ⟨e,hc,hn⟩

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnChronology

/-!
CP02 source-only direction composition. Append after RETURN_CHRONOLOGY.
The first input comes from the original preceding STORE/DOUBLE occurrence;
every subsequent input comes from the immediately preceding original edge.
-/
namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnDirections

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralEvenStation (spellTile evenSpell)
open Q6StructuralEvenRoute ReturnSource ReturnEdges

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

def roleInput (s : State) (b : Bool) : ReturnRole s b → Direction 3
  | .path i => ReturnOrdinary.sourceInput s b i
  | .bridge => yp

def roleOutput (s : State) (b : Bool) : ReturnRole s b → Direction 3
  | .path i => toward (returnPoint false (step s b).1 i)
      (successor false (step s b).1 i)
  | .bridge => ym

theorem current_input (s : State) (b : Bool) (e : Edge s b) :
    roleInput s b (ReturnChronology.currentRole s b e)=input s b e := by
  cases e <;> rfl

theorem current_output (s : State) (b : Bool) (e : Edge s b) :
    roleOutput s b (ReturnChronology.currentRole s b e)=out s b e := by
  cases e with
  | ordinary i hn hc => rfl
  | intoBridge i hc => exact ReturnOrdinary.crossing_direction _ i hc
  | outOfBridge i hc => rfl
  | toLo i hl => exact ReturnSource.last_direction _ i hl

/-- The actual target-role input is exactly the previous output's opposite. -/
theorem next_input (s : State) (b : Bool) (e : Edge s b) (r : ReturnRole s b)
    (hr : ReturnChronology.nextRole s b e=some r) :
    roleInput s b r=(out s b e).opposite := by
  cases e with
  | ordinary i hn hc =>
    simp only [ReturnChronology.nextRole,Option.some.injEq] at hr
    subst r
    change ReturnOrdinary.sourceInput s b ⟨i.val+1,hn⟩=_
    simp only [ReturnOrdinary.sourceInput,Nat.add_eq_zero_iff,one_ne_zero,
      and_false,false_and,if_false]
    exact (ReturnOrdinary.raw_direction_opposite _ i hn).symm
  | intoBridge i hc =>
    simp only [ReturnChronology.nextRole,Option.some.injEq] at hr
    subst r
    rfl
  | outOfBridge i hc =>
    simp only [ReturnChronology.nextRole,Option.some.injEq] at hr
    subst r
    change ReturnOrdinary.sourceInput s b
      ⟨i.val+1,crossing_has_next _ i hc⟩=ym.opposite
    simp only [ReturnOrdinary.sourceInput,Nat.add_eq_zero_iff,one_ne_zero,
      and_false,false_and,if_false]
    have h := ReturnOrdinary.raw_direction_opposite _ i (crossing_has_next _ i hc)
    rw [ReturnOrdinary.crossing_direction _ i hc] at h
    exact h.symm
  | toLo i hl =>
    change none=some r at hr
    cases hr

/-- The original RETURN entrance remembers whether STORE or DOUBLE precedes it. -/
theorem first_inDir (s : State) (b : Bool) :
    inDir s b (segStart s b .ret)=(if hasTail s then zm else xm) := by
  cases ht : hasTail s with
  | false =>
    rw [return_start_eq_store_end s b ht,
      Q6StructuralEvenStoreStart.store_start_index,
      R5StarQ6EvenStoreReceivers.NativeGeometry.store_length]
    have hindex : 8+(R5StarQ6EvenStoreReceivers.NativeGeometry.count s b+9)=
        (8+R5StarQ6EvenStoreReceivers.NativeGeometry.ordinal s b
          R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole.last)+1 := by
      simp only [R5StarQ6EvenStoreReceivers.NativeGeometry.ordinal]
      omega
    rw [hindex]
    change (outDir s b (8+R5StarQ6EvenStoreReceivers.NativeGeometry.ordinal s b
      R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole.last)).opposite=_
    rw [R5StarQ6EvenStoreReceivers.NativeGeometry.role_outDir s b .last trivial]
    simp [R5StarQ6EvenStoreReceivers.NativeGeometry.output,ht,xp,xm,
      Direction.opposite,AxisSign.opposite]
  | true =>
    rw [return_start_eq_double_add28 s b ht,
      show segStart s b .double+28=(segStart s b .double+27)+1 by omega]
    change (outDir s b (segStart s b .double+27)).opposite=_
    have hdir : outDir s b (segStart s b .double+27)=zp := by
      exact NativeDouble.source_outDir s b ht (⟨27,by decide⟩ : Fin 28)
    rw [hdir]
    simp [ht,zp,zm,Direction.opposite,AxisSign.opposite]

/-- The semantic head input is the same authentic entrance direction. -/
theorem first_role_input (s : State) (b : Bool) :
    roleInput s b (.path ⟨0,
      R5StarQ6EvenStoreReceivers.NativeGeometry.return_count_pos _⟩)=
      (if hasTail s then zm else xm) := by
  change ReturnOrdinary.sourceInput s b ⟨0,
    R5StarQ6EvenStoreReceivers.NativeGeometry.return_count_pos _⟩=_
  have h := ReturnOrdinary.raw_first_input (step s b).1
    (⟨0,R5StarQ6EvenStoreReceivers.NativeGeometry.return_count_pos _⟩) rfl
  cases ht : hasTail s <;> simp [ReturnOrdinary.sourceInput,ht,h]

/-- Actual-source output direction for the very same chronological edge. -/
theorem source_outDir (s : State) (b : Bool) (j : Nat) (e : Edge s b)
    (hc : cell s b (segStart s b .ret+j)=spellMove (current s b e))
    (hn : cell s b (segStart s b .ret+j+1)=spellMove (next s b e)) :
    outDir s b (segStart s b .ret+j)=out s b e := by
  apply outDir_eq
  rw [hc,hn]
  exact edge_geometry s b e

/-- Every designated input is derived from the original preceding occurrence. -/
theorem source_inDir (s : State) (b : Bool) (j : Nat)
    (hj : j<(seg s b .ret).length) :
    inDir s b (segStart s b .ret+j)=
      roleInput s b ((roles s b)[j]'(by
        simpa only [return_length_roles] using hj)) := by
  cases j with
  | zero =>
    have hp : 0<(roles s b).length := by
      simpa only [return_length_roles] using hj
    obtain ⟨tail,he⟩ := ReturnChronology.roles_prefix s b
    have hh := congrArg (fun xs : List (ReturnRole s b) => xs[0]?) he
    rw [List.getElem?_eq_getElem hp,List.getElem?_cons_zero] at hh
    have hhead := Option.some.inj hh
    change inDir s b (segStart s b .ret)=roleInput s b ((roles s b)[0])
    rw [hhead,first_inDir,first_role_input]
  | succ j =>
    have hp : j<(seg s b .ret).length := by omega
    have hn : j+1<(roles s b).length := by
      simpa only [return_length_roles] using hj
    obtain ⟨e,_,hrole,hcurrent,hnext⟩ := ReturnChronology.ordinal_edge s b j hp
    have ht : ReturnChronology.nextRole s b e=some ((roles s b)[j+1]) :=
      hrole.symm.trans (List.getElem?_eq_getElem hn)
    have hin := next_input s b e _ ht
    have hout := source_outDir s b j e hcurrent hnext
    change (outDir s b (segStart s b .ret+j)).opposite=
      roleInput s b ((roles s b)[j+1])
    rw [hout]
    exact hin.symm

/-- Chronology and original designated input for one authentic source edge. -/
theorem ordinal_edge (s : State) (b : Bool) (j : Nat)
    (hj : j<(seg s b .ret).length) :
    ∃ e : Edge s b,
      cell s b (segStart s b .ret+j)=spellMove (current s b e) ∧
      cell s b (segStart s b .ret+j+1)=spellMove (next s b e) ∧
      outDir s b (segStart s b .ret+j)=out s b e ∧
      inDir s b (segStart s b .ret+j)=input s b e := by
  obtain ⟨e,hrole,_,hcurrent,hnext⟩ := ReturnChronology.ordinal_edge s b j hj
  refine ⟨e,hcurrent,hnext,source_outDir s b j e hcurrent hnext,?_⟩
  rw [source_inDir s b j hj,hrole,current_input]

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnDirections

/-!
CP02 source-only completion of the original RETURN ordinal contracts.
The semantic edge is selected from the actual original flattened source;
all chronology and designated-input facts are derived inside the proof.
-/
namespace Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation (spellTile evenSpell)
open Q6StructuralEvenRoute ReturnSource ReturnEdges
open OwnedFrame (turnJ turnJ_opp tile_face)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

def returnTransferPort (s : State) (b : Bool) : Edge s b → Transfer.Port
  | .ordinary i _ _ => .ret (i.val+1)
  | .intoBridge _ _ => .bridge false
  | .outOfBridge _ _ => .bridge true
  | .toLo _ _ => .lo

theorem returnTransferPort_label (s : State) (b : Bool) (e : Edge s b) :
    Transfer.label s b (returnTransferPort s b e)=port s b e := by
  cases e <;> rfl

/-- Every original RETURN successor, including its final LO hand-off, is in range. -/
theorem return_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i<(seg s b .ret).length) :
    segStart s b .ret+i+1<(route s b).length :=
  ReturnExit.return_next_bound s b i hi

/-- Each original RETURN occurrence has exactly its authentic two possible faces. -/
theorem return_two_face_support (s : State) (b : Bool) (i : Nat)
    (hi : i<(seg s b .ret).length) :
    ∀ d,(cell s b (segStart s b .ret+i)).2 d≠none →
      d=inDir s b (segStart s b .ret+i) ∨
      d=outDir s b (segStart s b .ret+i) := by
  obtain ⟨e,hcurrent,_,hout,hin⟩ := ReturnDirections.ordinal_edge s b i hi
  intro d hd
  rw [hcurrent] at hd
  have htyped : (current s b e).2 d≠none := (spellTile_blank _ _).not.mp hd
  rcases edge_support s b e d htyped with hd | hd
  · exact Or.inl (hd.trans hin.symm)
  · exact Or.inr (hd.trans hout.symm)

/-- Every original RETURN output has its exact chronological whole-star receiver. -/
theorem return_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i<(seg s b .ret).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b (segStart s b .ret+i))).opposite=
      ((cell s b (segStart s b .ret+i)).2
        (outDir s b (segStart s b .ret+i))).map (FrozenFrames.label turn)) :
    u=FrozenFrames.tile turn (cell s b (segStart s b .ret+i+1)).2 := by
  obtain ⟨e,hcurrent,hnext,hout,_⟩ := ReturnDirections.ordinal_edge s b i hi
  have hmem : spellTile (current s b e).2 ∈ Q6StructuralEvenStation.family.stock := by
    have hm := cell_mem s b (segStart s b .ret+i) (segStart_le s b .ret i hi)
    rw [hcurrent] at hm
    exact hm
  have hface : (cell s b (segStart s b .ret+i)).2
      (outDir s b (segStart s b .ret+i))=some (evenSpell (port s b e)) := by
    rw [hout,hcurrent]
    exact (spell_face_iff _ _ _).mpr (edge_output s b e)
  have hf' : u (turnJ turn (out s b e)).opposite=
      some (FrozenFrames.label turn (evenSpell (port s b e))) := by
    rw [hface,Option.map_some,hout] at hf
    exact hf
  rw [hnext]
  apply Transfer.receiver turn s b (returnTransferPort s b e)
    (spellTile (current s b e).2) (spellTile (next s b e).2) (out s b e) hmem
  · rw [returnTransferPort_label]
    exact (spell_face_iff _ _ _).mpr (edge_output s b e)
  · intro y hy hreceiver
    rw [returnTransferPort_label] at hreceiver
    have hm : y ∈ Q6StructuralEvenStation.family.fibre (out s b e).opposite
        (some (evenSpell (port s b e))) := Family.mem_fibre.mpr ⟨hy,hreceiver⟩
    rw [edge_fibre s b e] at hm
    exact Finset.mem_singleton.mp hm
  · exact hu
  · rw [returnTransferPort_label]
    exact hf'

/-- Every positive RETURN contact is its original input or the exact next tile,
on that successor's original designated input. -/
theorem return_positive_contact (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i<(seg s b .ret).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (cell s b (segStart s b .ret+i)).2) u e) :
    e=turnJ turn (inDir s b (segStart s b .ret+i)) ∨
      (u=FrozenFrames.tile turn (cell s b (segStart s b .ret+i+1)).2 ∧
        e.opposite=turnJ turn (inDir s b (segStart s b .ret+i+1))) :=
  Transfer.positive_contact turn s b (segStart s b .ret+i)
    (return_two_face_support s b i hi)
    (fun v hv hface => return_output_receiver turn s b i hi v hv hface)
    u e hu hp

end Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers

/-! Native CHECK must evaluate these reports; no full CP04 run occurred here. -/
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.noDouble_contra
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.wrap_noDouble
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.reader_noDouble
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.store_noDouble
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.nativeReturn_noDouble
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.return_source_noDouble
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.nativeLo_noDouble
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.lo_source_noDouble
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.marker_noDouble
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.guide_noDouble
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.fork_noDouble
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.native_source_cases
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.edge_occurrence
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.typed_edge_bound
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.typed_internal_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.detour_no_edge
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.station_internal_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.family_internal_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.source_mem
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.internal_OutFibre
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeDouble.internal_stepOK
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.returnPoints_cons
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.tail_not_start
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.return_first_index
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.return_source
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.return_segment
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.return_length_roles
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.cell_ordinal
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.source_ordinal
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.path_role_mem
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.source_role
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.raw_of_native
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.returnPoints_sections
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.returnPoints_sections_nat
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.prefix_length
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.below_index
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.crossed_index
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.crossing_index
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.returnPoints_suffix
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.last_point
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.last_successor
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.last_predecessor
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.last_direction
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.last_crossesDown
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.last_crossesIn
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.last_shifted_tile
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.low_shift
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.native_return_away
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.last_position
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.last_tile
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.loFirst_input
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.last_output
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.last_to_lo_geometry
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.crossing_point
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.crossed_point
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.crossing_has_next
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.crossesIn_next
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.bridge_tile
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.path_bridge_geometry
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.bridge_path_geometry
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.role_mem
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnSource.bridge_role_mem
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.double_segment_empty
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.double_segment_length
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.double_start_eq_store_end
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.return_start_eq_double_end
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.return_start_eq_store_end
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.return_start_eq_double_add28
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.segment_first_cell
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.return_segment_prefix
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.return_first_cell
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.return_segment_positive
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.return_first_bound
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.double_first_cell
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.last_store_next_double
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.last_store_next_return
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.last_store_double_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.last_store_return_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.Transfer.not_launch
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.Transfer.not_head
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.Transfer.port_spells
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.Transfer.«prefix»
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.Transfer.not_done
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.Transfer.evenNs
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.Transfer.receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.Transfer.positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.no_tail_contra
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.wrap_noTail
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.raw_reader_noTail
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.down_noTail
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.reader_noTail
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.store_noTail
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.nativeLo_noTail
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.lo_noTail
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.marker_noTail
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.guide_noTail
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.fork_noTail
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.native_cases
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.shiftedReturn_noTail
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.return_at_start
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.return_tail_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.double_no_tail_return
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.typed_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.detour_no_tail
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.station_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.NativeTailReturn.family_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.double_hasTail
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.double_source_mem
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.double_next_bound
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.double_internal_role_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.double_internal_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.double_two_face_support
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.double_internal_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.double_last_role_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.last_double_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.double_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.double_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.internalLabel_key
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.no_internal_contra
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.downDown_none
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.wrap_noInternal
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.reader_noInternal
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.store_input_noInternal
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.store_query_noInternal
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.store_role_noInternal
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.double_noInternal
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.nativeLo_noInternal
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.lo_noInternal
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.marker_noInternal
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.guide_noInternal
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.fork_noInternal
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.native_source_cases
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.downDown_key
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.wrap_range
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.nativeReturn_range
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.northPath_range
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.shiftedReturn_range
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.returnBridge_range
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.returnSource_range
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.occurrence_state
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.internalLabel_spells
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.internalLabel_idx
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.detour_no_internal
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.station_internal_source
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.family_internal_source_state
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.raw_of_native
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.path_occurrence
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.bridge_no_path
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.family_internal_cells
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.family_path_source
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.family_path_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.path_bridge_occurrence
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.bridge_occurrence
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.family_bridge_in_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.family_bridge_out_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.nativeReturn_side
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.path_bridge_output
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.path_bridge_input
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.bridge_input
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.bridge_output
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.family_bridge_in_fibre
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.family_bridge_out_fibre
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.loFirst_eq
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.query_key
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.loFirst_input
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.loFirst_eq_of_query
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.no_lo_contra
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.downDown_none
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.wrap_none
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.wrap_noLo
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.reader_noLo
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.store_input_noLo
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.store_query_noLo
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.store_role_noLo
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.double_noLo
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.nativeLo_noLo
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.marker_noLo
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.guide_noLo
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.fork_noLo
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.returnTile_xm_noLo
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.shiftedReturn_xm_noLo
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.nativeReturn_xm_noLo
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.returnSource_xm_noLo
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.nativeLo_first
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.lo_source_cases
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.native_source_cases
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.query_spells
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.query_idx
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.detour_no_query
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.native_lo_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.station_lo_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnLoFibre.family_lo_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.native_lo_prefix
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.after_return_prefix
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.cell_after_return
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.return_next_bound
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.after_return_bound
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.lo_start_eq_return_end
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.lo_first_cell
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.finRange_flatMap_suffix
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.finRange_flatMap_last
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.return_roles_suffix
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.native_return_suffix
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.return_segment_suffix
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.last_return_cell
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.last_return_outDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.finRange_flatMap_suffix_two
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.finRange_flatMap_last_two
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.raw_last_positive
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.penultimate_point
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.penultimate_crossesDown
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.penultimate_position
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.return_roles_suffix_two
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.return_segment_suffix_two
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.penultimate_return_cell
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.last_return_inDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnExit.last_return_two_face_support
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.segment_move_mem
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.return_role_mem
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.return_path_mem
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.lastReturnIndex_spec
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.last_return_label_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.last_return_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.last_return_next_index
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.last_return_two_face_support
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.last_return_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.length_eq
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.prefix_length_eq
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.point_eq
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.predecessor_next
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.raw_direction_opposite
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.raw_geometry
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.successor_not_crossed
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.crossing_input_ne
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.shifted_input
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.native_path_away
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.ordinary_edge_input
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.same_shift_band
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.shift_geometry
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.ordinary_geometry
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.crossing_direction
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.crossed_direction
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.shifted_support
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.wrap_nonblank
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.raw_first_input
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.zero_site
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.native_path_support
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.raw_turns
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.crossed_output_ne
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.first_output_safe
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnOrdinary.ordinary_edge_output
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.family_path_fibre
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnFibre.family_lo_fibre
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnEdges.edge_geometry
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnEdges.edge_input
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnEdges.edge_fibre
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnEdges.role_edge
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnEdges.source_ordinal_edge
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnEdges.edge_output
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnEdges.edge_support
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnChronology.current_role_move
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnChronology.next_role_move
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnChronology.terminal_next_move
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnChronology.roleBlock_prefix
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnChronology.roles_prefix
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnChronology.ordinal_role_edge
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnChronology.cells_of_roles
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnChronology.ordinal_edge
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnChronology.source_ordinal_edge
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnDirections.current_input
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnDirections.current_output
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnDirections.next_input
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnDirections.first_inDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnDirections.first_role_input
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnDirections.source_outDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnDirections.source_inDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.ReturnDirections.ordinal_edge
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.returnTransferPort_label
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.return_next_bound
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.return_two_face_support
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.return_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenDoubleReturnReceivers.return_positive_contact
