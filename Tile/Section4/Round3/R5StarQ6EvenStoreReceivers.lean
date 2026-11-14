/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.Q6StructuralEvenStoreStart
import Tile.Section4.Round3.R5StarQ6EvenStationOwnership
import Tile.Section4.Round3.R5StarOrientationProjection

/-!
# Whole-star receivers of every original even Q6 STORE occurrence

Module: Tile.Section4.Round3.R5StarQ6EvenStoreReceivers.

The original source, source order, semantic state, read bit, native patches,
spelling and frozen frame are unchanged. The final theorems quantify over
the original STORE ordinal and the actual repaired whole-star inventory.

NativeGeometry reproduces an earlier draft CP63's source-preserving geometry proof from
0ce2c189d6af8aef5263e72e2e930ebbb3c36a25, EvenStoreGeometry.lean, under a
module-local helper namespace. NativeFibre reuses that checkpoint's
structural receiver proof with two local repairs: explicit bridge tile
normalization and a qualified Q6StructuralEvenRoute.Adjacent reference.
The whole-star lift follows the installed even-reader contact proof.

All three imports exist at the pinned master. No research-branch module
or -/

set_option autoImplicit false


namespace Tile.Section4.Round3.R5StarQ6EvenStoreReceivers.NativeGeometry
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralStation (wrapNative storeSite nativeStoreTile nativeReturnTile)
open Q6StructuralEvenStation (evenSpell spellTile)
open Q6StructuralEvenRoute

abbrev count (s : State) (b : Bool) : Nat := northRunCount b (step s b).1
abbrev height (s : State) (b : Bool) : Int := sourceStoreY (step s b).1
abbrev trans (s : State) (b : Bool) : Transition := transition false s b
def wrapped (s : State) (l : Label) : Label := if hasTail s then .downDown l else l

theorem source_bounds (b w : Bool) :
    12 ≤ northRunCount b w ∧
    sourceStartY b + (northRunCount b w : Int) + 1 = sourceStoreY w ∧
    sourceStartY b < sourceStoreY w - 1 := by
  cases b <;> cases w <;> decide

/-- The original three front roles, arbitrary north-run index, inserted
bridge, and five terminal roles. No semantic state is enumerated. -/
inductive StoreRole where
  | start | up | corner | run (j : Nat) | bridge | turn | jog | dropTop | drop | last
  deriving DecidableEq

def Valid (s : State) (b : Bool) : StoreRole → Prop
  | .run j => j < count s b
  | _ => True

def roles (s : State) (b : Bool) : List StoreRole :=
  [.start,.up,.corner] ++ (List.finRange (count s b)).map (fun j => StoreRole.run j.val) ++
    [.bridge,.turn,.jog,.dropTop,.drop,.last]

def ordinal (s : State) (b : Bool) : StoreRole → Nat
  | .start => 0 | .up => 1 | .corner => 2 | .run j => 3+j
  | .bridge => count s b+3 | .turn => count s b+4 | .jog => count s b+5
  | .dropTop => count s b+6 | .drop => count s b+7 | .last => count s b+8

def input : StoreRole → Direction 3
  | .start => xp | .up | .corner => zm
  | .run _ | .bridge | .turn => ym
  | .jog | .dropTop => xm | .drop | .last => zp

def output (s : State) : StoreRole → Direction 3
  | .start | .up => zp
  | .corner | .run _ | .bridge => yp
  | .turn | .jog => xp
  | .dropTop | .drop => zm
  | .last => if hasTail s then zm else xp

def inputPort (s : State) (b : Bool) : StoreRole → Label
  | .start => wrapped s (.north (.sa false s b))
  | .up => wrapped s (.north (.store (trans s b) .saSb))
  | .corner => wrapped s (.north (.store (trans s b) .sbSc))
  | .run j => wrapped s (.north (.northPath (trans s b) j))
  | .bridge => wrapped s (.north (.bridge (trans s b) 0 false))
  | .turn => wrapped s (.north (.bridge (trans s b) 0 true))
  | .jog => wrapped s (.north (.evenJog (trans s b) 0))
  | .dropTop => wrapped s (.north (.evenJog (trans s b) 1))
  | .drop => wrapped s (.north (.evenDrop (trans s b) 0))
  | .last => wrapped s (.north (.evenDrop (trans s b) 1))

def query (s : State) (b : Bool) : StoreRole → Label
  | .start => inputPort s b .up
  | .up => inputPort s b .corner
  | .corner => inputPort s b (.run 0)
  | .run j => if j+1 < count s b then inputPort s b (.run (j+1))
      else inputPort s b .bridge
  | .bridge => inputPort s b .turn
  | .turn => inputPort s b .jog
  | .jog => inputPort s b .dropTop
  | .dropTop => inputPort s b .drop
  | .drop => inputPort s b .last
  | .last => if hasTail s then .doubleIn false s b
      else .north (.returnPath (trans s b) 0)

def position (s : State) (b : Bool) : StoreRole → Position 3
  | .start => pos 0 (sourceStartY b) 0
  | .up => pos 0 (sourceStartY b) 1
  | .corner => pos 0 (sourceStartY b) 2
  | .run j => pos 0 (sourceStartY b + 1 + (j:Int)) 2
  | .bridge => pos 0 (height s b) 2
  | .turn => pos 0 (height s b+1) 2
  | .jog => pos 1 (height s b+1) 2
  | .dropTop => pos 2 (height s b+1) 2
  | .drop => pos 2 (height s b+1) 1
  | .last => pos 2 (height s b+1) 0

def tile (s : State) (b : Bool) (r : StoreRole) : PhysicalTile 3 Label :=
  tile2 (input r) (inputPort s b r) (output s r) (query s b r)
def move (s : State) (b : Bool) (r : StoreRole) : PhysicalMove 3 Label :=
  (position s b r,tile s b r)
def spelledMove (s : State) (b : Bool) (r : StoreRole) : PhysicalMove 3 String :=
  (position s b r,spellTile (tile s b r))

theorem input_ne_output (s : State) (r : StoreRole) : input r ≠ output s r := by
  cases r <;> cases ht : hasTail s <;> simp [input,output,ht,xp,xm,yp,ym,zp,zm]

theorem input_face (s : State) (b : Bool) (r : StoreRole) :
    tile s b r (input r) = some (inputPort s b r) := by simp [tile,tile2]
theorem output_face (s : State) (b : Bool) (r : StoreRole) :
    tile s b r (output s r) = some (query s b r) := by
  simp [tile,tile2,Ne.symm (input_ne_output s r)]
theorem tile_support (s : State) (b : Bool) (r : StoreRole) (d : Direction 3)
    (h : tile s b r d ≠ none) : d = input r ∨ d = output s r := by
  unfold tile tile2 at h
  split_ifs at h with hi ho
  · exact Or.inl hi
  · exact Or.inr ho
  · exact (h rfl).elim

theorem roles_length (s : State) (b : Bool) : (roles s b).length = count s b+9 := by
  simp [roles] <;> omega
theorem ordinal_bound (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    ordinal s b r < count s b+9 := by
  cases r <;> simp only [ordinal,Valid] at * <;> omega
theorem role_of_ordinal (s : State) (b : Bool) (i : Nat) (hi : i<count s b+9) :
    ∃ r, Valid s b r ∧ ordinal s b r=i := by
  by_cases h0 : i=0
  · exact ⟨.start,trivial,h0.symm⟩
  by_cases h1 : i=1
  · exact ⟨.up,trivial,h1.symm⟩
  by_cases h2 : i=2
  · exact ⟨.corner,trivial,h2.symm⟩
  by_cases hn : i<count s b+3
  · exact ⟨.run (i-3),by dsimp [Valid]; omega,by dsimp [ordinal]; omega⟩
  have hcases : i=count s b+3 ∨ i=count s b+4 ∨ i=count s b+5 ∨
      i=count s b+6 ∨ i=count s b+7 ∨ i=count s b+8 := by omega
  rcases hcases with h | h | h | h | h | h
  · exact ⟨.bridge,trivial,h.symm⟩
  · exact ⟨.turn,trivial,h.symm⟩
  · exact ⟨.jog,trivial,h.symm⟩
  · exact ⟨.dropTop,trivial,h.symm⟩
  · exact ⟨.drop,trivial,h.symm⟩
  · exact ⟨.last,trivial,h.symm⟩

theorem pos_eq_iff (x y z x' y' z' : Int) :
    pos x y z = pos x' y' z' ↔ x=x' ∧ y=y' ∧ z=z' := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0,
      by simpa [pos] using congrFun h 1,
      by simpa [pos] using congrFun h 2⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

theorem northShift_pos (y x a z : Int) :
    northShift y (pos x a z) = pos x (a + if y≤a then 1 else 0) z := rfl

theorem wrap_pair (s : State) (d e : Direction 3) (l m : Label) :
    wrapNative s (tile2 d l e m) = tile2 d (wrapped s l) e (wrapped s m) := by
  funext f
  cases h : hasTail s <;> by_cases hd : f=d <;> by_cases he : f=e <;>
    simp [wrapNative,wrapped,h,tile2,hd,he] <;> split_ifs <;> rfl

theorem native_away (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hq : q ≠ storeSite s b) : nativeStoreTile false s b q t = wrapNative s t := by
  funext e
  simp [nativeStoreTile,hq]

def liftRaw (s : State) (b : Bool) (m : PhysicalMove 3 Label) : List (PhysicalMove 3 Label) :=
  let q := northShift (height s b) m.1
  let t := shiftedStoreTile false s b m.1 m.2
  let normal := (q,nativeStoreTile false s b q t)
  if m.1 = pos 0 (height s b) 2 then
    [((storeBridge false s b).1,
      nativeStoreTile false s b (storeBridge false s b).1 (storeBridge false s b).2),normal]
  else [normal]

theorem native_flatMap (s : State) (b : Bool) :
    (shiftedStorePiece false s b).map (fun (q,t) =>
      (q,nativeStoreTile false s b q t)) =
      (rawStorePiece false s b).flatMap (liftRaw s b) := by
  have generic {α β γ : Type} (l : List α) (f : α → List β) (g : β → γ) :
      (l.flatMap f).map g = l.flatMap (fun a => (f a).map g) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons,List.map_append,ih]
  rw [shiftedStorePiece,generic]
  apply congrArg (fun f => (rawStorePiece false s b).flatMap f)
  funext a
  rcases a with ⟨q,t⟩
  simp only [liftRaw,storeX,Bool.false_eq_true,if_false,height]
  by_cases hq : q=pos 0 (sourceStoreY (step s b).1) 2 <;>
    simp only [hq,if_true,if_false,List.map_cons,List.map_nil]

theorem lift_front (s : State) (b : Bool) :
    (Q6StructuralEvenStoreStart.rawFront s b).flatMap (liftRaw s b) =
      [move s b .start,move s b .up,move s b .corner] := by
  have h := source_bounds b (step s b).1
  have low : ¬ height s b ≤ sourceStartY b := by dsimp [height]; omega
  have ne : sourceStartY b ≠ height s b := by dsimp [height]; omega
  have ne' : sourceStartY b ≠ height s b-1 := by dsimp [height]; omega
  have patched (z : Int) (t : PhysicalTile 3 Label) :
      shiftedStoreTile false s b (pos 0 (sourceStartY b) z) t = t := by
    funext e
    simp [shiftedStoreTile,storeX,pos_eq_iff,ne,ne']
  have native (z : Int) (t : PhysicalTile 3 Label) :
      nativeStoreTile false s b (pos 0 (sourceStartY b) z) t = wrapNative s t := by
    apply native_away
    simp [storeSite,pos_eq_iff]
  simp only [Q6StructuralEvenStoreStart.rawFront,List.flatMap_cons,List.flatMap_nil,
    liftRaw,northShift_pos,if_neg low,add_zero,patched,native,
    show ¬pos 0 (sourceStartY b) 0=pos 0 (height s b) 2 by simp [pos_eq_iff],
    show ¬pos 0 (sourceStartY b) 1=pos 0 (height s b) 2 by simp [pos_eq_iff],
    show ¬pos 0 (sourceStartY b) 2=pos 0 (height s b) 2 by simp [pos_eq_iff,ne],
    if_false,List.singleton_append,List.cons_append,List.nil_append]
  simp only [startTile,Bool.false_eq_true,if_false,bridgeStartTile,northCornerTile,
    wrap_pair,move,position,tile,input,output,inputPort,query]

theorem lift_run (s : State) (b : Bool) (j : Fin (count s b)) :
    liftRaw s b (pos 0 (sourceStartY b+1+(j.val:Int)) 2,northRunTile false s b j) =
      [move s b (.run j.val)] := by
  have h := source_bounds b (step s b).1
  have low : sourceStartY b+1+(j.val:Int) < height s b := by
    have hj := j.isLt
    dsimp [height,count] at *
    omega
  have below : sourceStartY b+1+(j.val:Int)=height s b-1 ↔ j.val+1=count s b := by
    dsimp [height,count] at *
    omega
  have shift : northShift (height s b) (pos 0 (sourceStartY b+1+(j.val:Int)) 2) =
      pos 0 (sourceStartY b+1+(j.val:Int)) 2 := by
    simp [northShift_pos,not_le_of_gt low]
  have native (t : PhysicalTile 3 Label) :
      nativeStoreTile false s b (pos 0 (sourceStartY b+1+(j.val:Int)) 2) t =
        wrapNative s t := by
    apply native_away
    simp [storeSite,pos_eq_iff]
  have shiftTile :
      shiftedStoreTile false s b (pos 0 (sourceStartY b+1+(j.val:Int)) 2)
        (northRunTile false s b j) =
      tile2 ym (.north (.northPath (trans s b) j.val)) yp
        (if j.val+1<count s b then .north (.northPath (trans s b) (j.val+1))
          else .north (.bridge (trans s b) 0 false)) := by
    funext e
    by_cases hj : j.val+1<count s b
    · have hn : j.val+1≠count s b := by omega
      simp [shiftedStoreTile,storeX,pos_eq_iff,below,ne_of_lt low,hn,
        northRunTile,tile2,hj]
    · have heq : j.val+1=count s b := by have := j.isLt; omega
      by_cases he : e=yp
      · subst e
        simp [shiftedStoreTile,storeX,pos_eq_iff,below,heq,tile2,hj,yp,ym]
      · simp [shiftedStoreTile,storeX,pos_eq_iff,below,ne_of_lt low,he,
          northRunTile,tile2,hj]
  simp only [liftRaw,shift,shiftTile,native,
    show ¬pos 0 (sourceStartY b+1+(j.val:Int)) 2=pos 0 (height s b) 2 by
      simp [pos_eq_iff,ne_of_lt low],if_false]
  rw [wrap_pair]
  by_cases hj : j.val+1<count s b <;>
    simp [move,position,tile,input,output,inputPort,query,hj]

theorem lift_terminal (s : State) (b : Bool) :
    (evenTerminal false s b).flatMap (liftRaw s b) =
      [move s b .bridge,move s b .turn,move s b .jog,
       move s b .dropTop,move s b .drop,move s b .last] := by
  have shift (x z : Int) : northShift (height s b) (pos x (height s b) z) =
      pos x (height s b+1) z := by simp [northShift_pos]
  have away (x z : Int) (t : PhysicalTile 3 Label)
      (h : ¬(x=2 ∧ z=0)) :
      nativeStoreTile false s b (pos x (height s b+1) z) t=wrapNative s t := by
    apply native_away
    simpa [storeSite,pos_eq_iff] using h
  have bridgeNative : nativeStoreTile false s b (storeBridge false s b).1
      (storeBridge false s b).2=wrapNative s (storeBridge false s b).2 := by
    apply native_away
    simp [storeBridge,storeSite,storeX,pos_eq_iff]
  have shiftTile (x z : Int) (t : PhysicalTile 3 Label) :
      shiftedStoreTile false s b (pos x (height s b) z) t =
        fun e => if x=0 ∧ z=2 ∧ e=ym then
          some (.north (.bridge (trans s b) 0 true)) else t e := by
    funext e
    have hy : height s b≠height s b-1 := by omega
    simp [shiftedStoreTile,storeX,pos_eq_iff,hy,and_assoc,trans]
  have lastNative :
      nativeStoreTile false s b (pos 2 (height s b+1) 0)
        (tile2 zp (.north (.evenDrop (trans s b) 1)) xp
          (.north (.returnPath (trans s b) 0))) = tile s b .last := by
    funext e
    cases ht : hasTail s <;> by_cases hz : e=zp <;> by_cases hx : e=xp <;>
      by_cases hm : e=zm <;>
      simp_all [nativeStoreTile,storeSite,wrapNative,wrapped,tile,tile2,
        input,output,inputPort,query,ht,xp,zp,zm]
  simp only [evenTerminal,List.flatMap_cons,List.flatMap_nil,liftRaw,shift,
    shiftTile,storeX,bridgeNative]
  simp only [pos_eq_iff]
  simp only [show (0:Int)≠2 by decide,show (1:Int)≠0 by decide,
    show (1:Int)≠2 by decide,show (2:Int)≠0 by decide,
    and_self,true_and,and_true,false_and,and_false,if_true,if_false,
    List.cons_append,List.nil_append]
  have no00 : ¬((0:Int)=2 ∧ (2:Int)=0) := by decide
  have no12 : ¬((1:Int)=2 ∧ (2:Int)=0) := by decide
  have no22 : ¬((2:Int)=2 ∧ (2:Int)=0) := by decide
  have no21 : ¬((2:Int)=2 ∧ (1:Int)=0) := by decide
  have away02 := fun t => away 0 2 t no00
  have away12 := fun t => away 1 2 t no12
  have away22 := fun t => away 2 2 t no22
  have away21 := fun t => away 2 1 t no21
  simp only [away02,away12,away22,away21]
  have first : (fun e => if e=ym then some (.north (.bridge (trans s b) 0 true))
      else tile2 ym (.north (.northPath (trans s b) (count s b))) xp
        (.north (.evenJog (trans s b) 0)) e) =
      tile2 ym (.north (.bridge (trans s b) 0 true)) xp
        (.north (.evenJog (trans s b) 0)) := by
    funext e; simp only [tile2]; split_ifs <;> rfl
  rw [first,lastNative]
  simp [storeBridge,wrap_pair,move,position,tile,input,output,inputPort,query,storeX]

theorem store_source (s : State) (b : Bool) :
    (shiftedStorePiece false s b).map (fun (q,t) =>
      (q,nativeStoreTile false s b q t)) = (roles s b).map (move s b) := by
  rw [native_flatMap,Q6StructuralEvenStoreStart.rawStore_eq]
  simp only [List.flatMap_append,lift_front,lift_terminal]
  have run : (Q6StructuralEvenStoreStart.rawRun s b).flatMap (liftRaw s b) =
      (List.finRange (count s b)).map (fun j => move s b (.run j.val)) := by
    change ((List.finRange (count s b)).map _).flatMap _ = _
    rw [List.flatMap_map]
    have hf : (fun j : Fin (count s b) => liftRaw s b
        (pos 0 (sourceStartY b+1+(j.val:Int)) 2,northRunTile false s b j)) =
        fun j => [move s b (.run j.val)] := by funext j; exact lift_run s b j
    rw [hf]
    have singleton_map {α β : Type} (l : List α) (f : α → β) :
        (l.flatMap fun x => [f x]) = l.map f := by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.flatMap_cons,List.map_cons,List.singleton_append,ih]
    exact singleton_map _ _
  rw [run]
  simp [roles,List.map_append,List.map_map]

theorem store_segment (s : State) (b : Bool) :
    seg s b .store = (roles s b).map (spelledMove s b) := by
  simp only [seg,spellMoves,store_source,List.map_map] <;> rfl
theorem store_length (s : State) (b : Bool) :
    (seg s b .store).length=count s b+9 := by rw [store_segment,List.length_map,roles_length]

theorem roles_index (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    (roles s b)[ordinal s b r]?=some r := by
  have hc := (source_bounds b (step s b).1).1
  cases r with
  | run j =>
    have hj : j<count s b := hr
    have hmap : j<((List.finRange (count s b)).map (fun j => StoreRole.run j.val)).length := by
      simpa using hj
    simp only [roles,ordinal,List.append_assoc]
    rw [List.getElem?_append_right (by simp <;> omega)]
    simp only [List.length_cons,List.length_nil]
    rw [show 3+j-3=j by omega,List.getElem?_append_left hmap,
      List.getElem?_eq_getElem hmap]
    simp
  | _ =>
    simp only [roles,ordinal,List.append_assoc,List.getElem?_append,
      List.length_cons,List.length_nil,List.length_map,List.length_finRange] <;>
      (split_ifs <;> first | (exfalso; omega) | (simp_all <;> omega))

theorem cell_role (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    cell s b (8+ordinal s b r)=spelledMove s b r := by
  have bound : ordinal s b r < (seg s b .store).length := by
    rw [store_length]; exact ordinal_bound s b r hr
  have h := cell_seg s b .store (ordinal s b r) bound
  rw [Q6StructuralEvenStoreStart.store_start_index] at h
  have hh : (seg s b .store)[ordinal s b r]?=some (spelledMove s b r) := by
    rw [store_segment,List.getElem?_map,roles_index s b r hr] <;> rfl
  rw [List.getElem?_eq_getElem bound] at hh
  exact h.trans (Option.some.inj hh)

def nextRole (s : State) (b : Bool) : StoreRole → StoreRole
  | .start => .up | .up => .corner | .corner => .run 0
  | .run j => if j+1<count s b then .run (j+1) else .bridge
  | .bridge => .turn | .turn => .jog | .jog => .dropTop
  | .dropTop => .drop | .drop => .last | .last => .last

theorem next_valid (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    Valid s b (nextRole s b r) := by
  cases r with
  | corner =>
    change 0<count s b
    have hc : 12≤count s b := (source_bounds b (step s b).1).1
    omega
  | run j =>
    simp only [nextRole]
    split_ifs with hj
    · exact hj
    · trivial
  | _ => trivial

theorem next_ordinal (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r)
    (hne : r≠.last) : ordinal s b (nextRole s b r)=ordinal s b r+1 := by
  cases r <;> simp only [nextRole,ordinal,Valid] at * <;> try contradiction
  all_goals try omega
  split_ifs <;> simp only [ordinal] <;> omega

theorem return_count_pos (w : Bool) : 0<(returnPoints false w).length := by
  cases w <;> simp [returnPoints,evenReturnPoints]

/-- This is the actual original shifted/native return index zero, with the
written-bit-dependent second face retained in the source expression. -/
def returnFirst (s : State) (b : Bool) : PhysicalMove 3 Label :=
  let i : Fin (returnPoints false (step s b).1).length := ⟨0,return_count_pos _⟩
  let pt := returnPoint false (step s b).1 i
  let q := northShift (height s b) (pos pt.1 pt.2.1 pt.2.2)
  (q,nativeReturnTile false s b q (shiftedReturnTile false s b i))

def doubleFirst (s : State) (b : Bool) : PhysicalMove 3 Label :=
  let pt := Q6StructuralEvenStation.doublePoint (height s b+1) 0
  (pos pt.1 pt.2.1 pt.2.2,Q6StructuralEvenStation.doubleTile s b 0)
def exitMove (s : State) (b : Bool) : PhysicalMove 3 Label :=
  if hasTail s then doubleFirst s b else returnFirst s b
def spellMove (m : PhysicalMove 3 Label) : PhysicalMove 3 String := (m.1,spellTile m.2)
def nextMove (s : State) (b : Bool) (r : StoreRole) : PhysicalMove 3 Label :=
  if r=.last then exitMove s b else move s b (nextRole s b r)

theorem doubleFirst_position (s : State) (b : Bool) :
    (doubleFirst s b).1=pos 2 (height s b+1) (-1) := by
  simp [doubleFirst,Q6StructuralEvenStation.doublePoint,Q6StructuralEvenStation.doublePoints]
theorem doubleFirst_faces (s : State) (b : Bool) :
    (doubleFirst s b).2=tile2 zp (.doubleIn false s b) zm (.doubleEdge false s b 0) := by
  funext d
  simp [doubleFirst,Q6StructuralEvenStation.doubleTile,Q6StructuralEvenStation.doublePoint,
    Q6StructuralEvenStation.doublePoints,toward,tile2]
theorem returnFirst_position (s : State) (b : Bool) :
    (returnFirst s b).1=pos 3 (height s b+1) 0 := by
  cases hw : (step s b).1 <;>
    simp [returnFirst,returnPoint,returnPoints,evenReturnPoints,hw,height,sourceStoreY,
      northShift_pos]
theorem returnFirst_faces (s : State) (b : Bool) (ht : hasTail s=false) :
    (returnFirst s b).2=tile2 xm (.north (.returnPath (trans s b) 0))
      (if (step s b).1 then yp else zp) (.north (.returnPath (trans s b) 1)) := by
  funext d
  cases hw : (step s b).1 <;>
    simp [returnFirst,nativeReturnTile,wrapNative,ht,shiftedReturnTile,crossesDown,crossesIn,
      returnTile,returnPoint,returnPoints,evenReturnPoints,predecessor,successor,toward,
      hw,sourceStoreY,tile2]

theorem finRange_map_prefix {α : Type} (n : Nat) (hn : 0<n) (f : Fin n → α) :
    ∃ rest, (List.finRange n).map f=f ⟨0,hn⟩::rest := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ,List.map_cons]
    exact ⟨_,rfl⟩
theorem finRange_flatMap_prefix {α : Type} (n : Nat) (hn : 0<n)
    (f : Fin n → List α) (a : α) (l : List α) (hf : f ⟨0,hn⟩=a::l) :
    ∃ rest, (List.finRange n).flatMap f=a::rest := by
  cases n with
  | zero => omega
  | succ n =>
    have hz : (0 : Fin (n+1))=⟨0,hn⟩ := Fin.ext (by simp)
    have hf0 : f (0 : Fin (n+1))=a::l := (congrArg f hz).trans hf
    rw [List.finRange_succ,List.flatMap_cons,hf0]
    exact ⟨_,rfl⟩

theorem double_prefix (s : State) (b : Bool) :
    ∃ rest, Q6StructuralEvenStation.doublePiece s b=doubleFirst s b::rest := by
  let f : Fin 28 → PhysicalMove 3 Label := fun i =>
    let pt := Q6StructuralEvenStation.doublePoint (height s b+1) i
    (pos pt.1 pt.2.1 pt.2.2,Q6StructuralEvenStation.doubleTile s b i)
  have h := finRange_map_prefix 28 (by decide) f
  have hz : (⟨0, by decide⟩ : Fin 28) = 0 := Fin.ext (by simp)
  rw [hz] at h
  simpa only [Q6StructuralEvenStation.doublePiece,doubleFirst,height,f] using h
theorem return_prefix (s : State) (b : Bool) :
    ∃ rest, (shiftedReturnPiece false s b).map (fun (q,t) =>
      (q,nativeReturnTile false s b q t))=returnFirst s b::rest := by
  have firstNotDown : crossesDown false (step s b).1 ⟨0,return_count_pos _⟩=false := by
    cases hw : (step s b).1 <;>
      simp [crossesDown,returnPoint,returnPoints,evenReturnPoints,successor,hw,sourceStoreY]
  have head : ∃ rest, shiftedReturnPiece false s b =
      (let i : Fin (returnPoints false (step s b).1).length := ⟨0,return_count_pos _⟩
       let pt := returnPoint false (step s b).1 i
       (northShift (height s b) (pos pt.1 pt.2.1 pt.2.2),shiftedReturnTile false s b i))::rest := by
    unfold shiftedReturnPiece
    apply finRange_flatMap_prefix _ (return_count_pos _) _ _ []
    simp only [firstNotDown,Bool.false_eq_true,if_false]
  obtain ⟨rest,he⟩ := head
  rw [he,List.map_cons]
  exact ⟨_,rfl⟩

theorem after_store_prefix (s : State) (b : Bool) :
    ∃ rest, after s b .store=spellMove (exitMove s b)::rest := by
  cases ht : hasTail s with
  | true =>
    obtain ⟨rest,he⟩ := double_prefix s b
    simp only [after,seg,exitMove,ht,if_true,spellMoves,he,List.map_cons,List.cons_append]
    exact ⟨_,rfl⟩
  | false =>
    obtain ⟨rest,he⟩ := return_prefix s b
    simp only [after,seg,exitMove,ht,Bool.false_eq_true,if_false,spellMoves,List.map_nil,
      List.nil_append,he,List.map_cons,List.cons_append]
    exact ⟨_,rfl⟩

theorem cell_exit (s : State) (b : Bool) :
    cell s b (8+(count s b+9))=spellMove (exitMove s b) := by
  obtain ⟨rest,he⟩ := after_store_prefix s b
  unfold cell
  rw [route_split s b .store,he]
  have hbefore : (before s b .store).length=8 :=
    Q6StructuralEvenStoreStart.store_start_index s b
  rw [List.getD_eq_getElem?_getD,List.append_assoc,
    List.getElem?_append_right (by rw [hbefore]; omega)]
  rw [hbefore,show 8+(count s b+9)-8=count s b+9 by omega,
    List.getElem?_append_right (by rw [store_length])]
  rw [store_length,Nat.sub_self,List.getElem?_cons_zero] <;> rfl

theorem cell_next (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    cell s b (8+ordinal s b r+1)=spellMove (nextMove s b r) := by
  by_cases he : r=.last
  · subst r
    rw [show 8+ordinal s b .last+1=8+(count s b+9) by simp only [ordinal]; omega,cell_exit] <;> rfl
  · have h := cell_role s b (nextRole s b r) (next_valid s b r hr)
    rw [next_ordinal s b r hr he] at h
    simpa only [nextMove,if_neg he,Nat.add_assoc,spelledMove,spellMove,move] using h

theorem role_geometry (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    nbr (position s b r) (output s r)=(nextMove s b r).1 := by
  have hc := source_bounds b (step s b).1
  cases r with
  | run j =>
    have hj : j<count s b := hr
    by_cases hn : j+1<count s b
    · simp only [nextMove,nextRole,hn,if_true,if_false,move,position,output] <;>
        (ext axis; fin_cases axis <;>
          simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
            xp,xm,yp,ym,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)
    · have he : sourceStartY b+1+(j:Int)+1=height s b := by dsimp [height,count] at *; omega
      simp only [nextMove,nextRole,hn,if_true,if_false,move,position,output] <;>
        (ext axis; fin_cases axis <;>
          simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
            xp,xm,yp,ym,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)
  | last =>
    simp only [nextMove,if_pos rfl,exitMove,output,position]
    cases ht : hasTail s <;> simp only [ht,Bool.false_eq_true,if_true,if_false]
    · rw [returnFirst_position]
      ext axis; fin_cases axis <;> simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
        xp,xm,yp,ym,zp,zm]
    · rw [doubleFirst_position]
      ext axis; fin_cases axis <;> simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
        xp,xm,yp,ym,zp,zm]
  | _ =>
    simp only [nextMove,nextRole,move,position,output] <;>
      (ext axis; fin_cases axis <;>
        simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
            xp,xm,yp,ym,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)

theorem role_outDir (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    outDir s b (8+ordinal s b r)=output s r := by
  apply outDir_eq
  rw [cell_role s b r hr,cell_next s b r hr]
  exact role_geometry s b r hr

theorem role_inDir (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    inDir s b (8+ordinal s b r)=input r := by
  have hc := (source_bounds b (step s b).1).1
  have prev (a c : StoreRole) (ha : Valid s b a)
      (hindex : 8+ordinal s b c=(8+ordinal s b a)+1)
      (hdir : (output s a).opposite=input c) :
      inDir s b (8+ordinal s b c)=input c := by
    rw [hindex]
    change (outDir s b (8+ordinal s b a)).opposite=_
    rw [role_outDir s b a ha,hdir]
  cases r with
  | start =>
    change (outDir s b 7).opposite=xp
    rw [Q6StructuralEvenStoreStart.branchLow_outDir] <;> rfl
  | up => exact prev .start .up trivial rfl rfl
  | corner => exact prev .up .corner trivial rfl rfl
  | run j =>
    cases j with
    | zero => exact prev .corner (.run 0) trivial rfl rfl
    | succ j =>
      exact prev (.run j) (.run (j+1)) (by dsimp [Valid] at *; omega)
        (by simp only [ordinal]; omega) rfl
  | bridge =>
    exact prev (.run (count s b-1)) .bridge (by dsimp only [Valid,count]; omega)
      (by simp only [ordinal,count]; omega) rfl
  | turn => exact prev .bridge .turn trivial (by simp only [ordinal]; omega) rfl
  | jog => exact prev .turn .jog trivial (by simp only [ordinal]; omega) rfl
  | dropTop => exact prev .jog .dropTop trivial (by simp only [ordinal]; omega) rfl
  | drop => exact prev .dropTop .drop trivial (by simp only [ordinal]; omega) rfl
  | last => exact prev .drop .last trivial (by simp only [ordinal]; omega) rfl

theorem role_support (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    Support s b (8+ordinal s b r) := by
  intro d hd
  rw [cell_role s b r hr] at hd
  have ht : tile s b r d≠none := (spellTile_blank _ _).not.mp hd
  rcases tile_support s b r d ht with hi | ho
  · exact Or.inl (hi.trans (role_inDir s b r hr).symm)
  · exact Or.inr (Or.inl (ho.trans (role_outDir s b r hr).symm))

theorem next_input_face (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    (nextMove s b r).2 (output s r).opposite=some (query s b r) := by
  cases r with
  | run j =>
    by_cases hj : j+1<count s b <;>
      simp [nextMove,nextRole,hj,move,tile,tile2,input,output,query,inputPort,yp,ym,Direction.opposite,AxisSign.opposite]
  | last =>
    cases ht : hasTail s <;> simp only [nextMove,exitMove,output,query,ht,
      Bool.false_eq_true,if_true,if_false]
    · rw [returnFirst_faces s b ht]
      simp [tile2,xp,xm,Direction.opposite,AxisSign.opposite]
    · rw [doubleFirst_faces]
      simp [tile2,zm,zp,Direction.opposite,AxisSign.opposite]
  | _ => simp [nextMove,nextRole,move,tile,tile2,input,output,query,inputPort,
      xp,xm,yp,ym,zp,zm,Direction.opposite,AxisSign.opposite]

end Tile.Section4.Round3.R5StarQ6EvenStoreReceivers.NativeGeometry

namespace Tile.Section4.Round3.R5StarQ6EvenStoreReceivers.NativeFibre
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralStation (wrapNative nativeStoreTile nativeReturnTile nativeLoTile
  firstGuideTile patchedGuidePiece forkTile)
open Q6StructuralEvenStation (reader native spellTile evenSpell family)
open Q6StructuralEvenRoute
open R5StarQ6EvenStoreReceivers.NativeGeometry

inductive Tag where
  | sb | sc | north (j : Nat) | bridge (b : Bool) | jog (i : Fin 2) | drop (i : Fin 2)
  | ret | double
  deriving DecidableEq
def key : Label → Option (State × Bool × Tag)
  | .north (.store tr .saSb) => some (tr.current,tr.readBit,.sb)
  | .north (.store tr .sbSc) => some (tr.current,tr.readBit,.sc)
  | .north (.northPath tr j) => some (tr.current,tr.readBit,.north j)
  | .north (.bridge tr n b) => if n.val=0 then some (tr.current,tr.readBit,.bridge b) else none
  | .north (.evenJog tr i) => some (tr.current,tr.readBit,.jog i)
  | .north (.evenDrop tr i) => some (tr.current,tr.readBit,.drop i)
  | .north (.returnPath tr j) => if j=0 then some (tr.current,tr.readBit,.ret) else none
  | .doubleIn _ s b => some (s,b,.double)
  | .downDown l => key l
  | _ => none

def queryTag (s : State) (b : Bool) : StoreRole → Tag
  | .start => .sb | .up => .sc | .corner => .north 0
  | .run j => if j+1<count s b then .north (j+1) else .bridge false
  | .bridge => .bridge true | .turn => .jog 0 | .jog => .jog 1
  | .dropTop => .drop 0 | .drop => .drop 1
  | .last => if hasTail s then .double else .ret

theorem wrapped_key (s : State) (l : Label) : key (wrapped s l)=key l := by
  cases ht : hasTail s <;> simp [wrapped,ht,key]
theorem query_key (s : State) (b : Bool) (r : StoreRole) :
    key (query s b r)=some (s,b,queryTag s b r) := by
  cases r <;> simp only [query,queryTag]
  all_goals try split_ifs
  all_goals simp [inputPort,wrapped_key,key,R5StarQ6EvenStoreReceivers.NativeGeometry.trans,transition]
theorem query_tag_double (s : State) (b : Bool) (r : StoreRole)
    (h : queryTag s b r=.double) : r=.last ∧ hasTail s=true := by
  cases r <;> simp only [queryTag] at h
  all_goals try split_ifs at h
  all_goals simp_all
theorem query_tag_ret (s : State) (b : Bool) (r : StoreRole)
    (h : queryTag s b r=.ret) : r=.last ∧ hasTail s=false := by
  cases r <;> simp only [queryTag] at h
  all_goals try split_ifs at h
  all_goals simp_all

def NoKey (t : PhysicalTile 3 Label) : Prop := ∀ d, (t d).bind key=none
theorem no_key_contra (s : State) (b : Bool) (r : StoreRole)
    (t : PhysicalTile 3 Label) (d : Direction 3) (h : NoKey t)
    (hf : t d=some (query s b r)) : False := by
  have hh := h d
  rw [hf,Option.bind_some,query_key] at hh
  cases hh
theorem wrap_key (s : State) (t : PhysicalTile 3 Label) (d : Direction 3) :
    (wrapNative s t d).bind key=(t d).bind key := by
  cases ht : hasTail s <;> cases hf : t d <;> simp [wrapNative,ht,hf,key]
theorem wrap_noKey (s : State) (t : PhysicalTile 3 Label) (h : NoKey t) :
    NoKey (wrapNative s t) := by intro d; rw [wrap_key]; exact h d

theorem input_key_state (s : State) (b : Bool) (r : StoreRole) :
    key (inputPort s b r)=none ∨ ∃ tag, key (inputPort s b r)=some (s,b,tag) := by
  cases r <;> simp [inputPort,wrapped_key,key,R5StarQ6EvenStoreReceivers.NativeGeometry.trans,transition]
theorem store_key_state (s : State) (b : Bool) (r : StoreRole) (d : Direction 3)
    (s' : State) (b' : Bool) (tag : Tag)
    (h : (tile s b r d).bind key=some (s',b',tag)) : s=s' ∧ b=b' := by
  unfold tile tile2 at h
  split_ifs at h
  · simp only [Option.bind_some] at h
    rcases input_key_state s b r with hn | ⟨tag',he⟩
    · rw [hn] at h; cases h
    · rw [he] at h
      have heq := Option.some.inj h
      exact ⟨congrArg Prod.fst heq,congrArg (fun v => v.2.1) heq⟩
  · rw [Option.bind_some,query_key] at h
    have heq := Option.some.inj h
    exact ⟨congrArg Prod.fst heq,congrArg (fun v => v.2.1) heq⟩
  · cases h

/-- Small projections of the existing symbolic query tag, used only to
factor the receiving proof. They do not enumerate states or source tiles. -/
private def tagRole : Tag → StoreRole
  | .sb => .up | .sc => .corner | .north j => .run j
  | .bridge b => if b then .turn else .bridge
  | .jog i => if i.val=0 then .jog else .dropTop
  | .drop i => if i.val=0 then .drop else .last
  | .ret | .double => .start

private def tagDirection : Tag → Direction 3
  | .sb | .sc => zp
  | .north _ | .bridge _ => yp
  | .jog _ | .ret => xp
  | .drop _ | .double => zm

private theorem input_key_role (s : State) (b : Bool) (r : StoreRole) (tag : Tag)
    (h : key (inputPort s b r)=some (s,b,tag)) :
    r≠.start ∧ tagRole tag=r := by
  cases r <;>
    simp [inputPort,wrapped_key,key,R5StarQ6EvenStoreReceivers.NativeGeometry.trans,transition] at h <;>
    subst tag <;> simp [tagRole]

private theorem query_tag_role (s : State) (b : Bool) (r : StoreRole) (h : r≠.last) :
    tagRole (queryTag s b r)=nextRole s b r := by
  cases r <;> simp only [queryTag,nextRole]
  all_goals try split_ifs
  all_goals first | rfl | exact (h rfl).elim

private theorem query_tag_direction (s : State) (b : Bool) (r : StoreRole) :
    tagDirection (queryTag s b r)=output s r := by
  cases r <;> simp only [queryTag,output]
  all_goals try split_ifs
  all_goals rfl

/-- Structural original-role inverse. First recover the original state/bit;
then distinguish the receiver's input from output. A single tag projection
identifies the input role, while an output contact would reverse a face
without changing its direction. No pairwise role-product reduction. -/
theorem store_query_unique (s s' : State) (b b' : Bool)
    (r r' : StoreRole) (hr : Valid s b r) (hr' : Valid s' b' r')
    (hf : tile s' b' r' (output s r).opposite=some (query s b r)) :
    tile s' b' r'=(nextMove s b r).2 := by
  have hk := congrArg (fun v : Option Label => v.bind key) hf
  rw [Option.bind_some,query_key] at hk
  obtain ⟨hs,hb⟩ := store_key_state s' b' r' _ s b (queryTag s b r) hk
  subst s'; subst b'
  have hn : tile s b r' (output s r).opposite ≠ none := by
    rw [hf]
    intro h
    cases h
  rcases tile_support s b r' _ hn with hi | ho
  · rw [hi,input_face] at hf
    have hk' := congrArg key (Option.some.inj hf)
    rw [query_key] at hk'
    obtain ⟨hne,hrole⟩ := input_key_role s b r' (queryTag s b r) hk'
    have hlast : r≠.last := by
      intro he
      have hz : tagRole (queryTag s b r)=.start := by
        rw [he]
        cases ht : hasTail s <;> simp [queryTag,tagRole,ht]
      exact hne (hrole.symm.trans hz)
    have he : r'=nextRole s b r := hrole.symm.trans (query_tag_role s b r hlast)
    rw [he]
    simp only [nextMove,if_neg hlast,move]
  · rw [ho,output_face] at hf
    have hk' := congrArg key (Option.some.inj hf)
    have hh : some (s,b,queryTag s b r')=some (s,b,queryTag s b r) := by
      simpa only [query_key] using hk'
    have ht := congrArg (fun v : State × Bool × Tag => v.2.2) (Option.some.inj hh)
    have hd : output s r'=output s r := by
      simpa only [query_tag_direction] using congrArg tagDirection ht
    exact ((output s r).opposite_ne_self (ho.trans hd)).elim

theorem roles_valid (s : State) (b : Bool) (r : StoreRole) (h : r ∈ roles s b) :
    Valid s b r := by
  simp only [roles,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (h | h) | h
  · rcases h with rfl | rfl | rfl <;> trivial
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact j.isLt
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
theorem store_source_cases (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ (shiftedStorePiece false s b).map (fun (q,t) =>
      (q,nativeStoreTile false s b q t))) :
    ∃ r, Valid s b r ∧ t=tile s b r := by
  rw [store_source] at h
  obtain ⟨r,hr,he⟩ := List.mem_map.mp h
  exact ⟨r,roles_valid s b r hr,(congrArg Prod.snd he).symm⟩

theorem double_key (s : State) (b : Bool) (i : Fin 28) (d : Direction 3)
    (v : State × Bool × Tag)
    (h : (Q6StructuralEvenStation.doubleTile s b i d).bind key=some v) :
    i.val=0 ∧ (s,b,Tag.double)=v := by
  unfold Q6StructuralEvenStation.doubleTile at h
  split_ifs at h <;> simp_all [key]
theorem double_query_unique (s s' : State) (b b' : Bool) (r : StoreRole) (i : Fin 28)
    (hf : Q6StructuralEvenStation.doubleTile s' b' i (output s r).opposite=
      some (query s b r)) :
    Q6StructuralEvenStation.doubleTile s' b' i=(nextMove s b r).2 := by
  have hk := congrArg (fun v : Option Label => v.bind key) hf
  rw [Option.bind_some,query_key] at hk
  obtain ⟨hi,he⟩ := double_key s' b' i _ _ hk
  have hs : s'=s := congrArg Prod.fst he
  have hb : b'=b := congrArg (fun v => v.2.1) he
  have htag : queryTag s b r=.double := (congrArg (fun v => v.2.2) he).symm
  obtain ⟨rfl,ht⟩ := query_tag_double s b r htag
  subst s'; subst b'
  have hz : i=0 := Fin.ext hi
  subst i
  simp [nextMove,exitMove,ht,doubleFirst]

def returnMove (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) : PhysicalMove 3 Label :=
  let pt := returnPoint false (step s b).1 i
  let q := northShift (height s b) (pos pt.1 pt.2.1 pt.2.2)
  (q,nativeReturnTile false s b q (shiftedReturnTile false s b i))

theorem return_key (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) (d : Direction 3)
    (v : State × Bool × Tag) (h : ((returnMove s b i).2 d).bind key=some v) :
    i.val=0 ∧ (s,b,Tag.ret)=v := by
  dsimp only [returnMove] at h
  unfold nativeReturnTile at h
  split_ifs at h <;> try (simp [key] at h)
  rw [wrap_key] at h
  unfold shiftedReturnTile at h
  split_ifs at h <;> try (simp [key] at h)
  unfold returnTile at h
  split_ifs at h <;> simp_all [key,R5StarQ6EvenStoreReceivers.NativeGeometry.trans,transition]
theorem return_query_unique (s s' : State) (b b' : Bool) (r : StoreRole)
    (i : Fin (returnPoints false (step s' b').1).length)
    (hf : (returnMove s' b' i).2 (output s r).opposite=some (query s b r)) :
    (returnMove s' b' i).2=(nextMove s b r).2 := by
  have hk := congrArg (fun v : Option Label => v.bind key) hf
  rw [Option.bind_some,query_key] at hk
  obtain ⟨hi,he⟩ := return_key s' b' i _ _ hk
  have hs : s'=s := congrArg Prod.fst he
  have hb : b'=b := congrArg (fun v => v.2.1) he
  have htag : queryTag s b r=.ret := (congrArg (fun v => v.2.2) he).symm
  obtain ⟨rfl,ht⟩ := query_tag_ret s b r htag
  subst s'; subst b'
  have hz : i=⟨0,return_count_pos _⟩ := Fin.ext hi
  subst i
  simp [nextMove,exitMove,ht,returnMove,returnFirst]

private theorem raw_reader_noKey (p : Parity) (s : State) (b : Bool) (r : Role) :
    NoKey (rawTile p s b r) := by
  intro d
  cases r <;> simp only [rawTile]
  all_goals try split_ifs
  all_goals rfl

private theorem down_bind_key (v : Option Label) :
    (v.map Label.downDown).bind key=v.bind key := by
  cases v <;> rfl

theorem reader_noKey (s : State) (b : Bool) (r : Role) : NoKey (reader s b r) := by
  intro d
  unfold Q6StructuralEvenStation.reader
  split_ifs
  · exact raw_reader_noKey false s b r d
  · unfold readerTile
    split_ifs
    · rfl
    · rfl
    · rw [down_bind_key]
      exact raw_reader_noKey false s b r d
    · exact raw_reader_noKey false s b r d
theorem returnBridge_noKey (s : State) (b : Bool) :
    NoKey (nativeReturnTile false s b (returnBridge false s b).1 (returnBridge false s b).2) := by
  have hbase : NoKey (returnBridge false s b).2 := by
    intro d
    change (tile2 yp (.north (.bridge (transition false s b) 1 false))
      ym (.north (.bridge (transition false s b) 1 true)) d).bind key = none
    unfold tile2
    split_ifs <;> rfl
  intro d
  unfold nativeReturnTile
  split_ifs <;> first
    | rfl
    | exact wrap_noKey s (returnBridge false s b).2 hbase d
theorem nativeLo_noKey (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoKey t) : NoKey (nativeLoTile false s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noKey s t ht d
theorem lo_noKey (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ shiftedLoTail false s b) : NoKey (nativeLoTile false s b q t) := by
  apply nativeLo_noKey
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,List.map_cons,
    List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    intro d <;> simp only [tile2] <;> split_ifs <;> rfl
theorem marker_noKey (s : State) (i : Fin 90) : NoKey (Q6StructuralTail.markerTile false s i) := by
  intro d
  unfold Q6StructuralTail.markerTile Q6StructuralTail.markerIncoming Q6StructuralTail.markerOutgoing
  split_ifs <;> rfl
theorem guide_noKey (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoKey (firstGuideTile false s b q (Q6StructuralGuide.guideTile false (step s b).2 i)) := by
  intro d
  unfold firstGuideTile Q6StructuralGuide.guideTile
  split_ifs <;> rfl
theorem fork_noKey (s : State) (b : Bool) : NoKey (forkTile false s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

def TypedCase (s : State) (b : Bool) (t : PhysicalTile 3 Label) : Prop :=
  (∃ r, Valid s b r ∧ t=tile s b r) ∨
  (∃ i : Fin 28, t=Q6StructuralEvenStation.doubleTile s b i) ∨
  (∃ i : Fin (returnPoints false (step s b).1).length, t=(returnMove s b i).2) ∨ NoKey t

theorem native_cases (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ native s b) : TypedCase s b t := by
  simp only [Q6StructuralEvenStation.native,List.mem_append,or_assoc] at hm
  rcases hm with hr | hs | hd | ht | hl
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    have he' := congrArg Prod.snd he
    dsimp only at he'
    rw [←he']
    exact Or.inr (Or.inr (Or.inr (reader_noKey s b r)))
  · exact Or.inl (store_source_cases s b q t hs)
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      exact Or.inr (Or.inl ⟨i,(congrArg Prod.snd he).symm⟩)
    · simp at hd
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hm
    dsimp only at he
    split_ifs at he <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    · rcases he with he | he
      · cases he
        exact Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))
      · cases he
        exact Or.inr (Or.inr (Or.inr (returnBridge_noKey s b)))
    · cases he
      exact Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hl
    cases he
    exact Or.inr (Or.inr (Or.inr (lo_noKey s b q0 t0 hm)))

theorem query_spells (s : State) (b : Bool) (r : StoreRole) :
    evenSpell (query s b r)=Q6StructuralSpelling.labelSpell (query s b r) := by
  cases r <;> simp only [query,inputPort,wrapped]
  all_goals split_ifs <;> rfl
theorem query_idx (s : State) (b : Bool) (r : StoreRole) :
    OwnedSpellInj.labelIdx (query s b r)=0 ∨
    OwnedSpellInj.labelIdx (query s b r)=1 ∨
    OwnedSpellInj.labelIdx (query s b r)=5 := by
  cases r <;> simp only [query,inputPort,wrapped]
  all_goals split_ifs <;> simp [OwnedSpellInj.labelIdx]
theorem detour_no_query (s : State) (b : Bool) (r : StoreRole)
    (i : Fin Q6StructuralEvenStation.detour.length) (d : Direction 3) :
    Q6StructuralEvenStation.detourTile i d ≠ some (evenSpell (query s b r)) := by
  intro hf
  rcases detour_face i d _ hf with he | he | ⟨n,he⟩
  · rw [query_spells] at he
    exact labelSpell_ne_backwriteIn _ he
  · rw [query_spells] at he
    exact labelSpell_ne_backwriteResume _ he
  · rw [query_spells,Q6StructuralEvenStoreStart.evenEdge_spell] at he
    have hc := congrArg String.toList he
    rw [OwnedSpellInjChars.labelSpell_eq,String.toList_ofList,String.toList_ofList] at hc
    have hk := congrArg OwnedSpellInj.labelKey hc
    rw [OwnedSpellInj.labelKey_eq,Q6StructuralEvenStoreStart.evenEdge_key] at hk
    rcases query_idx s b r with h | h | h <;> omega

theorem typed_query_unique (s s' : State) (b b' : Bool) (r : StoreRole)
    (hr : Valid s b r) (t : PhysicalTile 3 Label) (ht : TypedCase s' b' t)
    (hf : t (output s r).opposite=some (query s b r)) : t=(nextMove s b r).2 := by
  rcases ht with ⟨r',hr',rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | hn
  · exact store_query_unique s s' b b' r r' hr hr' hf
  · exact double_query_unique s s' b b' r i hf
  · exact return_query_unique s s' b b' r i hf
  · exact (no_key_contra s b r t _ hn hf).elim

theorem station_query_unique (s s' : State) (b b' : Bool) (r : StoreRole)
    (hr : Valid s b r) (m : PhysicalMove 3 String)
    (hm : m ∈ Q6StructuralEvenStation.stationPiece s' b')
    (hf : m.2 (output s r).opposite=some (evenSpell (query s b r))) :
    m.2=spellTile (nextMove s b r).2 := by
  simp only [Q6StructuralEvenStation.stationPiece,List.mem_append,or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hn | hmark
    · exact congrArg spellTile (typed_query_unique s s' b b' r hr t (native_cases s' b' q t hn) typed)
    · split_ifs at hmark
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hmark
        cases he
        exact (no_key_contra s b r _ _ (marker_noKey (step s' b').2 i) typed).elim
      · simp at hmark
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact (detour_no_query s b r i _ hf).elim
    · simp at hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hg | hfork
    · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
      cases he0; cases he
      exact (no_key_contra s b r _ _ (guide_noKey s' b' _ i) typed).elim
    · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
      dsimp only at he
      rw [he] at typed
      exact (no_key_contra s b r _ _ (fork_noKey s' b') typed).elim

theorem family_query_unique (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t (output s r).opposite=some (evenSpell (query s b r))) :
    t=spellTile (nextMove s b r).2 := by
  obtain ⟨s',b',j,hj,rfl⟩ := (mem_family_iff t).mp ht
  exact station_query_unique s s' b b' r hr _ (List.getElem_mem hj) hf

theorem role_OutFibre (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    OutFibre s b (8+ordinal s b r) := by
  unfold OutFibre
  rw [role_outDir s b r hr,cell_role s b r hr,cell_next s b r hr]
  change spellTile (tile s b r) (output s r) ≠ none ∧
    ∀ x ∈ family.stock,
      (x (output s r).opposite=spellTile (tile s b r) (output s r) ↔
        x=spellTile (nextMove s b r).2)
  rw [spellTile_face,output_face,Option.map_some]
  constructor
  · intro h; cases h
  · intro x hx
    constructor
    · exact family_query_unique s b r hr x hx
    · rintro rfl
      exact (spell_face_iff _ _ _).mpr (next_input_face s b r hr)

/-- Every ORIGINAL even store ordinal, including its last actual continuation. -/
theorem store_StepOK (s : State) (b : Bool) (i : Nat)
    (hi : i < (Q6StructuralEvenRoute.seg s b .store).length) :
    Q6StructuralEvenRoute.StepOK s b (Q6StructuralEvenRoute.segStart s b .store+i) := by
  rw [store_length] at hi
  obtain ⟨r,hr,he⟩ := role_of_ordinal s b i hi
  rw [Q6StructuralEvenStoreStart.store_start_index,←he]
  refine ⟨?_,role_OutFibre s b r hr,role_support s b r hr⟩
  unfold Q6StructuralEvenRoute.Adjacent
  rw [role_outDir s b r hr,cell_role s b r hr,cell_next s b r hr]
  exact role_geometry s b r hr

end Tile.Section4.Round3.R5StarQ6EvenStoreReceivers.NativeFibre

namespace Tile.Section4.Round3.R5StarQ6EvenStoreReceivers
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation (spellTile evenSpell)
open Q6StructuralEvenRoute R5StarQ6EvenStoreReceivers.NativeGeometry R5StarQ6EvenStoreReceivers.NativeFibre
open Q6StructuralSpelling
open OwnedFrame (turnJ turnJ_opp tile_face)
open P5TOwnStrings (HeadIn Sep not_headIn_of_sep)
open R5StarQ6EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory P5SeamRepair.r5InventorySeam

theorem role_mem (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    spellTile (tile s b r) ∈ Q6StructuralEvenStation.family.stock := by
  have hi : ordinal s b r < (seg s b .store).length := by
    rw [store_length]; exact ordinal_bound s b r hr
  have hk := segStart_le s b .store (ordinal s b r) hi
  rw [Q6StructuralEvenStoreStart.store_start_index] at hk
  have hm := cell_mem s b (8+ordinal s b r) hk
  rw [cell_role s b r hr] at hm
  exact hm

theorem role_output (s : State) (b : Bool) (r : StoreRole) :
    spellTile (tile s b r) (output s r)=some (evenSpell (query s b r)) :=
  (spell_face_iff _ _ _).mpr (output_face s b r)

theorem query_evenNs (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    EvenNs (evenSpell (query s b r)) := by
  rcases R5StarQ6EvenStationHeads.station_label _ (role_mem s b r hr)
    (output s r) _ (role_output s b r) with ⟨n,he⟩ | h
  · have typed : query s b r=.north (.lo false .head n) := evenSpell_injective he
    have hk := query_key s b r
    rw [typed] at hk
    cases hk
  · exact h

theorem query_shape (s : State) (b : Bool) (r : StoreRole) :
    (∃ g, query s b r=.north g) ∨
    (∃ g, query s b r=.downDown (.north g)) ∨ query s b r=.doubleIn false s b := by
  cases r <;> simp only [query,inputPort,wrapped]
  all_goals split_ifs
  all_goals first
    | exact Or.inl ⟨_,rfl⟩
    | exact Or.inr (Or.inl ⟨_,rfl⟩)
    | exact Or.inr (Or.inr rfl)

/-- Prefix propagation through a right append (no string evaluation). -/
theorem pre_app {p s : String} (x : String) : (∃ r, s = p ++ r) → ∃ r, s ++ x = p ++ r
  | ⟨r, hr⟩ => ⟨r ++ x, by subst hr; exact String.append_assoc⟩

theorem self_pre (s : String) : ∃ r, s = s ++ r := ⟨"", String.append_empty.symm⟩

theorem base_lit : ∃ r, "c43-r1-north[north17[base," = "c43-r1-north[" ++ r :=
  ⟨"north17[base,", by decide⟩

theorem bridge_lit : ∃ r, "c43-r1-north[north17[bridge," = "c43-r1-north[" ++ r :=
  ⟨"north17[bridge,", by decide⟩

theorem north_prefix (g : NorthPort) :
    ∃ suffix, northPortSpell g="c43-r1-north["++suffix := by
  cases g with
  | bridge tr number outgoing =>
    exact pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ bridge_lit)))))
  | _ => exact pre_app _ (pre_app _ base_lit)

theorem query_prefix (s : State) (b : Bool) (r : StoreRole) :
    (∃ suffix, evenSpell (query s b r)="c43-r1-north["++suffix) ∨
    (∃ suffix, evenSpell (query s b r)="z9-down[z9-down["++suffix) ∨
    (∃ suffix, evenSpell (query s b r)="c43-r1-Q6SER-double-in["++suffix) := by
  rw [query_spells]
  rcases query_shape s b r with ⟨g,he⟩ | ⟨g,he⟩ | he
  · rw [he]
    exact Or.inl (north_prefix g)
  · rw [he]
    right; left
    exact ⟨northPortSpell g++"]]",String.append_assoc⟩
  · rw [he]
    right; right
    exact pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _
      (self_pre "c43-r1-Q6SER-double-in["))))))

theorem query_not_done (s : State) (b : Bool) (r : StoreRole) :
    ¬HeadIn [doneE] (evenSpell (query s b r)) := by
  rcases query_prefix s b r with ⟨suffix,he⟩ | ⟨suffix,he⟩ | ⟨suffix,he⟩
  all_goals rw [he]
  all_goals exact not_headIn_of_sep (by dsimp only [doneE]; decide)

theorem query_not_head (s : State) (b : Bool) (r : StoreRole) :
    evenSpell (query s b r) ≠ R5StarOrientationHeads.outputLabel false := by
  intro he
  have typed : query s b r=.north (.ln false .head 0) := evenSpell_injective he
  have hk := query_key s b r
  rw [typed] at hk
  cases hk

/-- Full-tile whole-star receiver at every actual store output, with the
last-source tail/no-tail seam selected from the original source state. -/
theorem output_receiver (turn : Fin 4) (s : State) (b : Bool) (r : StoreRole)
    (hr : Valid s b r) (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (output s r)).opposite=
      some (FrozenFrames.label turn (evenSpell (query s b r)))) :
    u=FrozenFrames.tile turn (spellTile (nextMove s b r).2) := by
  have hf' : u (turnJ turn (output s r).opposite)=
      some (FrozenFrames.label turn (evenSpell (query s b r))) := by
    simpa only [turnJ_opp] using hf
  rcases R5StarQ6EvenStationOwnership.star_owned turn _ (role_mem s b r hr)
    (output s r) _ (role_output s b r) (query_evenNs s b r hr)
    (output s r).opposite u hu hf' with ⟨y,hy,he⟩ | ⟨hdone,_⟩ | ⟨_,_,hhead⟩
  · obtain ⟨hm,hf⟩ := Family.mem_fibre.mp hy
    exact he.trans (congrArg (FrozenFrames.tile turn)
      (family_query_unique s b r hr y hm hf))
  · exact (query_not_done s b r hdone).elim
  · exact (query_not_head s b r hhead).elim

/-- The exact original full-domain contact target. -/
theorem store_positive_contact
    (turn : Fin 4) (s : Q6StructuralState.State) (b : Bool)
    (i : Nat) (hi : i < (Q6StructuralEvenRoute.seg s b .store).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn
        (Q6StructuralEvenRoute.cell s b
          (Q6StructuralEvenRoute.segStart s b .store+i)).2) u e) :
    e = OwnedFrame.turnJ turn
      (Q6StructuralEvenRoute.inDir s b (Q6StructuralEvenRoute.segStart s b .store+i)) ∨
    (u = FrozenFrames.tile turn
        (Q6StructuralEvenRoute.cell s b (Q6StructuralEvenRoute.segStart s b .store+i+1)).2 ∧
      e.opposite = OwnedFrame.turnJ turn
        (Q6StructuralEvenRoute.inDir s b (Q6StructuralEvenRoute.segStart s b .store+i+1))) := by
  rw [store_length] at hi
  obtain ⟨r,hr,he⟩ := role_of_ordinal s b i hi
  rw [Q6StructuralEvenStoreStart.store_start_index,←he] at hp ⊢
  obtain ⟨d,rfl⟩ : ∃ d,e=turnJ turn d := ⟨(turnJ turn).symm e,by simp⟩
  obtain ⟨l,hs,hf⟩ := R5StarOrientationProjection.positive_faces _ _ _ hp
  have raw : tile s b r d ≠ none := by
    intro hn
    rw [cell_role s b r hr] at hs
    change FrozenFrames.tile turn (spellTile (tile s b r)) (turnJ turn d)=some l at hs
    rw [tile_face,spellTile_face,hn] at hs
    cases hs
  rcases tile_support s b r d raw with hin | hout
  · exact Or.inl (congrArg (turnJ turn) (hin.trans (role_inDir s b r hr).symm))
  · subst d
    have source : FrozenFrames.tile turn (cell s b (8+ordinal s b r)).2
        (turnJ turn (output s r))=
        some (FrozenFrames.label turn (evenSpell (query s b r))) := by
      rw [cell_role s b r hr]
      change FrozenFrames.tile turn (spellTile (tile s b r)) (turnJ turn (output s r))=_
      rw [tile_face,role_output] <;> rfl
    have labelEq := Option.some.inj (hs.symm.trans source)
    have recv := output_receiver turn s b r hr u hu (hf.trans (congrArg some labelEq))
    right
    constructor
    · rw [cell_next s b r hr]
      exact recv
    · change (turnJ turn (output s r)).opposite=
        turnJ turn (outDir s b (8+ordinal s b r)).opposite
      rw [role_outDir s b r hr,turnJ_opp]



/-- Recover the exact original source role and its chronological directions.
The role index is derived from the actual STORE ordinal. -/
theorem store_source_spec (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .store).length) :
    ∃ r : StoreRole, Valid s b r ∧ ordinal s b r = i ∧
      cell s b (segStart s b .store + i) = spelledMove s b r ∧
      inDir s b (segStart s b .store + i) = NativeGeometry.input r ∧
      outDir s b (segStart s b .store + i) = output s r := by
  rw [store_length] at hi
  obtain ⟨r, hr, he⟩ := role_of_ordinal s b i hi
  refine ⟨r, hr, he, ?_, ?_, ?_⟩
  · rw [Q6StructuralEvenStoreStart.store_start_index, ← he]
    exact cell_role s b r hr
  · rw [Q6StructuralEvenStoreStart.store_start_index, ← he]
    exact role_inDir s b r hr
  · rw [Q6StructuralEvenStoreStart.store_start_index, ← he]
    exact role_outDir s b r hr

/-- The actual successor is within the original finite source list, including
the last STORE occurrence. This is a source-list fact, not a placement premise. -/
theorem store_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .store).length) :
    segStart s b .store + i + 1 < (route s b).length := by
  obtain ⟨rest, hrest⟩ := after_store_prefix s b
  have hlen : (route s b).length =
      (before s b .store).length + (seg s b .store).length + (rest.length + 1) := by
    rw [route_split s b .store, hrest]
    simp only [List.length_append, List.length_cons] <;> omega
  dsimp only [segStart]
  omega

/-- The whole-star receiver of the actual output label is the exact next
original even-core tile. No role, namespace, state equality, written bit,
tail restriction, or component-membership premise is supplied by the caller. -/
theorem store_output_receiver
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .store).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u
        (turnJ turn (outDir s b (segStart s b .store + i))).opposite =
      ((cell s b (segStart s b .store + i)).2
        (outDir s b (segStart s b .store + i))).map
          (FrozenFrames.label turn)) :
    u = FrozenFrames.tile turn
      (cell s b (segStart s b .store + i + 1)).2 := by
  rw [store_length] at hi
  obtain ⟨r, hr, he⟩ := role_of_ordinal s b i hi
  rw [Q6StructuralEvenStoreStart.store_start_index, ← he] at hf ⊢
  have hf' : u (turnJ turn (output s r)).opposite =
      some (FrozenFrames.label turn (evenSpell (query s b r))) := by
    simpa only [role_outDir s b r hr, cell_role s b r hr,
      spelledMove, role_output, Option.map_some] using hf
  rw [cell_next s b r hr]
  exact output_receiver turn s b r hr u hu hf'

/-- The last STORE cell's actual next cell is the original conditional
DOUBLE/RETURN source head, with all native faces retained. -/
theorem last_next_cell (s : State) (b : Bool) :
    cell s b (segStart s b .store + (seg s b .store).length) =
      spellMove (exitMove s b) := by
  rw [Q6StructuralEvenStoreStart.store_start_index, store_length]
  exact cell_exit s b

/-- Both original last-STORE exits in one theorem. The label and direction
are selected solely by the authentic source state. -/
theorem last_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (if hasTail s then zm else xp)).opposite =
      some (FrozenFrames.label turn
        (evenSpell (if hasTail s then .doubleIn false s b
          else .north (.returnPath (transition false s b) 0))))) :
    u = FrozenFrames.tile turn (spellTile (exitMove s b).2) := by
  have h := output_receiver turn s b .last trivial u hu hf
  simpa only [nextMove, if_pos rfl, ↓reduceIte] using h

/-- All three installed per-occurrence source obligations, with no
caller-side receiver certificate. -/
theorem store_stepOK (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .store).length) :
    Q6StructuralEvenRoute.StepOK s b (segStart s b .store + i) :=
  NativeFibre.store_StepOK s b i hi

end Tile.Section4.Round3.R5StarQ6EvenStoreReceivers

#check @Tile.Section4.Round3.R5StarQ6EvenStoreReceivers.store_source_spec
#check @Tile.Section4.Round3.R5StarQ6EvenStoreReceivers.store_output_receiver
#check @Tile.Section4.Round3.R5StarQ6EvenStoreReceivers.store_positive_contact
#check @Tile.Section4.Round3.R5StarQ6EvenStoreReceivers.last_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenStoreReceivers.store_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenStoreReceivers.store_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenStoreReceivers.store_stepOK

