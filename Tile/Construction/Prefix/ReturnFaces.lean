/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReturnPath
public import Tile.Construction.Prefix.ReturnInternal

@[expose] public section


/-!
# Source faces of the odd native-return continuation

These lemmas preserve the native first-cell patch and the shift bridge. They
supply the emitting/receiving ports of the source-ordered continuation; stock
receiver uniqueness is a separate obligation.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ReturnFaces
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store
open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift
open Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.ReturnInternal Tile.Construction.Prefix.ResetReceivers
open Tile.Construction.Prefix.ReturnPath

/-- The exact native label wrapper used on the return and LO pieces. -/
def wrapped (s : State) (l : Label) : Label := if hasTail s then .downDown l else l

private theorem turns (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    toward (returnPoint true w i) (predecessor true w i) ≠
      toward (returnPoint true w i) (successor true w i) := by
  cases w <;> decide

/-- A source downward crossing emits south; consumed by the bridge receiver fibre. -/
theorem crossing_out (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    crossesDown true w i=true →
      toward (returnPoint true w i) (successor true w i)=ym := by
  cases w <;> decide

private theorem crossing_in (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    crossesIn true w i=true →
      toward (returnPoint true w i) (predecessor true w i)=yp := by
  cases w <;> decide

private theorem output_patch_free (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    pathPos w i=pos 3 (sourceStoreY w+1) 0 →
      toward (returnPoint true w i) (successor true w i)≠xm ∧
      toward (returnPoint true w i) (successor true w i)≠zm := by
  cases w <;> decide

private theorem native_output (s : State) (b : Bool) (i : PathIndex s b)
    (t : PhysicalTile 3 Label) :
    nativeReturnTile true s b (pathPos (step s b).1 i) t
      (toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i))=
    wrapNative s t
      (toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)) := by
  by_cases hs : hasTail s=true
  · by_cases hq : pathPos (step s b).1 i=returnSite s b
    · have h := output_patch_free (step s b).1 i hq
      simp [nativeReturnTile,hs,hq,h.1,h.2]
    · simp [nativeReturnTile,hs,hq]
  · simp [nativeReturnTile,hs]

/-- The translated path role emits its original successor port, with the
crossing port changed to bridge-in and the native tail wrapper retained. -/
theorem path_output (s : State) (b : Bool) (i : PathIndex s b) :
    (roleCell (pathRole s b i)).2
      (toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i))=
    some (wrapped s (if crossesDown true (step s b).1 i then
      .north (.bridge (transition true s b) 1 false)
      else if i.val+1<(returnPoints true (step s b).1).length then
        .north (.returnPath (transition true s b) (i.val+1))
      else .north (.lo true (step s b).2 0))) := by
  change nativeReturnTile true s b (pathPos (step s b).1 i) (shiftedReturnTile true s b i) _=_
  rw [native_output]
  have ht := turns (step s b).1 i
  have hi : ¬(crossesIn true (step s b).1 i=true ∧
      toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)=yp) := by
    rintro ⟨hc,he⟩
    exact ht ((crossing_in (step s b).1 i hc).trans he.symm)
  by_cases hc : crossesDown true (step s b).1 i=true
  · have ho := crossing_out (step s b).1 i hc
    by_cases hs : hasTail s=true <;>
      simp [wrapNative,shiftedReturnTile,hc,ho,wrapped,hs]
  · by_cases hs : hasTail s=true <;>
      simp [wrapNative,shiftedReturnTile,hc,hi,returnTile,Ne.symm ht,wrapped,hs]

private theorem input_patch_free (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    0 < i.val → pathPos w i≠pos 3 (sourceStoreY w+1) 0 := by
  cases w <;> decide

/-- Every noninitial path role receives either the predecessor path port or
bridge-out; the first-cell double entrance patch cannot affect these roles. -/
theorem path_input (s : State) (b : Bool) (i : PathIndex s b) (hp : 0 < i.val) :
    (roleCell (pathRole s b i)).2
      (toward (returnPoint true (step s b).1 i) (predecessor true (step s b).1 i))=
    some (wrapped s (if crossesIn true (step s b).1 i then
      .north (.bridge (transition true s b) 1 true)
      else .north (.returnPath (transition true s b) i.val))) := by
  have hq := input_patch_free (step s b).1 i hp
  have ht := turns (step s b).1 i
  have hd : ¬(crossesDown true (step s b).1 i=true ∧
      toward (returnPoint true (step s b).1 i) (predecessor true (step s b).1 i)=ym) := by
    rintro ⟨hc,he⟩
    exact ht (he.trans (crossing_out (step s b).1 i hc).symm)
  change nativeReturnTile true s b (pathPos (step s b).1 i) (shiftedReturnTile true s b i) _=_
  by_cases hc : crossesIn true (step s b).1 i=true
  · have hi := crossing_in (step s b).1 i hc
    have hne : yp ≠ ym := by decide
    by_cases hs : hasTail s=true <;>
      simp [nativeReturnTile,returnSite,hq,wrapNative,shiftedReturnTile,hd,hc,hi,wrapped,hs,hne]
  · by_cases hs : hasTail s=true <;>
      simp [nativeReturnTile,returnSite,hq,wrapNative,shiftedReturnTile,hd,hc,returnTile,wrapped,hs]

/-- The inserted bridge retains its north input and south output after the
native patch, since its x-coordinate separates it from the return entrance. -/
theorem bridge_faces (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown true (step s b).1 i=true) :
    (roleCell (bridgeRole s b i hc)).2 yp=
      some (wrapped s (.north (.bridge (transition true s b) 1 false))) ∧
    (roleCell (bridgeRole s b i hc)).2 ym=
      some (wrapped s (.north (.bridge (transition true s b) 1 true))) := by
  have hq : pos 5 (sourceStoreY (step s b).1) 3≠returnSite s b := by
    intro h
    have := congrFun h 0
    simp [returnSite,pos] at this
  by_cases hs : hasTail s=true <;>
    simp [roleCell,bridgeRole,shiftedReturnRoleCell,shiftedReturnRoleTile,returnRoleInput,
      nativeReturnTile,returnBridge,hq,wrapNative,hs,tile2,wrapped,yp,ym]

/-- Canonical port for each source edge. The LO port carries the successor
state only; it must not be treated as an injective encoding of its predecessor. -/
def port (s : State) (b : Bool) : Edge s b → Label
  | .ordinary i _ _ => internalLabel s b (.path i.val)
  | .intoBridge _ _ => internalLabel s b (.bridge false)
  | .outOfBridge _ _ _ => internalLabel s b (.bridge true)
  | .toLo _ _ => wrapped s (.north (.lo true (step s b).2 0))

private theorem last_not_crossing (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    i.val+1=(returnPoints true w).length → crossesDown true w i=false := by
  cases w <;> decide

/-- Every semantic source edge exposes its canonical continuation port. -/
theorem edge_output (s : State) (b : Bool) (e : Edge s b) :
    (current s b e).2 (out s b e)=some (port s b e) := by
  cases e with
  | ordinary i hn hc =>
      simpa [current,out,port,hc,hn,internalLabel,wrapped] using path_output s b i
  | intoBridge i hc =>
      simpa [current,out,port,hc,internalLabel,wrapped] using path_output s b i
  | outOfBridge i hc hn =>
      simpa [current,out,port,internalLabel,wrapped] using (bridge_faces s b i hc).2
  | toLo i hl =>
      have hc := last_not_crossing (step s b).1 i hl
      have hn : ¬i.val+1<(returnPoints true (step s b).1).length := by omega
      simpa [current,out,port,hc,hn] using path_output s b i

private theorem reverse_direction (w : Bool) :
    ∀ (i : Fin (returnPoints true w).length)
      (hn : i.val+1<(returnPoints true w).length),
      (toward (returnPoint true w i) (successor true w i)).opposite=
        toward (returnPoint true w ⟨i.val+1,hn⟩) (predecessor true w ⟨i.val+1,hn⟩) := by
  cases w <;> decide

private theorem next_crossing (w : Bool) :
    ∀ (i : Fin (returnPoints true w).length)
      (hn : i.val+1<(returnPoints true w).length),
      crossesIn true w ⟨i.val+1,hn⟩=crossesDown true w i := by
  cases w <;> decide

/-- The final source role emits east toward the patched LO singleton. -/
theorem last_direction (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    i.val+1=(returnPoints true w).length →
      toward (returnPoint true w i) (successor true w i)=xp := by
  cases w <;> decide

/-- The final native LO patch preserves its westward successor-state input. -/
theorem lo_input (s : State) (b : Bool) :
    (loCell s b).2 xm=some (wrapped s (.north (.lo true (step s b).2 0))) := by
  by_cases hs : hasTail s=true <;>
    simp [loCell,oddLoRoleTile,nativeLoTile,wrapNative,wrapped,hs,tile2,xm,xp,zp,zm]

/-- The next original source role receives precisely the emitting port on the
opposite face. This asserts the intended bond, separately from uniqueness. -/
theorem edge_input (s : State) (b : Bool) (e : Edge s b) :
    (next s b e).2 (out s b e).opposite=some (port s b e) := by
  cases e with
  | ordinary i hn hc =>
      have hr := reverse_direction (step s b).1 i hn
      have hi := (next_crossing (step s b).1 i hn).trans hc
      change (roleCell (pathRole s b ⟨i.val+1,hn⟩)).2 _=_
      simp only [out]
      rw [hr]
      simpa [port,internalLabel,wrapped,hi] using
        path_input s b ⟨i.val+1,hn⟩ (by change 0 < i.val+1; omega)
  | intoBridge i hc =>
      have ho := crossing_out (step s b).1 i hc
      have hop : ym.opposite=yp := by decide
      simpa [next,out,port,ho,hop,internalLabel,wrapped] using (bridge_faces s b i hc).1
  | outOfBridge i hc hn =>
      have hi := (next_crossing (step s b).1 i hn).trans hc
      have hd := crossing_in (step s b).1 ⟨i.val+1,hn⟩ hi
      have hop : ym.opposite=yp := by decide
      simpa [next,out,port,internalLabel,wrapped,hi,hd,hop] using
        path_input s b ⟨i.val+1,hn⟩ (by change 0 < i.val+1; omega)
  | toLo i hl =>
      have ho := last_direction (step s b).1 i hl
      have hop : xp.opposite=xm := by decide
      simpa [next,out,port,ho,hop] using lo_input s b

/-- Native first-cell entrance is downward for tail stations and otherwise
the original predecessor direction. Other path roles keep their input face. -/
def pathIn (s : State) (b : Bool) (i : PathIndex s b) : Direction 3 :=
  if hasTail s && i.val=0 then zm
  else toward (returnPoint true (step s b).1 i) (predecessor true (step s b).1 i)

private theorem first_position (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    pathPos w i=pos 3 (sourceStoreY w+1) 0 ↔ i.val=0 := by
  cases w <;> decide

private theorem first_input (w : Bool) : ∀ i : Fin (returnPoints true w).length,
    i.val=0 → toward (returnPoint true w i) (predecessor true w i)=xm := by
  cases w <;> decide

private theorem shifted_other (s : State) (b : Bool) (i : PathIndex s b) (d : Direction 3)
    (hin : d≠toward (returnPoint true (step s b).1 i) (predecessor true (step s b).1 i))
    (hout : d≠toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)) :
    shiftedReturnTile true s b i d=none := by
  have hd : ¬(crossesDown true (step s b).1 i=true ∧ d=ym) := by
    rintro ⟨hc,he⟩
    exact hout (he.trans (crossing_out (step s b).1 i hc).symm)
  have hi : ¬(crossesIn true (step s b).1 i=true ∧ d=yp) := by
    rintro ⟨hc,he⟩
    exact hin (he.trans (crossing_in (step s b).1 i hc).symm)
  simp [shiftedReturnTile,hd,hi,returnTile,hin,hout]

/-- Apart from its actual input and output, a native path role is blank.
The proof explicitly keeps the changed first-cell tail entrance. -/
theorem path_other (s : State) (b : Bool) (i : PathIndex s b) (d : Direction 3)
    (hin : d≠pathIn s b i)
    (hout : d≠toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)) :
    (roleCell (pathRole s b i)).2 d=none := by
  change nativeReturnTile true s b (pathPos (step s b).1 i) (shiftedReturnTile true s b i) d=none
  by_cases hs : hasTail s=true
  · by_cases hz : i.val=0
    · have hq := (first_position (step s b).1 i).mpr hz
      have hi := first_input (step s b).1 i hz
      have hn : d≠zm := by simpa [pathIn,hs,hz] using hin
      by_cases hx : d=xm
      · simp [nativeReturnTile,returnSite,hs,hq,hx]
      · have hr := shifted_other s b i d (by simpa [hi] using hx) hout
        simp [nativeReturnTile,returnSite,hs,hq,hx,hn,wrapNative,hr]
    · have hq : pathPos (step s b).1 i≠returnSite s b := by
        intro h
        exact hz ((first_position (step s b).1 i).mp h)
      have hr := shifted_other s b i d (by simpa [pathIn,hs,hz] using hin) hout
      simp [nativeReturnTile,hs,hq,wrapNative,hr]
  · have hr := shifted_other s b i d (by simpa [pathIn,hs] using hin) hout
    simp [nativeReturnTile,hs,wrapNative,hr]

/-- The bridge has only its north input and south output. -/
theorem bridge_other (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown true (step s b).1 i=true) (d : Direction 3)
    (hn : d≠yp) (hs : d≠ym) : (roleCell (bridgeRole s b i hc)).2 d=none := by
  have hq : pos 5 (sourceStoreY (step s b).1) 3≠returnSite s b := by
    intro h
    have := congrFun h 0
    simp [returnSite,pos] at this
  by_cases ht : hasTail s=true <;>
    simp [roleCell,bridgeRole,shiftedReturnRoleCell,shiftedReturnRoleTile,returnRoleInput,
      nativeReturnTile,returnBridge,hq,wrapNative,ht,tile2,hn,hs]

end Tile.Construction.Prefix.ReturnFaces
#print axioms Tile.Construction.Prefix.ReturnFaces.path_output

#print axioms Tile.Construction.Prefix.ReturnFaces.path_input
#print axioms Tile.Construction.Prefix.ReturnFaces.bridge_faces

#print axioms Tile.Construction.Prefix.ReturnFaces.edge_output

#print axioms Tile.Construction.Prefix.ReturnFaces.lo_input
#print axioms Tile.Construction.Prefix.ReturnFaces.edge_input

#print axioms Tile.Construction.Prefix.ReturnFaces.path_other
#print axioms Tile.Construction.Prefix.ReturnFaces.bridge_other
