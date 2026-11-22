/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Head.EvenCbpRegistration
import Tile.Construction.Odd.SlotReceiver
import Tile.Construction.Select.OddElbowFaces

/-!
# Actual odd CBP station-parent registration

The source cut and prior-column material are taken from the original
both-parity dispatch trace. The odd station uses the installed elbowed
source, preserving the complete row, word and actual choice reference.

The local elbow changes only source ordinals 8--10. Its two private store
bonds move by the face involution swapping xm/zp and xp/zm. All other
source labels retain their direction. The full receiver transport and
raw admission consumer are developed against these original source objects.
-/
set_option autoImplicit false

namespace Tile.Construction.Odd.CbpRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Select.Select Tile.Construction.Passes.Choice
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts (Admitted admit_birth dispatch_none_bound)
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef
    CbpColumn)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch
    (Occurrence SourcePiece Root CbpExit SourceSuccessor)
open Tile.Construction.Native.SelectClassifier (renderSelect)
open Tile.Construction.Select.Select.Data (occList)
open Tile.Construction.Dispatch.ReturnRegistration (prior_mem_Blk reg_cell)

noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The actual source views in both parities are the same placed slot
construction. In particular, the odd view already contains the elbow. -/
theorem station_view (d : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) :
    (d.source.moves.map fun m => (d.frame.place m.1,m.2)) =
      Tile.Construction.Passes.Cbp.StationLinks.stationMoves root.side (root.phaseParity ph.val)
          d.frame
        (root.phaseWord ph.val).bits.length col.val tr.row := by
  rw [piece]
  exact Tile.Construction.Passes.Cbp.StationLinks.station_dispatch root ph col tr d.frame

namespace Elbow

/-- The source elbow interchanges the two axes at its private bonds.
The opposite of a moved face moves to the opposite face. -/
def swapFace (e : Direction 3) : Direction 3 :=
  if e = xm then zp else if e = zp then xm else
  if e = xp then zm else if e = zm then xp else e

theorem swapFace_involutive (e : Direction 3) : swapFace (swapFace e) = e := by
  obtain ⟨axis,sign⟩ := e
  fin_cases axis <;> cases sign <;> rfl

theorem swapFace_opposite (e : Direction 3) :
    swapFace e.opposite = (swapFace e).opposite := by
  obtain ⟨axis,sign⟩ := e
  fin_cases axis <;> cases sign <;> rfl

/-- These are precisely the two private first-store classes of each of
four original shapes. State values and selectors are not inspected. -/
def movedClass (c : Nat) : Prop :=
  c = 116 ∨ c = 127 ∨ c = 194 ∨ c = 195 ∨
  c = 251 ∨ c = 252 ∨ c = 308 ∨ c = 309

instance movedClassDecidable (c : Nat) : Decidable (movedClass c) := by
  unfold movedClass
  infer_instance

/-- Label-directed face transport, preserving the entire numeric label. -/
def faceFor (l : Label) (e : Direction 3) : Direction 3 :=
  if movedClass l.1 then swapFace e else e

theorem faceFor_involutive (l : Label) (e : Direction 3) :
    faceFor l (faceFor l e) = e := by
  unfold faceFor
  split_ifs
  · exact swapFace_involutive e
  · rfl

theorem faceFor_opposite (l : Label) (e : Direction 3) :
    faceFor l e.opposite = (faceFor l e).opposite := by
  unfold faceFor
  split_ifs
  · exact swapFace_opposite e
  · rfl

/-- Exact full-tile transport. This is used internally for the original
source tiles; it does not forget their other five faces. -/
def TileTransport (old new : PTile) : Prop :=
  ∀ (e : Direction 3) (l : Label), new e = some l ↔ old (faceFor l e) = some l

/-- Transport determines the entire new tile, even when its old tile has
more than one source-slot representation. -/
theorem TileTransport.unique {old u v : PTile}
    (hu : TileTransport old u) (hv : TileTransport old v) : u = v := by
  funext e
  cases h : u e with
  | none =>
      cases k : v e with
      | none => rfl
      | some l =>
          have h' := (hu e l).2 ((hv e l).1 k)
          rw [h] at h'
          cases h'
  | some l =>
      exact ((hv e l).2 ((hu e l).1 h)).symm

/-- The rewriting recursion leaves its skipped prefix intact and replaces
only the matched three constructors. The suffix is universally quantified. -/
theorem slots_of_skips {n : Nat} {slots : List Slot}
    (hskip : Tile.Construction.Select.Decoder.SkipsStore n slots)
    (a b c : Slot) (rest : List Slot)
    (hmatch : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true)
    (hdrop : slots.drop n = a :: b :: c :: rest) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots slots = slots.take n ++
      (Tile.Construction.Select.OddElbowSource.saSlot a ::
          Tile.Construction.Select.OddElbowSource.elbowSlot a b ::
        Tile.Construction.Select.OddElbowSource.sbSlot b c :: rest) := by
  induction hskip with
  | zero slots =>
      change slots = a :: b :: c :: rest at hdrop
      subst slots
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots,if_pos hmatch]
      rfl
  | step p q u tail n noMatch skips ih =>
      have hdrop' : (q :: u :: tail).drop n = a :: b :: c :: rest := by
        simpa only [List.drop_succ_cons] using hdrop
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots,noMatch]
      simp only [Bool.false_eq_true,if_false,List.take_succ_cons,List.cons_append]
      rw [ih hdrop']

/-- The original first-store boundary gives the exact post-elbow shape
without imposing any property of the remaining source suffix. -/
theorem actual_slots (side : Fin 4) (read write : Bool) :
    ∃ a b c : Slot, ∃ rest : List Slot,
      ((Tile.Construction.Family.Select.oddData side).slots read write).drop 8 = a :: b :: c ::
          rest ∧
      Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true ∧
      (Tile.Construction.Family.Select.oddData side).elbow.slots read write =
        ((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
          (Tile.Construction.Select.OddElbowSource.saSlot a ::
              Tile.Construction.Select.OddElbowSource.elbowSlot a b ::
            Tile.Construction.Select.OddElbowSource.sbSlot b c :: rest) := by
  obtain ⟨a,b,c,rest,hd,hm,_⟩ :=
    Tile.Construction.Select.OddElbowSemantic.odd_first_store_source side read write
  exact ⟨a,b,c,rest,hd,hm,slots_of_skips
    (Tile.Construction.Select.OddElbowSemantic.odd_source_skips_first_store side read write)
      a b c rest hm hd⟩

/-- All four installed sides have these same symbolic shape constructors;
only their row-machine objects differ. No row list is expanded. -/
theorem source_slots (side : Fin 4) (read write : Bool) :
    (Tile.Construction.Family.Select.oddData side).slots read write = BF0o.slots read write := by
  fin_cases side <;> rfl

/-- The source anchor depends only on the actual read branch. -/
def anchor (read : Bool) : Position 3 := pos 0 (if read then 3 else -1) 0

/-- The untouched source suffix has three structural regions: the
west store column above height one, the far guide, and the eastern route.
This projects scalar coordinates of the original shapes only. -/
private theorem tail_slab (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11) :
    (x.1 0 = -1 ∧ 2 ≤ x.1 2) ∨ 17 ≤ x.1 1 ∨ 2 ≤ x.1 0 := by
  rw [source_slots] at hx
  cases read <;> cases write
  all_goals simp only [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
    List.drop_succ_cons,List.drop_zero,List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals repeat' rcases hx with rfl | hx
  all_goals try subst x
  all_goals norm_num [pos]

private theorem near_removed (read : Bool) (e : Direction 3) :
    let p := nbr (anchor read + pos (-1) 0 0) e.opposite
    p 0 ≤ 1 ∧ p 1 ≤ 4 ∧ (p 0 = -1 → p 2 ≤ 1) := by
  obtain ⟨axis,sign⟩ := e
  cases read <;> fin_cases axis <;> cases sign
  all_goals norm_num [anchor,nbr,Position.translate,Direction.step,Direction.opposite,
    AxisSign.opposite,AxisSign.coefficient,Pi.single_apply,Fin.ext_iff,pos]

/-- The removed cell has just its two original store neighbours among all
source slots. Only the first eleven slots need individual positions; the
whole remaining suffix is excluded by its structural slab. -/
theorem removed_neighbours (side : Fin 4) (read write : Bool)
    (p : Position 3) (e : Direction 3)
    (hp : p ∈ ((Tile.Construction.Family.Select.oddData side).slots read write).map Prod.fst)
    (hit : nbr p e = anchor read + pos (-1) 0 0) :
    (p = anchor read ∧ e = xm) ∨
      (p = anchor read + pos (-1) 0 1 ∧ e = zm) := by
  have hs := List.take_append_drop 11 ((Tile.Construction.Family.Select.oddData side).slots read
      write)
  rw [← hs,List.map_append,List.mem_append] at hp
  rcases hp with hp | hp
  · rw [source_slots] at hp
    have hpos := (nbr_eq_iff p _ e).mp hit
    subst p
    obtain ⟨axis,sign⟩ := e
    cases read <;> cases write <;> fin_cases axis <;> cases sign
    all_goals simp [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
      anchor,nbr,Position.translate,Direction.step,Direction.opposite,
      AxisSign.opposite,AxisSign.coefficient,Pi.single_apply,Matrix.vecHead,Matrix.vecTail,
          Fin.ext_iff,pos,funext_iff,
      Fin.forall_fin_succ,xm,zm] at hp ⊢
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    have slab := tail_slab side read write x hx
    have hpos := (nbr_eq_iff x.1 _ e).mp hit
    have near := near_removed read e
    rw [← hpos] at near
    rcases slab with ⟨h1,h2⟩ | h | h <;> omega

private theorem source_sites (side : Fin 4) :
    (Tile.Construction.Family.Select.oddData side).sites = BF0o.sites := by
  fin_cases side <;> rfl

/-- Completeness of the original symbolic site index confines every moved
label to one of the three original store constructors. Only the eight
original class slices are projected; machine rows are not inspected. -/
theorem moved_kind_at_store (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write)
    (e : Direction 3) (c : Nat) (selectors : List Sel)
    (hf : x.2.1.face e = some (c,selectors)) (hc : movedClass c) :
    ∃ j : Nat, j < 3 ∧
      (((Tile.Construction.Family.Select.oddData side).slots read write)[8+j]?).map
        (fun z => z.2.1) = some x.2.1 := by
  have hC := Data.complete_of_completeB _ (Tile.Construction.Passes.Cbp.StationLinks.odd_wf
      side).complete
  have hclass : x.2.1.classAt e = some c := by
    simp only [Kind.classAt,hf,Option.map_some]
  have hs := (hC.slots read write x hx e c hclass).2
  unfold Data.sitesOf at hs
  rw [source_sites] at hs
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals change _ ∈ [_,_] at hs
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
  all_goals rcases hs with ⟨hr,hw,_,hk,_⟩ | ⟨hr,hw,_,hk,_⟩
  all_goals subst read; subst write; rw [hk]; fin_cases side
  all_goals first
    | exact ⟨0,by omega,rfl⟩
    | exact ⟨1,by omega,rfl⟩
    | exact ⟨2,by omega,rfl⟩

/-- The source marker for SA, SA2 and SB is respectively its private
west, east and downward symbolic face. -/
private def marker (j : Nat) (k : Tile.Construction.Select.Select.Kind) : Face :=
  if j = 0 then k.fxm else if j = 1 then k.fxp else k.fzm

/-- A constructor carrying a moved class cannot occur in the untouched
prefix or suffix. Projecting its one source marker avoids comparing whole
tiles or evaluating any rows. -/
private theorem untouched_no_moved (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
      ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11)
    (e : Direction 3) (c : Nat) (selectors : List Sel)
    (hf : x.2.1.face e = some (c,selectors)) : ¬ movedClass c := by
  intro moved
  have hxall : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write := by
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  obtain ⟨j,hj,hkind⟩ := moved_kind_at_store side read write x hxall e c selectors hf moved
  have hm : marker j x.2.1 ∈
      (((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
        ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11).map
          (fun z => marker j z.2.1) := List.mem_map.mpr ⟨x,hx,rfl⟩
  rw [source_slots] at hm hkind
  cases read <;> cases write <;> interval_cases j
  all_goals change some _ = some _ at hkind
  all_goals have hk := Option.some.inj hkind
  all_goals rw [← hk] at hm
  all_goals simp only [marker,BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
    List.map,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
    List.map_append,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    Nat.reduceEqDiff,ite_true,ite_false] at hm
  all_goals repeat' rcases hm with hm | hm
  all_goals cases hm

/-- A source tile without any moved class retains all six faces under
label-directed elbow transport. -/
private theorem untouched_tile (D : Data) (k : Tile.Construction.Select.Select.Kind)
    (h : ∀ e c selectors, k.face e = some (c,selectors) → ¬ movedClass c)
    (r : Row) : TileTransport (D.tile k r) (D.tile k r) := by
  have no_moved : ∀ e l, D.tile k r e = some l → ¬ movedClass l.1 := by
    intro e l hf
    obtain ⟨⟨c,selectors⟩,hc,hl⟩ := Option.map_eq_some_iff.mp hf
    have he : c = l.1 := congrArg Prod.fst hl
    exact he ▸ h e c selectors hc
  intro e l
  by_cases moved : movedClass l.1
  · constructor
    · intro hf
      exact False.elim (no_moved e l hf moved)
    · intro hf
      exact False.elim (no_moved (faceFor l e) l hf moved)
  · simp only [faceFor,if_neg moved]

private theorem transport_of_forwards {old new : PTile}
    (forward : ∀ e l, old e = some l → new (faceFor l e) = some l)
    (backward : ∀ e l, new e = some l → old (faceFor l e) = some l) :
    TileTransport old new := by
  intro e l
  constructor
  · exact backward e l
  · intro h
    simpa only [faceFor_involutive] using forward (faceFor l e) l h

private theorem sa_tile_transport (a q : Label)
    (ha : movedClass a.1) (hq : ¬ movedClass q.1) :
    TileTransport (mk (some a) (some q) none none none none)
      (mk none (some q) none none none (some a)) := by
  apply transport_of_forwards
  all_goals intro e l hf
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [faceFor,swapFace,ha,hq,mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

private theorem middle_tile_transport (a b : Label)
    (ha : movedClass a.1) (hb : movedClass b.1) :
    TileTransport (mk none (some a) none none none (some b))
      (mk (some b) none none none (some a) none) := by
  apply transport_of_forwards
  all_goals intro e l hf
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [faceFor,swapFace,ha,hb,mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

private theorem sb_tile_transport (b q : Label)
    (hb : movedClass b.1) (hq : ¬ movedClass q.1) :
    TileTransport (mk none none none none (some b) (some q))
      (mk none (some b) none none none (some q)) := by
  apply transport_of_forwards
  all_goals intro e l hf
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [faceFor,swapFace,hb,hq,mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

private theorem tile_eq_mk (D : Data) (k : Tile.Construction.Select.Select.Kind) (r : Row) :
    D.tile k r = mk
      (k.fxm.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fxp.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fym.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fyp.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fzm.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fzp.map fun f => (f.1,f.2.map (evalSel D.keyOf r))) := by
  funext e
  unfold Data.tile Kind.face mk
  split_ifs <;> rfl

/-- All three original store tiles obey the same full-tile transport for
arbitrary row states. The matched source constructors are projected before
evaluating their symbolic faces. -/
theorem actual_store_transport (side : Fin 4) (read write : Bool) (r : Row)
    (a b c : Slot) (rest : List Slot)
    (hd : ((Tile.Construction.Family.Select.oddData side).slots read write).drop 8 = a :: b :: c ::
        rest) :
    TileTransport ((Tile.Construction.Family.Select.oddData side).tile a.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile
          (Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1) r) ∧
    TileTransport ((Tile.Construction.Family.Select.oddData side).tile b.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile
          (Tile.Construction.Passes.Cbp.Elbow.elbowKind a.2.1 b.2.1) r) ∧
    TileTransport ((Tile.Construction.Family.Select.oddData side).tile c.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile
          (Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1) r) := by
  rw [source_slots] at hd
  cases read <;> cases write
  all_goals change _ :: _ :: _ :: _ = a :: b :: c :: rest at hd
  all_goals obtain ⟨ha,ht⟩ := List.cons.inj hd
  all_goals obtain ⟨hb,ht⟩ := List.cons.inj ht
  all_goals obtain ⟨hc,_⟩ := List.cons.inj ht
  all_goals subst a; subst b; subst c
  all_goals simp only [tile_eq_mk,Tile.Construction.Passes.Cbp.Elbow.saKind,
      Tile.Construction.Passes.Cbp.Elbow.elbowKind,Tile.Construction.Passes.Cbp.Elbow.sbKind,
    BF0o.k8,BF0o.k9,BF0o.k10,BF0o.k11,BF0o.k133,BF0o.k134,
    BF0o.k195,BF0o.k196,BF0o.k197,BF0o.k252,BF0o.k253,BF0o.k254,
    Option.map_none,Option.map_some,List.map_cons,List.map_nil,evalSel]
  all_goals constructor
  all_goals first
    | (apply sa_tile_transport <;> simp [movedClass])
    | constructor
  all_goals first
    | (apply middle_tile_transport <;> simp [movedClass])
    | (apply sb_tile_transport <;> simp [movedClass])

private theorem slot_preimage (side : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp) :
    ∃ y ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp,
      TileTransport ((Tile.Construction.Family.Select.oddData side).tile y.2.1 r)
        ((Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
  obtain ⟨a,b,c,rest,hd,_,hn⟩ := actual_slots side r.b r.bp
  have hr : ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11 = rest := by
    have h := congrArg (List.drop 3) hd
    simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero] using h
  have ha : a ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8)
    rw [hd]
    simp
  have hb : b ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8)
    rw [hd]
    simp
  have hc : c ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8)
    rw [hd]
    simp
  have ht := actual_store_transport side r.b r.bp r a b c rest hd
  rw [hn,List.mem_append] at hx
  rcases hx with hp | hp
  · refine ⟨x,List.mem_of_mem_take hp,?_⟩
    apply untouched_tile
    intro e cls selectors hf
    exact untouched_no_moved side r.b r.bp x (List.mem_append.mpr (Or.inl hp)) e cls selectors hf
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hp
    · exact ⟨a,ha,ht.1⟩
    · exact ⟨b,hb,ht.2.1⟩
    · exact ⟨c,hc,ht.2.2⟩
    · have htail : x ∈ ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11 :=
        hr.symm ▸ hp
      refine ⟨x,List.mem_of_mem_drop htail,?_⟩
      apply untouched_tile
      intro e cls selectors hf
      exact untouched_no_moved side r.b r.bp x (List.mem_append.mpr (Or.inr htail)) e cls selectors
          hf

theorem extras_transport (side : Fin 4) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData side).extras) : TileTransport v v := by
  have he : (Tile.Construction.Family.Select.oddData side).extras = BF0o.extras := by
    fin_cases side <;> rfl
  rw [he] at hv
  change v ∈ [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  all_goals apply transport_of_forwards
  all_goals intro e l hf
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm,
    mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [faceFor,movedClass,BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,
    BF0o.headFUP,BF0o.headbterm,mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

/-- Every tile in the entire original elbowed numeric stock has a full-tile
old-stock preimage. Original extras are included explicitly. -/
theorem stock_preimage (side : Fin 4) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock) :
    ∃ u ∈ (Tile.Construction.Family.Select.oddData side).stock, TileTransport u v := by
  rcases ((Tile.Construction.Family.Select.oddData side).elbow.mem_stock v).mp hv with
    ⟨r,hr,x,hx,rfl⟩ | hextra
  · rw [Tile.Construction.Passes.Cbp.Elbow.rows_elbow] at hr
    obtain ⟨y,hy,ht⟩ := slot_preimage side r x hx
    exact ⟨(Tile.Construction.Family.Select.oddData side).tile y.2.1 r,
      (Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr y hy,ht⟩
  · exact ⟨v,((Tile.Construction.Family.Select.oddData side).mem_stock v).mpr (Or.inr hextra),
      extras_transport side v hextra⟩

/-- A singleton old receiving fibre transports to the entire new full-tile
fibre. The new successor is a source tile, not a one-face representative. -/
private theorem singleton_fibre (side : Fin 4) (u v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (ht : TileTransport u v) (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).stock.filter
      (fun t => t e.opposite = some l) = {u}) :
    (Tile.Construction.Family.Select.oddData side).elbow.stock.filter
      (fun t => t (faceFor l e).opposite = some l) = {v} := by
  ext t
  simp only [Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨hm,he⟩
    obtain ⟨s,hs,st⟩ := stock_preimage side t hm
    have he' := (st (faceFor l e).opposite l).mp he
    rw [← faceFor_opposite,faceFor_involutive] at he'
    have hu : s = u := by
      apply Finset.mem_singleton.mp
      rw [← hf]
      exact Finset.mem_filter.mpr ⟨hs,he'⟩
    subst s
    exact st.unique ht
  · rintro rfl
    refine ⟨hv,?_⟩
    apply (ht (faceFor l e).opposite l).mpr
    rw [← faceFor_opposite,faceFor_involutive]
    have hmem : u ∈ (Tile.Construction.Family.Select.oddData side).stock.filter
        (fun t => t e.opposite = some l) := by rw [hf]; exact Finset.mem_singleton_self u
    exact (Finset.mem_filter.mp hmem).2

private theorem empty_fibre (side : Fin 4) (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).stock.filter
      (fun t => t e.opposite = some l) = ∅) :
    (Tile.Construction.Family.Select.oddData side).elbow.stock.filter
      (fun t => t (faceFor l e).opposite = some l) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t hm
  obtain ⟨stock,face⟩ := Finset.mem_filter.mp hm
  obtain ⟨s,hs,st⟩ := stock_preimage side t stock
  have he := (st (faceFor l e).opposite l).mp face
  rw [← faceFor_opposite,faceFor_involutive] at he
  have hmem : s ∈ (Tile.Construction.Family.Select.oddData side).stock.filter
      (fun t => t e.opposite = some l) := Finset.mem_filter.mpr ⟨hs,he⟩
  rw [hf] at hmem
  exact Finset.notMem_empty s hmem

private theorem slot_image (side : Fin 4) (r : Row) (y : Slot)
    (hy : y ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp) :
    ∃ x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp,
      TileTransport ((Tile.Construction.Family.Select.oddData side).tile y.2.1 r)
        ((Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
  obtain ⟨a,b,c,rest,hd,_,hn⟩ := actual_slots side r.b r.bp
  have ho : (Tile.Construction.Family.Select.oddData side).slots r.b r.bp =
      ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).take 8 ++ a :: b :: c ::
          rest := by
    conv_lhs => rw [← List.take_append_drop 8 ((Tile.Construction.Family.Select.oddData side).slots
        r.b r.bp)]
    rw [hd]
  have hr : ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11 = rest := by
    have h := congrArg (List.drop 3) hd
    simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero] using h
  have ht := actual_store_transport side r.b r.bp r a b c rest hd
  rw [ho,List.mem_append] at hy
  rcases hy with hp | hp
  · refine ⟨y,?_,?_⟩
    · rw [hn,List.mem_append]
      exact Or.inl hp
    · apply untouched_tile
      intro e cls selectors hf
      exact untouched_no_moved side r.b r.bp y (List.mem_append.mpr (Or.inl hp)) e cls selectors hf
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hp
    · refine ⟨Tile.Construction.Select.OddElbowSource.saSlot y,?_,ht.1⟩
      rw [hn]
      simp
    · refine ⟨Tile.Construction.Select.OddElbowSource.elbowSlot a y,?_,ht.2.1⟩
      rw [hn]
      simp
    · refine ⟨Tile.Construction.Select.OddElbowSource.sbSlot b y,?_,ht.2.2⟩
      rw [hn]
      simp
    · have htail : y ∈ ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11 :=
        hr.symm ▸ hp
      refine ⟨y,?_,?_⟩
      · rw [hn]
        simp only [List.mem_append,List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr hp)))
      · apply untouched_tile
        intro e cls selectors hf
        exact untouched_no_moved side r.b r.bp y (List.mem_append.mpr (Or.inr htail)) e cls
            selectors hf

/-- Every old numeric tile also has an actual elbowed-stock image. -/
theorem stock_image (side : Fin 4) (u : PTile)
    (hu : u ∈ (Tile.Construction.Family.Select.oddData side).stock) :
    ∃ v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock, TileTransport u v := by
  rcases ((Tile.Construction.Family.Select.oddData side).mem_stock u).mp hu with
    ⟨r,hr,y,hy,rfl⟩ | hextra
  · obtain ⟨x,hx,ht⟩ := slot_image side r y hy
    refine ⟨(Tile.Construction.Family.Select.oddData side).tile x.2.1 r,?_,ht⟩
    apply (Tile.Construction.Family.Select.oddData side).elbow.tile_mem_stock r
    · rw [Tile.Construction.Passes.Cbp.Elbow.rows_elbow]
      exact hr
    · exact hx
  · exact ⟨u,((Tile.Construction.Family.Select.oddData side).elbow.mem_stock u).mpr (Or.inr hextra),
      extras_transport side u hextra⟩

private theorem data_table (side : Fin 4) :
    Tile.Construction.Family.Select.oddData side = (Tile.Construction.Align.Chain.oddTable
        side).base.data := by
  fin_cases side <;> rfl

private theorem lu_transport (side : Fin 4) (state : Nat) :
    TileTransport ((Tile.Construction.Family.Select.oddData side).luTile state)
      ((Tile.Construction.Family.Select.oddData side).luTile state) := by
  apply untouched_tile
  intro e c selectors hf
  have hk : (Tile.Construction.Family.Select.oddData side).luKind = BF0o.k0 := by
    fin_cases side <;> rfl
  rw [hk] at hf
  obtain ⟨axis,sign⟩ := e
  fin_cases axis <;> cases sign
  all_goals simp [BF0o.k0,Kind.face,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals obtain ⟨rfl,rfl⟩ := hf
  all_goals simp [movedClass]

private theorem lu_mem (side : Fin 4) (state : Nat)
    (hs : state < (Tile.Construction.Family.Select.oddData side).n) :
    (Tile.Construction.Family.Select.oddData side).luTile state ∈
        (Tile.Construction.Family.Select.oddData side).elbow.stock := by
  have old : (Tile.Construction.Family.Select.oddData side).luTile state ∈
      (Tile.Construction.Family.Select.oddData side).stock := by
    rw [data_table] at hs ⊢
    exact (Tile.Construction.Align.Chain.oddTable side).base.wf.luTile_mem state hs
  obtain ⟨v,hv,ht⟩ := stock_image side _ old
  have he : v = (Tile.Construction.Family.Select.oddData side).luTile state :=
      ht.unique (lu_transport side state)
  exact he ▸ hv

/-- The auxiliary numeric system has exactly the installed post-elbow
stock and the original start LU seed. No source generator is replaced. -/
def numeric_system (side : Fin 4) : System 3 Label :=
  Tile.Construction.Travel.TdnJ.oneTileSystem physics
      (Tile.Construction.Family.Select.oddData side).elbow.stock
    ((Tile.Construction.Family.Select.oddData side).luTile
        (Tile.Construction.Align.Chain.oddTable side).selS.val)
    (lu_mem side _ (by rw [data_table]; exact (Tile.Construction.Align.Chain.oddTable
        side).selS.isLt))

/-- The original pre-elbow driver theorem is used at its actual singleton
option. All rows and the complete final/nonfinal route remain symbolic. -/
private theorem old_numeric_route (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows)
    (ho : (Tile.Construction.Family.Select.oddData side).opts r.s r.b = [(r.bp,r.t)])
    (final : Bool)
    (live : final = true → (Tile.Construction.Family.Select.oddData side).keyOf r.t ∈
      (Tile.Construction.Family.Select.oddData side).liveKeys) :
    RouteOKC (Tile.Construction.Labels.SelExhaustion.srcSys
        (Tile.Construction.Align.Chain.oddTable side))
      (selIndex (Tile.Construction.Labels.SelExhaustion.srcSys
          (Tile.Construction.Align.Chain.oddTable side)))
      (occList r.b final).toFinset
      ((Tile.Construction.Head.EvenCbpRegistration.route
          (Tile.Construction.Family.Select.oddData side) r final).map fun m => (m,none)) := by
  rw [data_table] at hr ho live ⊢
  let T := Tile.Construction.Align.Chain.oddTable side
  have hs : r.s < T.base.data.n := ((T.base.data.mem_rows r).mp hr).1
  have hp : T.base.data.pick r.s r.b false = (r.bp,r.t) :=
      Tile.Construction.Passes.Out.PrefixEffect.pick_of_single ho
  have row : T.base.data.rowOf r.s r.b false = r := by
    cases r
    simp only [Data.rowOf,hp]
  have alt : T.base.data.altOf r.s r.b false = none := by
    have opt : T.base.data.opts r.s r.b = [(r.bp,r.t)] := ho
    simp [Data.altOf,opt]
  have h := (Tile.Construction.Labels.SelExhaustion.srcSys_obligations T).route ⟨r.s,hs⟩ (r.b,false)
      final (by
    intro hf
    simpa only [Data.driver,hp,decide_eq_true_eq] using live hf)
  simp only [Data.driver,hp,row,alt,Data.carried_union_parent] at h
  have entry : T.base.data.slotEntry r none =
      (fun x : Slot => ((x.1,T.base.data.tile x.2.1 r),none)) := by
    funext x
    dsimp only [Data.slotEntry]
    simp only [ite_self]
  rw [entry] at h
  simpa only [Tile.Construction.Head.EvenCbpRegistration.route,
      Tile.Construction.Head.EvenCbpRegistration.station,
    List.map_append,List.map_singleton,List.map_map,Function.comp_def] using h

/-- The spatial surgery is a replacement on the source carrier, not a
permutation of the whole lattice. -/
def cellMap (read : Bool) (p : Position 3) : Position 3 :=
  if p = anchor read + pos (-1) 0 0 then anchor read + pos 0 0 1 else p

theorem cellMap_injective (read : Bool) (p q : Position 3)
    (hp : p ≠ anchor read + pos 0 0 1) (hq : q ≠ anchor read + pos 0 0 1)
    (he : cellMap read p = cellMap read q) : p = q := by
  by_cases pm : p = anchor read + pos (-1) 0 0
  · by_cases qm : q = anchor read + pos (-1) 0 0
    · exact pm.trans qm.symm
    · have h : anchor read + pos 0 0 1 = q := by
        simpa only [cellMap,if_pos pm,if_neg qm] using he
      exact (hq h.symm).elim
  · by_cases qm : q = anchor read + pos (-1) 0 0
    · have h : p = anchor read + pos 0 0 1 := by
        simpa only [cellMap,if_neg pm,if_pos qm] using he
      exact (hp h).elim
    · simpa only [cellMap,if_neg pm,if_neg qm] using he

/-- The three store positions are absent from the untouched source part. -/
private theorem untouched_positions (side : Fin 4) (read write : Bool) (p : Position 3)
    (hp : p ∈ (((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
      ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11).map Prod.fst) :
    p ≠ anchor read ∧ p ≠ anchor read + pos (-1) 0 0 ∧
      p ≠ anchor read + pos (-1) 0 1 := by
  rw [List.map_append,List.mem_append] at hp
  rcases hp with hp | hp
  · rw [source_slots] at hp
    refine ⟨?_,?_,?_⟩
    all_goals intro h; subst p; cases read <;> cases write
    all_goals simp [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
      anchor,pos,funext_iff,Fin.forall_fin_succ] at hp
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    have slab := tail_slab side read write x hx
    refine ⟨?_,?_,?_⟩
    all_goals intro h; rw [h] at slab; cases read
    all_goals norm_num [anchor,pos] at slab

/-- No original source tile occupies the replacement cell. -/
theorem replacement_absent (side : Fin 4) (read write : Bool) :
    anchor read + pos 0 0 1 ∉ ((Tile.Construction.Family.Select.oddData side).slots read write).map
        Prod.fst := by
  intro hp
  have hs := List.take_append_drop 11 ((Tile.Construction.Family.Select.oddData side).slots read
      write)
  rw [← hs,List.map_append,List.mem_append] at hp
  rcases hp with hp | hp
  · rw [source_slots] at hp
    cases read <;> cases write
    all_goals simp [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
      anchor,pos,funext_iff,Fin.forall_fin_succ] at hp
  · obtain ⟨x,hx,hp⟩ := List.mem_map.mp hp
    have slab := tail_slab side read write x hx
    rw [hp] at slab
    cases read <;> norm_num [anchor,pos] at slab

private theorem replacement_absent_cut (read final : Bool) :
    anchor read + pos 0 0 1 ∉ (occList read final).toFinset := by
  cases read <;> cases final
  all_goals simp [occList,Data.readGuard,Data.exitGuard,anchor,pos,
    funext_iff,Fin.forall_fin_succ]

private theorem untouched_neighbour (side : Fin 4) (read write : Bool)
    (r : Row) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
      ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11)
    (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).tile x.2.1 r e = some l) :
    cellMap read (nbr x.1 e) = nbr (cellMap read x.1) (faceFor l e) := by
  obtain ⟨⟨cls,selectors⟩,hface,hval⟩ := Option.map_eq_some_iff.mp hf
  have heq : cls = l.1 := congrArg Prod.fst hval
  have unmoved : ¬ movedClass l.1 := heq ▸
    untouched_no_moved side read write x hx e cls selectors hface
  have hp := untouched_positions side read write x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hxall : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write := by
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  have hn : nbr x.1 e ≠ anchor read + pos (-1) 0 0 := by
    intro hit
    rcases removed_neighbours side read write x.1 e
        (List.mem_map.mpr ⟨x,hxall,rfl⟩) hit with ⟨ha,_⟩ | ⟨hc,_⟩
    · exact hp.1 ha
    · exact hp.2.2 hc
  simp only [cellMap,if_neg hn,if_neg hp.2.1,faceFor,if_neg unmoved]

private theorem store_neighbour (side : Fin 4) (read write : Bool) (r : Row)
    (a b c : Slot) (rest : List Slot)
    (hd : ((Tile.Construction.Family.Select.oddData side).slots read write).drop 8 = a :: b :: c ::
        rest)
    (x : Slot) (hx : x ∈ [a,b,c]) (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).tile x.2.1 r e = some l) :
    cellMap read (nbr x.1 e) = nbr (cellMap read x.1) (faceFor l e) := by
  rw [source_slots] at hd
  cases read <;> cases write
  all_goals change _ :: _ :: _ :: _ = a :: b :: c :: rest at hd
  all_goals obtain ⟨ha,ht⟩ := List.cons.inj hd
  all_goals obtain ⟨hb,ht⟩ := List.cons.inj ht
  all_goals obtain ⟨hc,_⟩ := List.cons.inj ht
  all_goals subst a; subst b; subst c
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals rcases hx with rfl | rfl | rfl
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [Data.tile,Kind.face,
    BF0o.k8,BF0o.k9,BF0o.k10,BF0o.k11,BF0o.k133,BF0o.k134,
    BF0o.k195,BF0o.k196,BF0o.k197,BF0o.k252,BF0o.k253,BF0o.k254,
    xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [cellMap,anchor,faceFor,movedClass,swapFace,nbr,Position.translate,
    Direction.step,Pi.single_apply,Matrix.vecHead,Matrix.vecTail,AxisSign.coefficient,
    pos,funext_iff,Fin.forall_fin_succ,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

/-- Every original source face commutes with the spatial surgery and its
label-directed face motion. External targets are covered by this equality;
no global injectivity of the spatial map is assumed. -/
theorem neighbour_transport (side : Fin 4) (read write : Bool) (r : Row)
    (x : Slot) (hx : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write)
    (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).tile x.2.1 r e = some l) :
    cellMap read (nbr x.1 e) = nbr (cellMap read x.1) (faceFor l e) := by
  obtain ⟨a,b,c,rest,hd,_,_⟩ := actual_slots side read write
  have ho : (Tile.Construction.Family.Select.oddData side).slots read write =
      ((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++ a :: b :: c ::
          rest := by
    conv_lhs => rw [← List.take_append_drop 8 ((Tile.Construction.Family.Select.oddData side).slots
        read write)]
    rw [hd]
  have hr : ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11 = rest := by
    have h := congrArg (List.drop 3) hd
    simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero] using h
  rw [ho,List.mem_append] at hx
  rcases hx with hx | hx
  · exact untouched_neighbour side read write r x (List.mem_append.mpr (Or.inl hx)) e l hf
  · simp only [List.mem_cons] at hx
    rcases hx with ha | hb | hc | ht
    · exact store_neighbour side read write r a b c rest hd x (by simp [ha]) e l hf
    · exact store_neighbour side read write r a b c rest hd x (by simp [hb]) e l hf
    · exact store_neighbour side read write r a b c rest hd x (by simp [hc]) e l hf
    · exact untouched_neighbour side read write r x
        (List.mem_append.mpr (Or.inr (hr.symm ▸ ht))) e l hf

private theorem head_extra (side : Fin 4) (key : Nat) :
    (Tile.Construction.Family.Select.oddData side).head key ∈
        (Tile.Construction.Family.Select.oddData side).extras := by
  have hh : (Tile.Construction.Family.Select.oddData side).head key = BF0o.head key := by
    fin_cases side <;> rfl
  have he : (Tile.Construction.Family.Select.oddData side).extras = BF0o.extras := by
    fin_cases side <;> rfl
  rw [hh,he]
  unfold BF0o.head
  split_ifs <;> simp [BF0o.extras]

private theorem exit_transport (side : Fin 4) (r : Row) (final : Bool) :
    TileTransport ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0) r).2
      ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0) r).2 := by
  cases final
  · exact lu_transport side r.t
  · exact extras_transport side _ (head_extra side _)

private theorem route_stock (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) (final : Bool)
    (m : PhysicalMove 3 Label)
    (hm : m ∈ Tile.Construction.Head.EvenCbpRegistration.route
        (Tile.Construction.Family.Select.oddData side) r final) :
    m.2 ∈ (Tile.Construction.Family.Select.oddData side).stock := by
  rw [Tile.Construction.Head.EvenCbpRegistration.route,List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact (Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr x hx
  · simp only [List.mem_singleton] at hm
    subst m
    cases final
    · obtain ⟨hs,ho⟩ := ((Tile.Construction.Family.Select.oddData side).mem_rows r).mp hr
      have ht := ((Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).opts_prop r.s hs r.b).2.2
          _ ho
      exact (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).luTile_mem r.t ht
    · exact ((Tile.Construction.Family.Select.oddData side).mem_stock _).mpr
        (Or.inr (head_extra side _))

/-- The full-tile image is chosen only from the proved image theorem.
The membership branch is logical; no inventory is computed. -/
private def tileMap (side : Fin 4) (u : PTile) : PTile :=
  if h : u ∈ (Tile.Construction.Family.Select.oddData side).stock then
      Classical.choose (stock_image side u h) else u

private theorem tileMap_spec (side : Fin 4) (u : PTile)
    (hu : u ∈ (Tile.Construction.Family.Select.oddData side).stock) :
    tileMap side u ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock ∧
      TileTransport u (tileMap side u) := by
  simp only [tileMap,dif_pos hu]
  exact Classical.choose_spec (stock_image side u hu)

private theorem tileMap_eq (side : Fin 4) (u v : PTile)
    (hu : u ∈ (Tile.Construction.Family.Select.oddData side).stock) (ht : TileTransport u v) :
    tileMap side u = v := (tileMap_spec side u hu).2.unique ht

private def mapMove (side : Fin 4) (read : Bool) (m : PhysicalMove 3 Label) :
    PhysicalMove 3 Label := (cellMap read m.1,tileMap side m.2)

private theorem cut_image (read final : Bool) :
    Finset.image (cellMap read) (occList read final).toFinset = (occList read final).toFinset := by
  cases read <;> cases final
  all_goals simp [occList,Data.readGuard,Data.exitGuard,cellMap,anchor,pos,
    funext_iff,Fin.forall_fin_succ]

private theorem exit_position (side : Fin 4) (r : Row) (read final : Bool) :
    cellMap read ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0) r).1 =
      ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0) r).1 := by
  cases read <;> cases final
  all_goals simp [Data.exitMove,cellMap,anchor,nbr,Position.translate,Direction.step,
    AxisSign.coefficient,Pi.single_apply,Matrix.vecHead,Matrix.vecTail,pos,funext_iff,
    Fin.forall_fin_succ,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

private theorem replacement_absent_route (side : Fin 4) (r : Row) (final : Bool)
    (m : PhysicalMove 3 Label)
    (hm : m ∈ Tile.Construction.Head.EvenCbpRegistration.route
        (Tile.Construction.Family.Select.oddData side) r final) :
    m.1 ≠ anchor r.b + pos 0 0 1 := by
  rw [Tile.Construction.Head.EvenCbpRegistration.route,List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    intro h
    apply replacement_absent side r.b r.bp
    exact List.mem_map.mpr ⟨x,hx,h⟩
  · simp only [List.mem_singleton] at hm
    subst m
    intro h
    have hh := congrArg (fun p : Position 3 => p 0) h
    cases final <;> cases hb : r.b
    all_goals norm_num [Data.exitMove,anchor,nbr,Position.translate,Direction.step,
      AxisSign.coefficient,Pi.single_apply,Matrix.vecHead,Matrix.vecTail,pos,Fin.ext_iff,yp,zp,
          hb] at hh

private theorem old_tileSet (side : Fin 4) :
    (Tile.Construction.Labels.SelExhaustion.srcSys (Tile.Construction.Align.Chain.oddTable
        side)).tileSet =
      (Tile.Construction.Family.Select.oddData side).stock := by
  rw [data_table]
  rfl

private theorem incoming_filter (S : System 3 Label) (hS : S.glue = physics)
    (u : PTile) (e : Direction 3) (l : Label) (hf : u e = some l) :
    indexedIncoming S (selIndex S) u e = S.tileSet.filter (fun t => t e.opposite = some l) := by
  ext t
  rw [Tile.Construction.Select.Select.mem_indexedIncoming S hS u e l hf]
  simp only [Finset.mem_filter]

/-- A local route step transports with the exact image of its occupied
cut. Injectivity is used only for the actual next cell and cut carrier. -/
private theorem step_transport (side : Fin 4) (read : Bool)
    (occ : Finset (Position 3)) (m next : PhysicalMove 3 Label) (out : Direction 3)
    (hm : m.2 ∈ (Tile.Construction.Family.Select.oddData side).stock)
    (hn : next.2 ∈ (Tile.Construction.Family.Select.oddData side).stock)
    (cutAbsent : ∀ p ∈ occ, p ≠ anchor read + pos 0 0 1)
    (nextAbsent : next.1 ≠ anchor read + pos 0 0 1)
    (natural : ∀ e l, m.2 e = some l →
      cellMap read (nbr m.1 e) = nbr (cellMap read m.1) (faceFor l e))
    (step : LocalStepC (Tile.Construction.Labels.SelExhaustion.srcSys
        (Tile.Construction.Align.Chain.oddTable side))
      (selIndex (Tile.Construction.Labels.SelExhaustion.srcSys
          (Tile.Construction.Align.Chain.oddTable side))) occ m out (next,none)) :
    ∃ newOut, LocalStepC (numeric_system side) (selIndex (numeric_system side))
      (Finset.image (cellMap read) occ) (mapMove side read m) newOut
          (mapMove side read next,none) := by
  let oldS := Tile.Construction.Labels.SelExhaustion.srcSys
      (Tile.Construction.Align.Chain.oddTable side)
  have hmem : next.2 ∈ indexedIncoming oldS (selIndex oldS) m.2 out := by
    rw [step.receivers,Entry.tiles]
    exact Finset.mem_singleton_self _
  cases hface : m.2 out with
  | none =>
      have empty : indexedIncoming oldS (selIndex oldS) m.2 out = ∅ := by
        simp [indexedIncoming,hface]
      rw [empty] at hmem
      exact (Finset.notMem_empty _ hmem).elim
  | some label =>
      have curr := (tileMap_spec side m.2 hm).2
      have nextSpec := tileMap_spec side next.2 hn
      have newFace : tileMap side m.2 (faceFor label out) = some label := by
        apply (curr (faceFor label out) label).mpr
        simpa only [faceFor_involutive] using hface
      have oldFibre : (Tile.Construction.Family.Select.oddData side).stock.filter
          (fun t => t out.opposite = some label) = {next.2} := by
        have hh := incoming_filter oldS rfl m.2 out label hface
        rw [old_tileSet] at hh
        exact hh.symm.trans (by simpa only [Entry.tiles] using step.receivers)
      have newFibre := singleton_fibre side next.2 (tileMap side next.2)
        nextSpec.1 nextSpec.2 out label oldFibre
      refine ⟨faceFor label out,?_,?_,?_,?_⟩
      · change nbr (cellMap read m.1) (faceFor label out) = cellMap read next.1
        rw [← natural out label hface,step.position]
      · change cellMap read next.1 ∉ Finset.image (cellMap read) occ
        intro hnew
        obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hnew
        have eq := cellMap_injective read p next.1 (cutAbsent p hp) nextAbsent he
        exact step.fresh (eq ▸ hp)
      · change indexedIncoming (numeric_system side) (selIndex (numeric_system side))
          (tileMap side m.2) (faceFor label out) = _
        rw [incoming_filter (numeric_system side) rfl _ _ label newFace]
        change (Tile.Construction.Family.Select.oddData side).elbow.stock.filter
          (fun t => t (faceFor label out).opposite = some label) = _
        simpa only [Entry.tiles,mapMove] using newFibre
      · intro e notOut
        cases he : tileMap side m.2 e with
        | none =>
            right
            simp only [mapMove,indexedIncoming,he]
        | some l =>
            have oldFace := (curr e l).mp he
            have oldNotOut : faceFor l e ≠ out := by
              intro eq
              have h := oldFace
              rw [eq,hface] at h
              have same : label = l := Option.some.inj h
              subst l
              apply notOut
              calc
                e = faceFor label (faceFor label e) := (faceFor_involutive label e).symm
                _ = faceFor label out := by rw [eq]
            rcases step.other (faceFor l e) oldNotOut with occupied | empty
            · left
              have natEq := natural (faceFor l e) l oldFace
              rw [faceFor_involutive] at natEq
              exact Finset.mem_image.mpr ⟨nbr m.1 (faceFor l e),occupied,natEq⟩
            · right
              have hh := incoming_filter oldS rfl m.2 (faceFor l e) l oldFace
              rw [old_tileSet] at hh
              have oldEmpty : (Tile.Construction.Family.Select.oddData side).stock.filter
                  (fun t => t (faceFor l e).opposite = some l) = ∅ := hh.symm.trans empty
              have newEmpty := empty_fibre side (faceFor l e) l oldEmpty
              rw [faceFor_involutive] at newEmpty
              change indexedIncoming (numeric_system side) (selIndex (numeric_system side))
                (tileMap side m.2) e = ∅
              rw [incoming_filter (numeric_system side) rfl _ _ l he]
              exact newEmpty

private theorem route_transport (side : Fin 4) (read : Bool)
    (l : List (PhysicalMove 3 Label)) (occ : Finset (Position 3))
    (stock : ∀ m ∈ l, m.2 ∈ (Tile.Construction.Family.Select.oddData side).stock)
    (absent : ∀ m ∈ l, m.1 ≠ anchor read + pos 0 0 1)
    (cutAbsent : ∀ p ∈ occ, p ≠ anchor read + pos 0 0 1)
    (natural : ∀ m ∈ l, ∀ e label, m.2 e = some label →
      cellMap read (nbr m.1 e) = nbr (cellMap read m.1) (faceFor label e))
    (checked : RouteOKC (Tile.Construction.Labels.SelExhaustion.srcSys
        (Tile.Construction.Align.Chain.oddTable side))
      (selIndex (Tile.Construction.Labels.SelExhaustion.srcSys
          (Tile.Construction.Align.Chain.oddTable side))) occ
      (l.map fun m => (m,none))) :
    RouteOKC (numeric_system side) (selIndex (numeric_system side))
      (Finset.image (cellMap read) occ)
      ((l.map (mapMove side read)).map fun m => (m,none)) := by
  induction l generalizing occ with
  | nil => trivial
  | cons x xs ih =>
      cases xs with
      | nil => trivial
      | cons y ys =>
          obtain ⟨⟨out,step⟩,tail⟩ := checked
          obtain ⟨newOut,newStep⟩ := step_transport side read occ x y out
            (stock x (by simp)) (stock y (by simp)) cutAbsent (absent y (by simp))
            (natural x (by simp)) step
          refine ⟨⟨newOut,newStep⟩,?_⟩
          have hs : ∀ m ∈ y :: ys, m.2 ∈ (Tile.Construction.Family.Select.oddData side).stock := by
            intro m hm
            exact stock m (List.mem_cons_of_mem x hm)
          have ha : ∀ m ∈ y :: ys, m.1 ≠ anchor read + pos 0 0 1 := by
            intro m hm
            exact absent m (List.mem_cons_of_mem x hm)
          have hc : ∀ p ∈ insert x.1 occ, p ≠ anchor read + pos 0 0 1 := by
            intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp
            · exact absent x (by simp)
            · exact cutAbsent p hp
          have hn : ∀ m ∈ y :: ys, ∀ e label, m.2 e = some label →
              cellMap read (nbr m.1 e) = nbr (cellMap read m.1) (faceFor label e) := by
            intro m hm
            exact natural m (List.mem_cons_of_mem x hm)
          have hh := ih (insert x.1 occ) hs ha hc hn tail
          simpa only [Finset.image_insert,List.map_cons,mapMove] using hh


/-- Untouched source slots retain their complete positioned tile. -/
private theorem map_untouched (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).take 8 ++
      ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11) :
    mapMove side r.b (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) =
      (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
  have hp := untouched_positions side r.b r.bp x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hall : x ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  have ht : TileTransport ((Tile.Construction.Family.Select.oddData side).tile x.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
    apply untouched_tile
    intro e cls selectors hf
    exact untouched_no_moved side r.b r.bp x hx e cls selectors hf
  have hm := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      x hall) ht
  simp only [mapMove,cellMap,if_neg hp.2.1,hm]

/-- The three moved slots use their original row and exact new positions. -/
private theorem map_store (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows)
    (a b c : Slot) (rest : List Slot)
    (hd : ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 8 = a :: b :: c ::
        rest) :
    mapMove side r.b (a.1,(Tile.Construction.Family.Select.oddData side).tile a.2.1 r) =
      ((Tile.Construction.Select.OddElbowSource.saSlot a).1,
        (Tile.Construction.Family.Select.oddData side).tile
            (Tile.Construction.Select.OddElbowSource.saSlot a).2.1 r) ∧
    mapMove side r.b (b.1,(Tile.Construction.Family.Select.oddData side).tile b.2.1 r) =
      ((Tile.Construction.Select.OddElbowSource.elbowSlot a b).1,
        (Tile.Construction.Family.Select.oddData side).tile
            (Tile.Construction.Select.OddElbowSource.elbowSlot a b).2.1 r) ∧
    mapMove side r.b (c.1,(Tile.Construction.Family.Select.oddData side).tile c.2.1 r) =
      ((Tile.Construction.Select.OddElbowSource.sbSlot b c).1,
        (Tile.Construction.Family.Select.oddData side).tile
            (Tile.Construction.Select.OddElbowSource.sbSlot b c).2.1 r) := by
  have ha : a ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8); rw [hd]; simp
  have hb : b ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8); rw [hd]; simp
  have hc : c ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8); rw [hd]; simp
  have ht := actual_store_transport side r.b r.bp r a b c rest hd
  have ta := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      a ha) ht.1
  have tb := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      b hb) ht.2.1
  have tc := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      c hc) ht.2.2
  simp only [mapMove,Tile.Construction.Select.OddElbowSource.saSlot,
      Tile.Construction.Select.OddElbowSource.elbowSlot,
    Tile.Construction.Select.OddElbowSource.sbSlot,ta,tb,tc,Prod.mk.injEq,and_true]
  rw [source_slots] at hd
  cases hread : r.b <;> cases hwrite : r.bp
  all_goals rw [hread,hwrite] at hd
  all_goals change _ :: _ :: _ :: _ = a :: b :: c :: rest at hd
  all_goals obtain ⟨ha,ht⟩ := List.cons.inj hd
  all_goals obtain ⟨hb,ht⟩ := List.cons.inj ht
  all_goals obtain ⟨hc,_⟩ := List.cons.inj ht
  all_goals subst a; subst b; subst c
  all_goals simp [cellMap,anchor,hread,pos,funext_iff,Fin.forall_fin_succ]

/-- Spatial and full-tile transport gives exactly the installed elbowed
station, preserving its original ordering and arbitrary row states. -/
theorem map_station (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) :
    (Tile.Construction.Head.EvenCbpRegistration.station
        (Tile.Construction.Family.Select.oddData side) r).map (mapMove side r.b) =
      Tile.Construction.Head.EvenCbpRegistration.station
          (Tile.Construction.Family.Select.oddData side).elbow r := by
  obtain ⟨a,b,c,rest,hd,_,hn⟩ := actual_slots side r.b r.bp
  have ho : (Tile.Construction.Family.Select.oddData side).slots r.b r.bp =
      ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).take 8 ++ a :: b :: c ::
          rest := by
    conv_lhs => rw [← List.take_append_drop 8 ((Tile.Construction.Family.Select.oddData side).slots
        r.b r.bp)]
    rw [hd]
  have hs : ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11 = rest := by
    have h := congrArg (List.drop 3) hd
    simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero] using h
  have hp : ∀ x ∈ ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).take 8,
      mapMove side r.b (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) =
        (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
    intro x hx
    exact map_untouched side r hr x (List.mem_append.mpr (Or.inl hx))
  have htail : ∀ x ∈ rest,
      mapMove side r.b (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) =
        (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
    intro x hx
    exact map_untouched side r hr x (List.mem_append.mpr (Or.inr (hs.symm ▸ hx)))
  have hstore := map_store side r hr a b c rest hd
  unfold Tile.Construction.Head.EvenCbpRegistration.station
  rw [hn]
  conv_lhs => rw [ho]
  simp only [List.map_append,List.map_cons,List.map_map,
      Tile.Construction.Passes.Cbp.Elbow.tile_elbow,
    Function.comp_def]
  rw [List.map_congr_left hp,List.map_congr_left htail,hstore.1,hstore.2.1,hstore.2.2]


private theorem exit_unmoved (side : Fin 4) (r : Row) (final : Bool)
    (e : Direction 3) (l : Label)
    (hf : ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0) r).2 e =
        some l) :
    ¬ movedClass l.1 := by
  cases final
  · change (Tile.Construction.Family.Select.oddData side).luTile r.t e = some l at hf
    have hk : (Tile.Construction.Family.Select.oddData side).luKind = BF0o.k0 := by
        fin_cases side <;> rfl
    unfold Data.luTile at hf
    obtain ⟨⟨cls,selectors⟩,hc,hl⟩ := Option.map_eq_some_iff.mp hf
    rw [hk] at hc
    obtain ⟨axis,sign⟩ := e
    fin_cases axis <;> cases sign
    all_goals simp [BF0o.k0,Kind.face,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hc
    all_goals obtain ⟨rfl,rfl⟩ := hc
    all_goals subst l
    all_goals simp [movedClass]
  · change (Tile.Construction.Family.Select.oddData side).head
      ((Tile.Construction.Family.Select.oddData side).keyOf r.t) e = some l at hf
    have hh : (Tile.Construction.Family.Select.oddData side).head = BF0o.head := by
        fin_cases side <;> rfl
    rw [hh] at hf
    unfold BF0o.head at hf
    split_ifs at hf
    all_goals obtain ⟨axis,sign⟩ := e
    all_goals fin_cases axis <;> cases sign
    all_goals simp [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm,
      mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
    all_goals subst l
    all_goals simp [movedClass]

/-- Terminal targets are external to the moved store cell, on every face.
This establishes the queried-neighbour case beyond the source-slot carrier. -/
private theorem exit_neighbour (side : Fin 4) (r : Row) (final : Bool)
    (e : Direction 3) (l : Label)
    (hf : ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0) r).2 e =
        some l) :
    cellMap r.b (nbr ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0)
        r).1 e) =
      nbr (cellMap r.b ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0)
          r).1) (faceFor l e) := by
  have hu := exit_unmoved side r final e l hf
  rw [exit_position,faceFor,if_neg hu]
  apply if_neg
  intro h
  have hh := congrArg (fun p : Position 3 => p 0) h
  obtain ⟨axis,sign⟩ := e
  cases final <;> cases hb : r.b <;> fin_cases axis <;> cases sign
  all_goals norm_num [Data.exitMove,anchor,nbr,Position.translate,Direction.step,
    AxisSign.coefficient,Pi.single_apply,Matrix.vecHead,Matrix.vecTail,pos,Fin.ext_iff,yp,zp,
        hb] at hh

private theorem map_route (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) (final : Bool) :
    (Tile.Construction.Head.EvenCbpRegistration.route (Tile.Construction.Family.Select.oddData side)
        r final).map (mapMove side r.b) =
      Tile.Construction.Head.EvenCbpRegistration.route (Tile.Construction.Family.Select.oddData
          side).elbow r final := by
  have ht := tileMap_eq side _ _
    (route_stock side r hr final _ (List.mem_append_right _ (List.mem_singleton_self _)))
    (exit_transport side r final)
  simp only [Tile.Construction.Head.EvenCbpRegistration.route,List.map_append,List.map_singleton,
      map_station side r hr]
  congr 1
  apply congrArg List.singleton
  apply Prod.ext
  · exact exit_position side r r.b final
  · exact ht

/-- The complete original odd route is valid after elbow surgery. All
certificate premises concern the actual original row and its original key;
no post-elbow route condition is carried as an assumption. -/
theorem numeric_route (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows)
    (ho : (Tile.Construction.Family.Select.oddData side).opts r.s r.b = [(r.bp,r.t)])
    (final : Bool)
    (live : final = true → (Tile.Construction.Family.Select.oddData side).keyOf r.t ∈
      (Tile.Construction.Family.Select.oddData side).liveKeys) :
    RouteOKC (numeric_system side) (selIndex (numeric_system side))
      (occList r.b final).toFinset
      ((Tile.Construction.Head.EvenCbpRegistration.route
          (Tile.Construction.Family.Select.oddData side).elbow r final).map fun m => (m,none)) := by
  have old := old_numeric_route side r hr ho final live
  have mapped := route_transport side r.b
    (Tile.Construction.Head.EvenCbpRegistration.route (Tile.Construction.Family.Select.oddData side)
        r final)
    (occList r.b final).toFinset
    (route_stock side r hr final)
    (replacement_absent_route side r final)
    (fun p hp h => replacement_absent_cut r.b final (h ▸ hp))
    (by
      intro m hm e l hf
      rcases List.mem_append.mp hm with hs | he
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
        exact neighbour_transport side r.b r.bp r x hx e l hf
      · simp only [List.mem_singleton] at he
        subst m
        exact exit_neighbour side r final e l hf)
    old
  simpa only [cut_image,map_route side r hr final] using mapped


/-- At an actual dispatch column, row validity, singleton options and the
terminal key are all supplied by the original installed trace. -/
theorem actual_numeric_route (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (odd : root.phaseParity ph.val = true) :
    RouteOKC (numeric_system root.side) (selIndex (numeric_system root.side))
      (occList tr.row.b (decide (col.val+1 = (root.phaseWord ph.val).bits.length))).toFinset
      ((Tile.Construction.Head.EvenCbpRegistration.route
          (Tile.Construction.Family.Select.oddData root.side).elbow tr.row
        (decide (col.val+1 = (root.phaseWord ph.val).bits.length))).map fun m => (m,none)) := by
  have hr : tr.row ∈ (Tile.Construction.Family.Select.oddData root.side).rows := by
    have h := tr.row_mem
    simpa only [odd,Tile.Construction.Passes.Out.OutgoingSource.cbpData,if_true,
        Tile.Construction.Passes.Cbp.Elbow.rows_elbow] using h
  have ho : (Tile.Construction.Family.Select.oddData root.side).opts tr.row.s tr.row.b =
      [(tr.row.bp,tr.row.t)] := by
    have h := Tile.Construction.Head.EvenCbpRegistration.trace_opts root ph col tr
    simpa only [odd,Tile.Construction.Passes.Out.OutgoingSource.cbpData,if_true,Data.opts,
        Data.keyOf,Data.elbow] using h
  apply numeric_route root.side tr.row hr ho
  intro hf
  have last : col.val+1 = (root.phaseWord ph.val).bits.length := of_decide_eq_true hf
  have key : (Tile.Construction.Family.Select.oddData root.side).keyOf tr.row.t =
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId (root.phaseKey ph.val) := by
    simpa only [odd,Tile.Construction.Passes.Out.OutgoingSource.cbpData,if_true,Data.opts,
        Data.keyOf,Data.elbow] using
      Tile.Construction.Head.EvenCbpRegistration.last_live root ph col tr last
  rw [key]
  have keys : (Tile.Construction.Family.Select.oddData root.side).liveKeys = [0,1,2,3] := by
    simpa only [Tile.Construction.Passes.Out.OutgoingSource.cbpData,if_true,Data.elbow] using
        Tile.Construction.Passes.Cbp.Keys.installed_liveKeys root.side true
  rw [keys]
  have phase : root.phaseKey ph.val = .align ∨ root.phaseKey ph.val = .pace ∨
      root.phaseKey ph.val = .fup := by
    unfold Root.phaseKey
    split_ifs <;> simp
  rcases phase with
      h | h | h <;> rw [h] <;> simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId]


theorem odd_data (side : Fin 4) : cbpData side true =
    (Tile.Construction.Family.Select.oddData side).elbow := by
  simp only [cbpData,if_true]

theorem head (side : Fin 4) (read write : Bool) :
    ((Tile.Construction.Family.Select.oddData side).elbow.slots read write).head? =
      some (pos (-1) 1 1,(Tile.Construction.Family.Select.oddData side).elbow.luKind,
          Mode.plain) := by
  rw [show (Tile.Construction.Family.Select.oddData side).elbow.luKind =
      (Tile.Construction.Family.Select.oddData side).luKind from rfl]
  obtain ⟨a,b,c,rest,hd,_,hn⟩ := actual_slots side read write
  rw [hn]
  have hh := (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).head read write
  rw [List.head?_append,List.head?_take]
  rw [if_neg (by omega),hh]
  rfl

theorem tile_lu (side : Fin 4) (r : Row) :
    (Tile.Construction.Family.Select.oddData side).elbow.tile
        (Tile.Construction.Family.Select.oddData side).elbow.luKind r =
      (Tile.Construction.Family.Select.oddData side).elbow.luTile r.s := by
  exact (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).tile_lu r

end Elbow


/-- Actual whole-star contact is pulled back to the installed odd numeric
system; the initial input remains explicit for actual vacancy exclusion. -/
theorem contact_numeric (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (other : PhysicalTile 3 String) (e : Direction 3)
    (stock : other ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (bond : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (renderSelect side true ((Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r))
          other e) :
    ∃ d : Direction 3, e = Tile.Construction.Labels.SelExhaustion.σk side d ∧
      ((j = 0 ∧ d = zm) ∨ ∃ v,
        v ∈ incomingTiles (Elbow.numeric_system side) ((Tile.Construction.Family.Select.oddData
            side).elbow.tile x.2.1 r) d ∧
        other = renderSelect side true v) := by
  let perm := Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      side).val)
  let d := perm.symm e
  have he : Tile.Construction.Labels.SelExhaustion.σk side d = e := Equiv.apply_symm_apply perm e
  refine ⟨d,he.symm,?_⟩
  by_cases entry : j = 0 ∧ d = zm
  · exact Or.inl entry
  right
  obtain ⟨label,hface,hother⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
  rw [← he] at hface
  unfold renderSelect at hface
  rw [Tile.Construction.Frames.Frozen.tile_apply,Tile.Construction.Labels.SelExhaustion.σk_symm]
      at hface
  simp only [GlueLift.liftTile_apply,Option.map_map,Function.comp_def] at hface
  obtain ⟨l,hl,hlabel⟩ := Option.map_eq_some_iff.mp hface
  have fibre := Tile.Construction.Odd.SlotReceiver.slot_star_fibre side r hr j x hx d l hl entry
  have mem : other ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (Tile.Construction.Family.SelectSpelling.spell side (true,l)))) := by
    apply Tile.Construction.Family.Inventory.mem_fibre.mpr
    refine ⟨stock,?_⟩
    simpa only [he,← hlabel] using hother
  rw [fibre] at mem
  obtain ⟨v,hv,hvEq⟩ := Finset.mem_image.mp mem
  obtain ⟨hv,hrecv⟩ := Finset.mem_filter.mp hv
  refine ⟨v,?_,hvEq.symm⟩
  apply mem_incomingTiles.mpr
  refine ⟨hv,?_⟩
  change 0 < physics.bond (v d.opposite) (((Tile.Construction.Family.Select.oddData side).elbow.tile
      x.2.1 r) d)
  rw [hrecv,hl]
  simp [GluePhysics.bond,physics]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- No cell of the original numeric route cut can be the fresh raw child.
The producer cell in a later column is obtained from its actual strict
Tower ancestor; the two guard cells are original strip requirements. -/
theorem occupied_excluded (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr)
    (free : (history.placement c).position ∉
      (AuthSource.dispatch d : AuthSource code hcode hseed).Blk)
    (q : Position 3)
    (occupied : q ∈ (occList tr.row.b (decide (col.val+1 =
        (root.phaseWord ph.val).bits.length))).toFinset ∪
      (((Tile.Construction.Head.EvenCbpRegistration.station
        (cbpData root.side (root.phaseParity ph.val)) tr.row).take d.index.val).map
            Prod.fst).toFinset)
    (atCell : (history.placement c).position = (root.phaseFrame ph.val).place
      (Position.translate (cbpStationOrigin root.side (root.phaseParity ph.val)
        (root.phaseWord ph.val).bits.length col.val) q)) : False := by
  rcases Finset.mem_union.mp occupied with hcut | hprior
  · simp only [occList,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hcut
    rcases hcut with rfl | rfl | rfl
    · exact Tile.Construction.Head.EvenCbpRegistration.producer_occupied T c hc p hp d registered
        root ph col tr piece free atCell
    · apply free
      have mem : (⟨.read col.val ((root.phaseWord ph.val).bits.get col),
          (root.phaseFrame ph.val).place (Position.translate
            (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
                (root.phaseWord ph.val).bits.length col.val)
            (Tile.Construction.Passes.Delay.Driver.readGuard ((root.phaseWord ph.val).bits.get
                col)))⟩ : Need) ∈
          strip (root.phaseWord ph.val) (root.phaseFrame ph.val) := by
        apply List.mem_append_left
        apply List.mem_flatMap.mpr
        exact ⟨col,List.mem_finRange col,by simp⟩
      have hm := Tile.Construction.Head.EvenCbpRegistration.strip_mem
        (code := code) (hcode := hcode) (hseed := hseed) d root ph col tr piece _ mem
      rw [atCell]
      convert hm using 1
      rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,tr.read_eq]
      rfl
    · apply free
      have mem : (⟨.exit col.val (decide (col.val+1 = (root.phaseWord ph.val).bits.length)),
          (root.phaseFrame ph.val).place (Position.translate
            (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
                (root.phaseWord ph.val).bits.length col.val)
            (Tile.Construction.Passes.Delay.Driver.exitGuard
              (decide (col.val+1 = (root.phaseWord ph.val).bits.length))))⟩ : Need) ∈
          strip (root.phaseWord ph.val) (root.phaseFrame ph.val) := by
        apply List.mem_append_left
        apply List.mem_flatMap.mpr
        exact ⟨col,List.mem_finRange col,by simp⟩
      have hm := Tile.Construction.Head.EvenCbpRegistration.strip_mem
        (code := code) (hcode := hcode) (hseed := hseed) d root ph col tr piece _ mem
      rw [atCell]
      convert hm using 1
      rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
      rfl
  · apply free
    rw [atCell]
    apply prior_mem_Blk
    obtain ⟨m,hm,hq⟩ := List.mem_map.mp (List.mem_toFinset.mp hprior)
    have view := station_view d root ph col tr piece
    have taken := congrArg (fun l => (l.take d.index.val).map Prod.fst) view
    simp only [Tile.Construction.Passes.Cbp.StationLinks.stationMoves, ← List.map_take,List.map_map]
        at taken
    change _ ∈ ((d.source.moves.take d.index.val).map
      (Prod.fst ∘ fun m => (d.frame.place m.1,m.2)))
    have frame : d.frame = root.phaseFrame ph.val := by
      simp only [Occurrence.frame,piece,SourcePiece.frame]
    rw [taken,frame]
    obtain ⟨slot,hs,he⟩ := List.mem_map.mp
      (show m ∈ (((cbpData root.side (root.phaseParity ph.val)).slots tr.row.b tr.row.bp).take
          d.index.val).map
        (fun x => (x.1,(cbpData root.side (root.phaseParity ph.val)).tile x.2.1 tr.row)) from by
          simpa only [Tile.Construction.Head.EvenCbpRegistration.station,List.map_take] using hm)
    refine List.mem_map.mpr ⟨slot,hs,?_⟩
    subst m
    simp only [Function.comp_apply,Prod.fst] at hq ⊢
    rw [hq]


private def physicalMove (side : Fin 4) (f : NativeFrame) (offset : Position 3)
    (m : PhysicalMove 3 Label) : PhysicalMove 3 String :=
  (f.place (Position.translate offset m.1),renderSelect side true m.2)

open Tile.Construction.Head.EvenCbpRegistration (station route successor_of_node take_choice_mono
    serial_child
  serial_bound inherited_bound station_last_position last_live)
open Tile.Construction.Dispatch.ReturnRegistration (phase_prefix)

private theorem view_at (d : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (odd : root.phaseParity ph.val = true) :
    (d.position,d.tile) = physicalMove root.side (root.phaseFrame ph.val)
      (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val)
      ((station (Tile.Construction.Family.Select.oddData root.side).elbow tr.row)[d.index.val]'(by
        have h := d.index.isLt
        simpa only [piece,SourcePiece.moves,List.length_map,odd,Elbow.odd_data,station,
            List.length_map] using h)) := by
  have view := station_view d root ph col tr piece
  have fr : d.frame = root.phaseFrame ph.val := by
    simp only [Occurrence.frame,piece,SourcePiece.frame]
  simp only [Tile.Construction.Passes.Cbp.StationLinks.stationMoves,odd,Elbow.odd_data] at view
  rw [fr] at view
  have placed : (d.source.moves.map fun m => ((root.phaseFrame ph.val).place m.1,m.2)) =
      (station (Tile.Construction.Family.Select.oddData root.side).elbow tr.row).map
        (physicalMove root.side (root.phaseFrame ph.val)
          (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val)) := by
    simpa only [station,List.map_map,Function.comp_def,physicalMove,renderSelect] using view
  have h := congrArg (fun l => l[d.index.val]?) placed
  simp only [List.getElem?_map,List.getElem?_eq_getElem d.index.isLt,Option.map_some] at h
  have bound : d.index.val < (station (Tile.Construction.Family.Select.oddData root.side).elbow
      tr.row).length := by
    have hi := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,odd,Elbow.odd_data,station,List.length_map]
        using hi
  rw [List.getElem?_eq_getElem bound,Option.map_some] at h
  simpa only [Occurrence.position,Occurrence.tile,Occurrence.localMove,fr] using Option.some.inj h

private theorem actual_next (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (odd : root.phaseParity ph.val = true) :
    let D := (Tile.Construction.Family.Select.oddData root.side).elbow
    let final := decide (col.val+1 = (root.phaseWord ph.val).bits.length)
    ∃ out : Direction 3,
      let i := d.index.val
      let next := (route D tr.row final)[i+1]'(by
        have len : d.source.moves.length =
            ((Tile.Construction.Family.Select.oddData root.side).elbow.slots tr.row.b
                tr.row.bp).length := by
          rw [piece]
          simp only [SourcePiece.moves,List.length_map,odd,Elbow.odd_data]
        have hi : d.index.val < ((Tile.Construction.Family.Select.oddData root.side).elbow.slots
            tr.row.b tr.row.bp).length :=
          lt_of_lt_of_eq d.index.isLt len
        simpa only [D,i,route,station,List.length_append,List.length_map,List.length_singleton]
          using Nat.add_lt_add_right hi 1)
      (history.placement c).position = (physicalMove root.side (root.phaseFrame ph.val)
        (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val) next).1 ∧
      (history.placement c).tile = renderSelect root.side true next.2 ∧
      nbr d.localMove.1 out = Position.translate
        (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val) next.1 ∧
      (raw.parent c).direction.opposite = d.frame.direction out := by
  dsimp only
  let D := (Tile.Construction.Family.Select.oddData root.side).elbow
  let final := decide (col.val+1 = (root.phaseWord ph.val).bits.length)
  let slots := D.slots tr.row.b tr.row.bp
  let O := cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val
  let F := root.phaseFrame ph.val
  have bound : d.index.val < slots.length := by
    have hi := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,odd,Elbow.odd_data] using hi
  let x := slots[d.index.val]'bound
  have hx : slots[d.index.val]? = some x := List.getElem?_eq_getElem bound
  have fr : d.frame = F := by simp only [Occurrence.frame,piece,SourcePiece.frame]; rfl
  have current : (d.position,d.tile) = physicalMove root.side F O
      (x.1,D.tile x.2.1 tr.row) := by
    simpa only [station,List.getElem_map] using view_at d root ph col tr piece odd
  have hlocal : d.localMove.1 = Position.translate O x.1 := by
    simp only [Occurrence.localMove,piece,SourcePiece.moves,odd,Elbow.odd_data,List.getElem_map]
    rfl
  obtain ⟨position,stock,bond,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p
      hp hpar
  rw [registered] at position bond free
  change (history.placement c).position = nbr d.position _ at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile _ _
      at bond
  have tileCurrent : d.tile = renderSelect root.side true (D.tile x.2.1 tr.row) :=
      congrArg Prod.snd current
  rw [tileCurrent] at bond
  have hr : tr.row ∈ D.rows := by simpa only [odd,Elbow.odd_data] using tr.row_mem
  obtain ⟨e,he,hrecv⟩ := contact_numeric root.side tr.row hr d.index.val x hx
    (history.placement c).tile (raw.parent c).direction.opposite stock bond
  have dir : d.frame.direction e = (raw.parent c).direction.opposite := by
    rw [fr,Tile.Construction.Head.EvenCbpRegistration.frame_direction root.side F
        (Tile.Construction.Dispatch.ReturnRegistration.phaseFrame_turn root ph.val)]
    exact he.symm
  have native : (history.placement c).position = F.place (Position.translate O (nbr x.1 e)) := by
    have posCurrent : d.position = F.place (Position.translate O x.1) := congrArg Prod.fst current
    rw [position,posCurrent]
    change nbr (F.place (Position.translate O x.1)) _ = _
    rw [← dir,fr,Tile.Construction.Head.EvenCbpRegistration.frame_nbr]
  rcases hrecv with ⟨first,rfl⟩ | ⟨v,hv,htile⟩
  · have head := Elbow.head root.side tr.row.b tr.row.bp
    rw [first] at hx
    rw [List.head?_eq_getElem?] at head
    have xhead : x = (pos (-1) 1 1,D.luKind,Mode.plain) := by
      exact (Option.some.inj (head.symm.trans hx)).symm
    have prod : nbr x.1 zm = pos (-1) 1 0 := by
      rw [xhead]
      change nbr (pos (-1) 1 1) zm = pos (-1) 1 0
      decide
    exact (Tile.Construction.Head.EvenCbpRegistration.producer_occupied T c hc p hp d registered
        root ph col tr piece free
      (by simpa only [prod,odd] using native)).elim
  · have cert := Elbow.actual_numeric_route root ph col tr odd
    have hi : d.index.val+1 < (route D tr.row final).length := by
      change d.index.val < (D.slots tr.row.b tr.row.bp).length at bound
      simp only [route,station,List.length_append,List.length_map,List.length_singleton]
      omega
    obtain ⟨out,step⟩ := Tile.Construction.Head.EvenCbpRegistration.route_at (route D tr.row final)
        _ cert d.index.val hi
    have cur : (route D tr.row final)[d.index.val]'(by omega) = (x.1,D.tile x.2.1 tr.row) := by
      have opt : (route D tr.row final)[d.index.val]? = some (x.1,D.tile x.2.1 tr.row) := by
        unfold route
        rw [List.getElem?_append_left (by simpa only [station,List.length_map] using bound)]
        simp only [station,List.getElem?_map]
        have hx' : (D.slots tr.row.b tr.row.bp)[d.index.val]? = some x := hx
        rw [hx']
        rfl
      rw [List.getElem?_eq_getElem (by omega)] at opt
      exact Option.some.inj opt
    rw [cur] at step
    have incoming : v ∈ indexedIncoming (Elbow.numeric_system root.side)
        (selIndex (Elbow.numeric_system root.side)) (D.tile x.2.1 tr.row) e := by
      rw [(exactAt_selIndex (Elbow.numeric_system root.side) rfl _ e)]
      exact hv
    have forced : e = out := by
      by_contra notOut
      rcases step.other e notOut with occupied | empty
      · apply occupied_excluded T c hc p hp d registered root ph col tr piece free
          (nbr x.1 e) ?_ (by simpa only [odd] using native)
        change _ ∈ (occList tr.row.b final).toFinset ∪
          (((station D tr.row ++ [D.exitMove final (pos 31 1 0) tr.row]).take d.index.val).map
              Prod.fst).toFinset at occupied
        rw [List.take_append_of_le_length (by simpa only [station,List.length_map] using
                                                Nat.le_of_lt bound)] at occupied
        simpa only [odd,Elbow.odd_data] using occupied
      · rw [empty] at incoming
        exact Finset.notMem_empty _ incoming
    subst e
    have target : v = ((route D tr.row final)[d.index.val+1]'hi).2 := by
      rw [step.receivers,Entry.tiles] at incoming
      exact Finset.mem_singleton.mp incoming
    refine ⟨out,?_,?_,?_,dir.symm⟩
    · simpa only [physicalMove,Prod.fst,step.position] using native
    · rw [htile,target]
    · rw [hlocal]
      have h := congrArg (Position.translate O) step.position
      simpa [nbr,Position.translate,add_assoc,add_left_comm,add_comm] using h

/-- Internal source assembly: the numerical contact result is consumed by
all original serial, next-column and reset constructors. The raw endpoint
will discharge this exact tuple from its actual birth contact. -/
private theorem node_of_next (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (odd : root.phaseParity ph.val = true)
    (nextStep : let D := (Tile.Construction.Family.Select.oddData root.side).elbow
    let final := decide (col.val+1 = (root.phaseWord ph.val).bits.length)
    ∃ out : Direction 3,
      let i := d.index.val
      let next := (route D tr.row final)[i+1]'(by
        have len : d.source.moves.length =
            ((Tile.Construction.Family.Select.oddData root.side).elbow.slots tr.row.b
                tr.row.bp).length := by
          rw [piece]
          simp only [SourcePiece.moves,List.length_map,odd,Elbow.odd_data]
        have hi : d.index.val < ((Tile.Construction.Family.Select.oddData root.side).elbow.slots
            tr.row.b tr.row.bp).length :=
          lt_of_lt_of_eq d.index.isLt len
        simpa only [D,i,route,station,List.length_append,List.length_map,List.length_singleton]
          using Nat.add_lt_add_right hi 1)
      (history.placement c).position = (physicalMove root.side (root.phaseFrame ph.val)
        (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val) next).1 ∧
      (history.placement c).tile = renderSelect root.side true next.2 ∧
      nbr d.localMove.1 out = Position.translate
        (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val) next.1 ∧
      (raw.parent c).direction.opposite = d.frame.direction out) :
    ∃ a : Occurrence, SourceSuccessor d a ∧ a.ref = .birth (history.rank c) ∧
      a.parent = d.ref ∧ (AuthSource.dispatch a : AuthSource code hcode hseed).ChoiceBound history
          c ∧
      (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) := by
  let D := (Tile.Construction.Family.Select.oddData root.side).elbow
  let F := root.phaseFrame ph.val
  let O := cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val
  let final := decide (col.val+1 = (root.phaseWord ph.val).bits.length)
  have fr : d.frame = F := by simp only [Occurrence.frame,piece,SourcePiece.frame]; rfl
  have before : (AuthSource.dispatch d : AuthSource code hcode hseed).ChoiceBound history p := by
    simpa only [hs] using (prevOf T c hc p hp).choice_bound
  obtain ⟨out,hpos,htile,hadj,hdir⟩ := nextStep
  obtain ⟨_,_,originalBond,_⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp
      hpar
  rw [hs] at originalBond
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile _ _
      at originalBond
  rw [hdir] at originalBond
  have bound : d.index.val < (station D tr.row).length := by
    have h := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,odd,Elbow.odd_data,station,List.length_map]
        using h
  by_cases next : d.index.val+1 < d.source.moves.length
  · obtain ⟨a,href,hparent,same,index,chstep⟩ := serial_child d (.birth (history.rank c)) next (by
      intro hit
      simp only [piece,SourcePiece.choiceReached] at hit
      change (((cbpData root.side (root.phaseParity ph.val)).slots tr.row.b tr.row.bp).take
        (d.index.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice = true at hit
      change (d.source.choiceReached (d.index.val+1)) = true
      simp only [piece,SourcePiece.choiceReached]
      exact take_choice_mono _ _ _ (by omega) hit)
    have aview := view_at a root ph col tr (same.trans piece) odd
    have hnext : d.index.val+1 < (station D tr.row).length := by
      simpa only [piece,SourcePiece.moves,List.length_map,odd,Elbow.odd_data,station,
          List.length_map] using next
    have eqNext : (route D tr.row final)[d.index.val+1]'(by simp only
                                                                [route,List.length_append,
                                                                List.length_singleton]; omega) =
        (station D tr.row)[d.index.val+1]'hnext := List.getElem_append_left hnext
    rw [eqNext] at hpos htile hadj
    have av : (a.position,a.tile) = physicalMove root.side F O
        ((station D tr.row)[d.index.val+1]'hnext) := by simpa only [index] using aview
    have node : (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) :=
      av.trans (Prod.ext hpos.symm htile.symm)
    have localA : a.localMove.1 = Position.translate O
        ((station D tr.row)[d.index.val+1]'hnext).1 := by
      simp only [Occurrence.localMove,same,piece,SourcePiece.moves,odd,Elbow.odd_data,index,
        station,List.getElem_map]
      rfl
    have pred : a.predecessorLocal = d.localMove.1 := by
      simp only [Occurrence.predecessorLocal,index,show d.index.val+1 ≠ 0 from by omega,
        same,Nat.add_sub_cancel,Occurrence.localMove]
      rfl
    have succ := successor_of_node d a (.serial d a same.symm index chstep) hparent
      (by simp only [Occurrence.frame,same]) pred out (localA ▸ hadj)
      (by
        have tileNode : a.tile = (history.placement c).tile := congrArg Prod.snd node
        rw [tileNode]
        exact originalBond)
    exact ⟨a,succ,href,hparent,serial_bound d a root ph col tr piece same index chstep c p hp
      href before node,node⟩
  · have last : d.index.val+1 = d.source.moves.length := by have := d.index.isLt; omega
    have lastS : d.index.val+1 = (station D tr.row).length := by
      simpa only [piece,SourcePiece.moves,List.length_map,odd,Elbow.odd_data,station,
          List.length_map] using last
    have exitNext : (route D tr.row final)[d.index.val+1]'(by simp only
                                                                [route,List.length_append,
                                                                List.length_singleton]; omega) =
        D.exitMove final (pos 31 1 0) tr.row := by
      simp only [route,lastS,List.getElem_append_right (Nat.le_refl _),Nat.sub_self,
          List.getElem_cons_zero]
    rw [exitNext] at hpos htile hadj
    have fork := station_last_position d root ph col tr piece last
    rw [odd] at fork
    by_cases colLast : col.val+1 = (root.phaseWord ph.val).bits.length
    · have fin : final = true := by simp only [final,colLast,decide_true]
      rw [fin] at hpos htile hadj
      let ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
          (root.phaseStart ph.val) :=
        ⟨col,colLast,tr,root.phaseKey ph.val,last_live root ph col tr colLast⟩
      have choice : d.choice.isSome = true := Tile.Construction.Tower.ChoiceCut.dispatch_last_choice
          d root ph col tr piece last
      let a : Occurrence := ⟨.birth (history.rank c),d.ref,.cbpExtra root ph ex rfl,
        ⟨0,by simp only [SourcePiece.moves,CbpExit.extraMoves,List.length_singleton]; omega⟩,
        d.choice,choice⟩
      have aframe : a.frame = F := rfl
      have alocal : a.localMove = (Position.translate O (D.exitMove true (pos 31 1 0) tr.row).1,
          renderSelect root.side true (D.exitMove true (pos 31 1 0) tr.row).2) := by
        simp only [a,Occurrence.localMove,SourcePiece.moves,CbpExit.extraMoves,
            List.getElem_cons_zero,
          ex,odd,Elbow.odd_data,Data.exitMove,ite_true]
        have cell : nbr (pos 31 1 0) yp = Tile.Checker.TreeStock.pos 31 2 0 := by decide
        rw [cell]
        rfl
      have node : (a.position,a.tile) = ((history.placement c).position,
          (history.placement c).tile) := by
        apply Prod.ext
        · change a.frame.place a.localMove.1 = _
          rw [aframe,alocal]
          exact hpos.symm
        · change a.localMove.2 = _
          rw [alocal]
          exact htile.symm
      have pred : a.predecessorLocal = d.localMove.1 := by
        rw [fork]
        simp only [a,Occurrence.predecessorLocal,dif_pos rfl,SourcePiece.producer,ex,odd]
        rfl
      have graph : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceGraph d a :=
        .join d a (by rw [piece]; exact .cbpReset root ph ex rfl) last rfl (by
          simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.JoinChoice,piece,a])
      have succ := successor_of_node d a graph rfl (aframe.trans fr.symm) pred out
        (by rw [alocal]; exact hadj) (by
        have tileNode : a.tile = (history.placement c).tile := congrArg Prod.snd node
        rw [tileNode]
        exact originalBond)
      exact ⟨a,succ,rfl,rfl,inherited_bound d a root ph ex rfl piece rfl rfl c p hp rfl before,node⟩
    · have nextCol : col.val+1 < (root.phaseWord ph.val).bits.length := by have := col.isLt; omega
      let col' : Fin (root.phaseWord ph.val).bits.length := ⟨col.val+1,nextCol⟩
      let tr' := Tile.Construction.Transport.TrunkTraces.phaseTrace root ph col'
      have control : tr'.state = tr.row.t := by
        rw [Tile.Construction.Align.PaceDeterminism.column_row root ph col tr]
        exact (Tile.Construction.Transport.TrunkTraces.phaseTrace_succ root ph col col' rfl).1
      have written : tr'.writtenPrefix = tr.writtenPrefix ++ [tr.row.bp] := by
        rw [phase_prefix root ph col tr,Tile.Construction.Align.PaceDeterminism.column_row root ph
            col tr]
        exact (Tile.Construction.Transport.TrunkTraces.phaseTrace_succ root ph col col' rfl).2
      let a : Occurrence := ⟨.birth (history.rank c),d.ref,.cbpStation root ph col' tr',
        ⟨0,by
          have hh := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good root.side
              (root.phaseParity ph.val)).head tr'.row.b tr'.row.bp
          obtain ⟨x,hx,_,_⟩ := hh
          have : 0 < ((cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b
              tr'.row.bp).length :=
            List.length_pos_of_mem (List.mem_of_mem_head? hx)
          simpa only [SourcePiece.moves,List.length_map] using this⟩,
        none,by
          change false = (((cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b
              tr'.row.bp).take 1).any _
          have hh : ((cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b
              tr'.row.bp).head? =
              some (pos (-1) 1 1,(cbpData root.side (root.phaseParity ph.val)).luKind,
                  Mode.plain) := by
            simpa only [odd,Elbow.odd_data] using (Elbow.head root.side tr'.row.b tr'.row.bp)
          cases hx : (cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b tr'.row.bp with
          | nil => simp [hx] at hh
          | cons x xs =>
            simp only [hx,List.head?_cons,Option.some.injEq] at hh
            rw [hh]
            rfl⟩
      have fin : final = false := by simp only [final,colLast,decide_false]
      rw [fin] at hpos htile hadj
      have aframe : a.frame = F := rfl
      have headAt := Elbow.head root.side tr'.row.b tr'.row.bp
      rw [List.head?_eq_getElem?] at headAt
      have alocal : a.localMove = (Position.translate
          (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col'.val)
              (pos (-1) 1 1),
          renderSelect root.side true (D.luTile tr.row.t)) := by
        have tstate : tr'.row.s = tr.row.t := tr'.source_eq.trans control
        simp only [a,Occurrence.localMove,SourcePiece.moves,odd,Elbow.odd_data,List.getElem_map]
        have hx : (D.slots tr'.row.b tr'.row.bp)[0]'(by
            have := a.index.isLt
            simpa only [a,SourcePiece.moves,List.length_map,odd,Elbow.odd_data] using this) =
            (pos (-1) 1 1,D.luKind,Mode.plain) := by
          exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans headAt)
        rw [hx]
        rw [Elbow.tile_lu root.side tr'.row,tstate]
        rfl
      have launchPos : Position.translate
          (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col'.val)
              (pos (-1) 1 1) =
          Position.translate O (D.exitMove false (pos 31 1 0) tr.row).1 := by
        have cell : (D.exitMove false (pos 31 1 0) tr.row).1 = pos 31 1 1 := by
          change nbr (pos 31 1 0) zp = pos 31 1 1
          decide
        rw [cell]
        dsimp only [O]
        rw [Tile.Construction.Tower.PredCell.cbpStationOrigin_val root.side true _ col'.val
            col'.isLt,
          Tile.Construction.Tower.PredCell.cbpStationOrigin_val root.side true _ col.val col.isLt]
        funext axis
        fin_cases axis <;> simp [col',Position.translate,pos,Tile.Checker.TreeStock.pos] <;> omega
      have localPos : a.localMove.1 = Position.translate O
          (D.exitMove false (pos 31 1 0) tr.row).1 := by
        rw [alocal,launchPos]
      have node : (a.position,a.tile) = ((history.placement c).position,
          (history.placement c).tile) := by
        apply Prod.ext
        · change a.frame.place a.localMove.1 = _
          rw [aframe,localPos]
          exact hpos.symm
        · change a.localMove.2 = _
          rw [alocal]
          exact htile.symm
      have pred : a.predecessorLocal = d.localMove.1 := by
        rw [fork]
        simp only [a,Occurrence.predecessorLocal,dif_pos rfl,SourcePiece.producer,odd]
        exact (Tile.Construction.Tower.PredCell.cbp_next_column_cell root.side true _ col.val
            nextCol).symm
      have graph : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceGraph d a :=
        .join d a (by rw [piece]; exact .cbpNext root ph col col' tr tr' rfl control written) last
            rfl (by simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.JoinChoice,
            piece,a])
      have succ := successor_of_node d a graph rfl (aframe.trans fr.symm) pred out
        (localPos ▸ hadj) (by
        have tileNode : a.tile = (history.placement c).tile := congrArg Prod.snd node
        rw [tileNode]
        exact originalBond)
      exact ⟨a,succ,rfl,rfl,dispatch_none_bound a c rfl rfl,node⟩



/-- The complete original odd source and choice successor. -/
theorem odd_cbp_station_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (odd : root.phaseParity ph.val = true) :
    ∃ a : Occurrence, SourceSuccessor d a ∧ a.ref = .birth (history.rank c) ∧
      a.parent = d.ref ∧ (AuthSource.dispatch a : AuthSource code hcode hseed).ChoiceBound history
          c ∧
      (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) := by
  exact node_of_next T c hc p hp hpar d hs root ph col tr piece odd
    (actual_next T c hc p hp hpar d hs root ph col tr piece odd)

theorem raw_odd_cbp_station_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (odd : root.phaseParity ph.val = true) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨a,succ,href,parent,bound,node⟩ :=
    odd_cbp_station_node T c hc p hp hpar d hs root ph col tr piece odd
  have before := (prevOf T c hc p hp).choice_bound
  rw [hs] at before
  refine admit_birth raw c p hp (prevOf T c hc) hpar (.dispatch a) node bound trivial ?_ ?_ ?_
  · change a.parent = .birth (history.rank p)
    exact parent.trans before.1
  · rw [hs]
    exact AuthSourceEdge.dispatch d a succ
  · intro d' eq
    cases eq
    exact Tile.Construction.Tower.BirthStep.dispatch_root T hc p hp d a hs succ


/-- Complete original dispatch CBP station admission, with parity split internally. -/
theorem raw_cbp_station_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) :
    Admitted raw c (prevOf T c hc) := by
  cases parity : root.phaseParity ph.val with
  | false => exact Tile.Construction.Head.EvenCbpRegistration.raw_even_cbp_station_admitted raw T c
              hc p hp hpar d hs root ph col tr piece parity
  | true => exact raw_odd_cbp_station_admitted raw T c hc p hp hpar d hs root ph col tr piece parity

end
end Tile.Construction.Odd.CbpRegistration

#check @Tile.Construction.Odd.CbpRegistration.Elbow.actual_slots
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.swapFace_involutive
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.faceFor_opposite
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.TileTransport.unique
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.actual_slots
#check @Tile.Construction.Odd.CbpRegistration.station_view
#check @Tile.Construction.Odd.CbpRegistration.occupied_excluded
#print axioms Tile.Construction.Odd.CbpRegistration.station_view
#print axioms Tile.Construction.Odd.CbpRegistration.occupied_excluded

#check @Tile.Construction.Odd.CbpRegistration.Elbow.removed_neighbours
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.removed_neighbours

#check @Tile.Construction.Odd.CbpRegistration.Elbow.moved_kind_at_store
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.moved_kind_at_store

#check @Tile.Construction.Odd.CbpRegistration.Elbow.actual_store_transport
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.actual_store_transport

#check @Tile.Construction.Odd.CbpRegistration.Elbow.stock_preimage
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.stock_preimage

#check @Tile.Construction.Odd.CbpRegistration.Elbow.stock_image
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.stock_image

#check @Tile.Construction.Odd.CbpRegistration.Elbow.singleton_fibre
#check @Tile.Construction.Odd.CbpRegistration.Elbow.empty_fibre
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.singleton_fibre
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.empty_fibre

#check @Tile.Construction.Odd.CbpRegistration.Elbow.old_numeric_route
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.old_numeric_route
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.numeric_system

#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.cellMap_injective
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.replacement_absent
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.replacement_absent_cut

#check @Tile.Construction.Odd.CbpRegistration.Elbow.neighbour_transport
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.neighbour_transport

#check @Tile.Construction.Odd.CbpRegistration.Elbow.step_transport
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.step_transport

#check @Tile.Construction.Odd.CbpRegistration.Elbow.route_transport
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.route_transport

#check @Tile.Construction.Odd.CbpRegistration.Elbow.map_station
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.map_station

#check @Tile.Construction.Odd.CbpRegistration.Elbow.numeric_route
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.numeric_route

#check @Tile.Construction.Odd.CbpRegistration.Elbow.actual_numeric_route
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.actual_numeric_route

#check @Tile.Construction.Odd.CbpRegistration.node_of_next
#print axioms Tile.Construction.Odd.CbpRegistration.node_of_next

#check @Tile.Construction.Odd.CbpRegistration.Elbow.map_station
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.map_station

#check @Tile.Construction.Odd.CbpRegistration.Elbow.cellMap_injective
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.cellMap_injective

#check @Tile.Construction.Odd.CbpRegistration.Elbow.replacement_absent
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.replacement_absent

#check @Tile.Construction.Odd.CbpRegistration.Elbow.extras_transport
#print axioms Tile.Construction.Odd.CbpRegistration.Elbow.extras_transport

#check @Tile.Construction.Odd.CbpRegistration.contact_numeric
#print axioms Tile.Construction.Odd.CbpRegistration.contact_numeric

#check @Tile.Construction.Odd.CbpRegistration.actual_next
#print axioms Tile.Construction.Odd.CbpRegistration.actual_next

#check @Tile.Construction.Odd.CbpRegistration.odd_cbp_station_node
#print axioms Tile.Construction.Odd.CbpRegistration.odd_cbp_station_node

#check @Tile.Construction.Odd.CbpRegistration.raw_odd_cbp_station_admitted
#print axioms Tile.Construction.Odd.CbpRegistration.raw_odd_cbp_station_admitted

#check @Tile.Construction.Odd.CbpRegistration.raw_cbp_station_admitted
#print axioms Tile.Construction.Odd.CbpRegistration.raw_cbp_station_admitted
