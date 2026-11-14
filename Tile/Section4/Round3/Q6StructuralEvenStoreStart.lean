/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.Q6StructuralEvenReaderGeometry

/-! # Original even branch-low to store-start receiver

The SA source fields recover the complete store-start tile from an arbitrary
receiver in the whole original even-station family. Source positions identify
it with occurrence 8 and establish StepOK at occurrence 7, retaining the
native initial reader, tail wrappers and actual String detour. This does not
claim the remaining store edges, terminal fork or whole-Q6E orientation.
Adapted from the source-grounded the source analysis candidate at 18a155deec3b54a7ca57d218d6888c8d2b999908.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralEvenStoreStart

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralStation
  (wrapNative storeSite nativeStoreTile nativeReturnTile nativeLoTile
   firstGuideTile patchedGuidePiece forkTile)
open Q6StructuralGuide (guideTile guidePiece)
open Q6StructuralEvenStation
  (reader native evenSpell spellTile family doubleTile doublePiece detour detourTile
   detourPiece backwriteIn backwriteResume backwriteEdge)
open Q6StructuralEvenRoute
open Q6StructuralSpelling (labelSpell)

/-- Current-state/read-bit projection of SA through its actual tail wrapper. -/
def saKey : Label → Option (State × Bool)
  | .north (.sa _ s b) => some (s,b)
  | .downDown l => saKey l
  | _ => none

def NoSA (t : PhysicalTile 3 Label) : Prop := ∀ e, (t e).bind saKey = none

def startPort (s : State) (b : Bool) : Label :=
  if hasTail s then .downDown (.north (.sa false s b)) else .north (.sa false s b)

theorem startPort_key (s : State) (b : Bool) : saKey (startPort s b) = some (s,b) := by
  unfold startPort
  split_ifs <;> rfl

theorem startPort_spell (s : State) (b : Bool) :
    evenSpell (startPort s b) = labelSpell (startPort s b) := by
  unfold startPort
  split_ifs <;> rfl

theorem noSA_contra {t : PhysicalTile 3 Label} {e : Direction 3}
    (s : State) (b : Bool) (hn : (t e).bind saKey = none)
    (hf : t e = some (startPort s b)) : False := by
  rw [hf, Option.bind_some, startPort_key] at hn
  cases hn

theorem wrap_key (s : State) (t : PhysicalTile 3 Label) (e : Direction 3) :
    (wrapNative s t e).bind saKey = (t e).bind saKey := by
  unfold wrapNative
  split_ifs
  · cases h : t e <;> simp [h,saKey]
  · rfl

theorem wrap_noSA (s : State) (t : PhysicalTile 3 Label) (h : NoSA t) :
    NoSA (wrapNative s t) := by
  intro e
  rw [wrap_key]
  exact h e

theorem reader_xp_noSA (s : State) (b : Bool) (r : Role) :
    (reader s b r xp).bind saKey = none := by
  cases r <;> cases b <;> by_cases hh : s = .head <;>
    by_cases ht : hasTail s = true <;>
    simp_all [Q6StructuralEvenStation.reader,readerTile,rawTile,saKey,hh,ht,
      xp,xm,yp,ym,zp,zm]

theorem return_noSA (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    NoSA (shiftedReturnTile false s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturn_noSA (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoSA t) :
    NoSA (nativeReturnTile false s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noSA s t h e

theorem shiftedReturn_noSA (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece false s b) :
    NoSA (nativeReturnTile false s b q t) := by
  apply nativeReturn_noSA
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact return_noSA s b i
    · intro e
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact return_noSA s b i

theorem nativeLo_noSA (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoSA t) :
    NoSA (nativeLoTile false s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noSA s t h e

theorem shiftedLo_noSA (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedLoTail false s b) :
    NoSA (nativeLoTile false s b q t) := by
  apply nativeLo_noSA
  simp only [shiftedLoTail, Bool.false_eq_true, if_false, evenLoTail,
    List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    intro e <;> simp only [tile2] <;> split_ifs <;> rfl

theorem double_noSA (s : State) (b : Bool) (i : Fin 28) : NoSA (doubleTile s b i) := by
  intro e
  unfold Q6StructuralEvenStation.doubleTile
  split_ifs <;> rfl

theorem marker_noSA (s : State) (i : Fin 90) :
    NoSA (Q6StructuralTail.markerTile false s i) := by
  intro e
  unfold Q6StructuralTail.markerTile Q6StructuralTail.markerIncoming
    Q6StructuralTail.markerOutgoing
  split_ifs <;> rfl

theorem marker_source_noSA (s : State) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Q6StructuralTail.markerPiece false s) : NoSA t := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  have ht := congrArg Prod.snd he
  dsimp only at ht
  rw [← ht]
  exact marker_noSA s i

theorem guide_noSA (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoSA (firstGuideTile false s b q (guideTile false (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem guide_source_noSA (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ patchedGuidePiece false s b) : NoSA t := by
  obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
  obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
  cases he0
  cases he
  exact guide_noSA s b _ i

theorem fork_noSA (s : State) (b : Bool) : NoSA (forkTile false s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

def StoreOccurrence (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) : Prop :=
  ∃ a ∈ shiftedStorePiece false s b,
    (a.1,nativeStoreTile false s b a.1 a.2) = (q,t)

/-- Only the actual store summand can have SA on xp. -/
theorem native_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ native s b) :
    StoreOccurrence s b q t ∨ (t xp).bind saKey = none := by
  simp only [Q6StructuralEvenStation.native,List.mem_append,or_assoc] at h
  rcases h with hr | hs | hd | ht | hl
  · right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    have he' := congrArg Prod.snd he
    dsimp only at he'
    rw [← he']
    exact reader_xp_noSA s b r
  · exact Or.inl (List.mem_map.mp hs)
  · right
    split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      have he' := congrArg Prod.snd he
      dsimp only at he'
      rw [← he']
      exact double_noSA s b i xp
    · simp at hd
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    exact shiftedReturn_noSA s b q0 t0 hm xp
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hl
    cases he
    exact shiftedLo_noSA s b q0 t0 hm xp

def rawFront (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 Label) :=
  [(pos 0 (sourceStartY b) 0,startTile false s b),
   (pos 0 (sourceStartY b) 1,bridgeStartTile false s b),
   (pos 0 (sourceStartY b) 2,northCornerTile false s b)]

def rawRun (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange (northRunCount b (step s b).1)).map fun i =>
    (pos 0 (sourceStartY b + 1 + (i.val : Int)) 2,northRunTile false s b i)

theorem rawStore_eq (s : State) (b : Bool) :
    rawStorePiece false s b = rawFront s b ++ rawRun s b ++ evenTerminal false s b := by
  simp [rawStorePiece,rawFront,rawRun,storeX,List.append_assoc]

theorem raw_sa_inverse (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece false s' b')
    (hk : (t xp).bind saKey = some (s,b)) :
    s'=s ∧ b'=b ∧ q=pos 0 (sourceStartY b) 0 ∧ t=startTile false s b := by
  rw [rawStore_eq] at hr
  simp only [List.mem_append,or_assoc] at hr
  rcases hr with hf | hn | ht
  · simp only [rawFront,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hf
    rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change some (s',b') = some (s,b) at hk
      have hs := congrArg Prod.fst (Option.some.inj hk)
      have hb := congrArg Prod.snd (Option.some.inj hk)
      dsimp only at hs hb
      subst s'; subst b'
      exact ⟨rfl,rfl,rfl,rfl⟩
    · simp [bridgeStartTile,tile2,saKey,xp,zm,zp] at hk
    · simp [northCornerTile,tile2,saKey,xp,zm,yp] at hk
  · obtain ⟨i,hi,he⟩ := List.mem_map.mp hn
    have he' := congrArg Prod.snd he
    dsimp only at he'
    rw [← he'] at hk
    simp [northRunTile,tile2,saKey,xp,ym,yp] at hk
  · simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ht
    rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [tile2,saKey,xp,xm,ym,yp,zm,zp] at hk

def startCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  let raw := (pos 0 (sourceStartY b) 0,startTile false s b)
  let q := northShift (sourceStoreY (step s b).1) raw.1
  (q,nativeStoreTile false s b q (shiftedStoreTile false s b raw.1 raw.2))

theorem native_xp_key (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (v : State × Bool)
    (h : (nativeStoreTile false s b q t xp).bind saKey = some v) :
    (t xp).bind saKey = some v := by
  unfold nativeStoreTile at h
  split_ifs at h <;> first
    | (solve | simpa only [wrap_key] using h)
    | (solve | simp [saKey] at h)

theorem shifted_xp (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label) :
    shiftedStoreTile false s b q t xp = t xp := by
  simp [shiftedStoreTile,xp,yp,ym]

theorem normal_start_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece false s' b')
    (hk : (t xp).bind saKey = some (s,b)) :
    nativeStoreTile false s' b' (northShift (sourceStoreY (step s' b').1) q)
      (shiftedStoreTile false s' b' q t) = (startCell s b).2 := by
  obtain ⟨hs,hb,hq,ht⟩ := raw_sa_inverse s s' b b' q t hr hk
  subst s'; subst b'; subst q; subst t
  rfl

theorem store_start_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : StoreOccurrence s' b' q t)
    (hf : t xp = some (startPort s b)) : t = (startCell s b).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind saKey) hf
  simp only [Option.bind_some,startPort_key] at hk
  have hk1 := native_xp_key s' b' q1 t1 (s,b) hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      simp [storeBridge,tile2,xp,ym,yp] at hk1
    · cases hmap
      rw [shifted_xp] at hk1
      exact normal_start_unique s s' b b' q0 t0 hraw hk1
  · cases hmap
    rw [shifted_xp] at hk1
    exact normal_start_unique s s' b b' q0 t0 hraw hk1

/-- Actual even detour-edge grammar, at an arbitrary Nat index. -/
def evenEdgeChars (n : Nat) : List Char :=
  chars% "c43-r1-edge[Q6SER,backwrite,e," ++
    OwnedSpellInjChars.natChars n ++ chars% "]"

theorem evenEdge_spell (n : Nat) : backwriteEdge n = String.ofList (evenEdgeChars n) := by
  change "c43-r1-edge[Q6SER,backwrite,e," ++ toString n ++ "]" =
    String.ofList (chars% "c43-r1-edge[Q6SER,backwrite,e," ++
      OwnedSpellInjChars.natChars n ++ chars% "]")
  rewrite [String.ofList_append,String.ofList_append,OwnedSpellInjChars.toString_eq]
  kernel_rfl

theorem evenEdge_key (n : Nat) : OwnedSpellInj.labelKey (evenEdgeChars n) = 11 := by
  rfl

theorem sa_ne_evenEdge (s : State) (b : Bool) (n : Nat) :
    labelSpell (startPort s b) ≠ backwriteEdge n := by
  intro he
  rw [evenEdge_spell] at he
  have hc := congrArg String.toList he
  rw [OwnedSpellInjChars.labelSpell_eq,String.toList_ofList,String.toList_ofList] at hc
  have hk := congrArg OwnedSpellInj.labelKey hc
  rw [OwnedSpellInj.labelKey_eq,evenEdge_key] at hk
  cases ht : hasTail s <;> simp [startPort,ht,OwnedSpellInj.labelIdx] at hk

theorem detour_noSA (s : State) (b : Bool) (i : Fin detour.length) (e : Direction 3) :
    detourTile i e ≠ some (evenSpell (startPort s b)) := by
  intro hf
  have h := detour_face i e (evenSpell (startPort s b)) hf
  rw [startPort_spell] at h
  rcases h with h | h | ⟨n,h⟩
  · exact labelSpell_ne_backwriteIn _ h
  · exact labelSpell_ne_backwriteResume _ h
  · exact sa_ne_evenEdge s b n h

/-- Inverse over the entire original source list, including detour and fork. -/
theorem station_start_unique (s s' : State) (b b' : Bool)
    (m : PhysicalMove 3 String)
    (hm : m ∈ Q6StructuralEvenStation.stationPiece s' b')
    (hf : m.2 xp = some (evenSpell (startPort s b))) :
    m.2 = spellTile (startCell s b).2 := by
  simp only [Q6StructuralEvenStation.stationPiece,List.mem_append,or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    have ht := (spell_face_iff t xp (startPort s b)).mp hf
    rcases List.mem_append.mp hm with hn | hm
    · rcases native_cases s' b' q t hn with hs | hnone
      · exact congrArg spellTile (store_start_unique s s' b b' q t hs ht)
      · exact (noSA_contra s b hnone ht).elim
    · split_ifs at hm
      · exact (noSA_contra s b (marker_source_noSA (step s' b').2 q t hm xp) ht).elim
      · simp at hm
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact (detour_noSA s b i xp hf).elim
    · simp at hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    have ht := (spell_face_iff t xp (startPort s b)).mp hf
    rcases List.mem_append.mp hm with hg | hf0
    · exact (noSA_contra s b (guide_source_noSA s' b' q t hg xp) ht).elim
    · have he := congrArg Prod.snd (List.mem_singleton.mp hf0)
      dsimp only at he
      rw [he] at ht
      exact (noSA_contra s b (fork_noSA s' b' xp) ht).elim

theorem family_start_unique (s : State) (b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ family.stock) (hf : t xp = some (evenSpell (startPort s b))) :
    t = spellTile (startCell s b).2 := by
  obtain ⟨s',b',j,hj,rfl⟩ := (mem_family_iff t).mp ht
  exact station_start_unique s s' b b' _ (List.getElem_mem hj) hf

theorem start_below (b w : Bool) : sourceStartY b < sourceStoreY w := by
  cases b <;> cases w <;> decide

theorem start_ne_shift_site (b : Bool) (z : Int) :
    pos 0 (sourceStartY b) 0 ≠ pos (storeX false) z 2 := by
  intro h
  have hz := congrArg (fun q : Position 3 => q 2) h
  change (0 : Int) = 2 at hz
  omega

theorem startCell_faces (s : State) (b : Bool) :
    (startCell s b).2 = wrapNative s (startTile false s b) := by
  have hs : shiftedStoreTile false s b (pos 0 (sourceStartY b) 0)
      (startTile false s b) = startTile false s b := by
    ext e
    simp [shiftedStoreTile, start_ne_shift_site]
  have hn : northShift (sourceStoreY (step s b).1)
      (pos 0 (sourceStartY b) 0) ≠ storeSite s b := by
    intro h
    have hx := congrArg (fun q : Position 3 => q 0) h
    change (0 : Int) = 2 at hx
    omega
  change nativeStoreTile false s b
    (northShift (sourceStoreY (step s b).1) (pos 0 (sourceStartY b) 0))
    (shiftedStoreTile false s b (pos 0 (sourceStartY b) 0)
      (startTile false s b)) = _
  rw [hs]
  ext e
  simp [nativeStoreTile, hn]

theorem startCell_position (s : State) (b : Bool) :
    (startCell s b).1 = pos 0 (sourceStartY b) 0 := by
  change pos 0 (sourceStartY b +
    if sourceStoreY (step s b).1 ≤ sourceStartY b then 1 else 0) 0 = _
  simp only [if_neg (not_le_of_gt (start_below b (step s b).1)), add_zero]

theorem startCell_input (s : State) (b : Bool) :
    (startCell s b).2 xp = some (startPort s b) := by
  rw [startCell_faces]
  cases ht : hasTail s <;>
    simp [wrapNative, startPort, ht, start_to_store]

theorem rawStore_prefix (s : State) (b : Bool) :
    ∃ rest, rawStorePiece false s b =
      (pos 0 (sourceStartY b) 0, startTile false s b) :: rest := by
  refine ⟨[(pos 0 (sourceStartY b) 1, bridgeStartTile false s b),
    (pos 0 (sourceStartY b) 2, northCornerTile false s b)] ++
      rawRun s b ++ evenTerminal false s b, ?_⟩
  exact rawStore_eq s b

theorem store_prefix (s : State) (b : Bool) :
    ∃ rest, seg s b .store =
      ((startCell s b).1, spellTile (startCell s b).2) :: rest := by
  obtain ⟨rawRest, hr⟩ := rawStore_prefix s b
  have shifted_prefix : ∃ rest, shiftedStorePiece false s b =
      (northShift (sourceStoreY (step s b).1) (pos 0 (sourceStartY b) 0),
        shiftedStoreTile false s b (pos 0 (sourceStartY b) 0)
          (startTile false s b)) :: rest := by
    dsimp only [shiftedStorePiece]
    rw [hr, List.flatMap_cons]
    dsimp only
    rw [if_neg (start_ne_shift_site b (sourceStoreY (step s b).1))]
    exact ⟨_, rfl⟩
  obtain ⟨rest, hrest⟩ := shifted_prefix
  refine ⟨spellMoves (rest.map (fun (q, t) =>
    (q, nativeStoreTile false s b q t))), ?_⟩
  simp only [seg, spellMoves, hrest, List.map_cons, startCell]

theorem store_nonempty (s : State) (b : Bool) :
    0 < (seg s b .store).length := by
  obtain ⟨rest, hr⟩ := store_prefix s b
  rw [hr]
  exact Nat.zero_lt_succ _

theorem store_start_index (s : State) (b : Bool) :
    segStart s b .store = 8 := by
  simp [segStart, before, seg, spellMoves, readerRoles]

theorem store_cell (s : State) (b : Bool) :
    cell s b 8 = ((startCell s b).1, spellTile (startCell s b).2) := by
  obtain ⟨rest, hr⟩ := store_prefix s b
  have h := cell_seg s b .store 0 (store_nonempty s b)
  rw [store_start_index, Nat.add_zero] at h
  simpa only [hr, List.getElem_cons_zero] using h

theorem startCell_mem (s : State) (b : Bool) :
    spellTile (startCell s b).2 ∈ family.stock := by
  have hk := segStart_le s b .store 0 (store_nonempty s b)
  rw [store_start_index, Nat.add_zero] at hk
  have hm := cell_mem s b 8 hk
  rw [store_cell] at hm
  exact hm

theorem family_start_iff (s : State) (b : Bool)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock) :
    t xp = some (evenSpell (startPort s b)) ↔
      t = spellTile (startCell s b).2 := by
  constructor
  · exact family_start_unique s b t ht
  · rintro rfl
    exact (spell_face_iff _ _ _).mpr (startCell_input s b)

theorem branchLow_cell (s : State) (b : Bool) :
    cell s b 7 = (readerPos b .branchLow,
      spellTile (reader s b .branchLow)) :=
  Q6StructuralEvenReaderGeometry.reader_next s b .back

theorem branchLow_output (s : State) (b : Bool) :
    reader s b .branchLow xm = some (startPort s b) := by
  cases b <;> cases ht : hasTail s <;>
    simp [Q6StructuralEvenStation.reader, readerTile, rawTile,
      startPort, ht, xm, xp, ym, yp, zm, zp]

theorem branchLow_step (s : State) (b : Bool) :
    nbr (cell s b 7).1 xm = (cell s b 8).1 := by
  rw [branchLow_cell, store_cell, startCell_position]
  change nbr (readerPos b .branchLow) xm = pos 0 (sourceStartY b) 0
  cases b <;> decide

theorem branchLow_outDir (s : State) (b : Bool) :
    outDir s b 7 = xm := outDir_eq (branchLow_step s b)

theorem branchLow_inDir (s : State) (b : Bool) :
    inDir s b 7 = (if b then ym else yp) := by
  change (outDir s b (Q6StructuralReaderSchedule.ordinal .back)).opposite = _
  rw [Q6StructuralEvenReaderGeometry.reader_outDir]
  cases b <;> rfl

theorem branchLow_OutFibre (s : State) (b : Bool) :
    OutFibre s b 7 := by
  unfold OutFibre
  rw [branchLow_outDir, branchLow_cell, store_cell]
  change spellTile (reader s b .branchLow) xm ≠ none ∧
    ∀ x ∈ family.stock,
      (x xp = spellTile (reader s b .branchLow) xm ↔
        x = spellTile (startCell s b).2)
  simp only [spellTile_face, branchLow_output, Option.map_some]
  constructor
  · intro h
    cases h
  · intro x hx
    exact family_start_iff s b x hx

theorem branchLow_Support (s : State) (b : Bool) :
    Support s b 7 := by
  intro d face
  rw [branchLow_cell] at face
  have typed : reader s b .branchLow d ≠ none :=
    (spellTile_blank _ _).not.mp face
  have raw := Q6StructuralEvenReaderGeometry.reader_raw s b .branchLow d typed
  rw [branchLow_inDir, branchLow_outDir]
  by_cases hi : d = (if b then ym else yp)
  · exact Or.inl hi
  by_cases ho : d = xm
  · exact Or.inr (Or.inl ho)
  exfalso
  apply raw
  simp only [rawTile, if_neg hi, if_neg ho]

theorem branchLow_StepOK (s : State) (b : Bool) :
    StepOK s b 7 :=
  ⟨(adjacent_of (branchLow_step s b)).1,
    branchLow_OutFibre s b, branchLow_Support s b⟩

end Tile.Section4.Round3.Q6StructuralEvenStoreStart
#check @Tile.Section4.Round3.Q6StructuralEvenStoreStart.family_start_unique
#print axioms Tile.Section4.Round3.Q6StructuralEvenStoreStart.family_start_unique

#check @Tile.Section4.Round3.Q6StructuralEvenStoreStart.family_start_iff
#print axioms Tile.Section4.Round3.Q6StructuralEvenStoreStart.family_start_iff

#check @Tile.Section4.Round3.Q6StructuralEvenStoreStart.store_cell
#print axioms Tile.Section4.Round3.Q6StructuralEvenStoreStart.store_cell

#check @Tile.Section4.Round3.Q6StructuralEvenStoreStart.branchLow_OutFibre
#print axioms Tile.Section4.Round3.Q6StructuralEvenStoreStart.branchLow_OutFibre

#check @Tile.Section4.Round3.Q6StructuralEvenStoreStart.branchLow_StepOK
#print axioms Tile.Section4.Round3.Q6StructuralEvenStoreStart.branchLow_StepOK

