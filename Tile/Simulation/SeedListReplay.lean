/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.ProgramData
import Tile.ATAM.FiniteRun
import Tile.ATAM.LocalAttachment
import Tile.Simulation.IntPrimrec

/-!
# Replaying temperature-one growth on serialized placement lists

A serialized placement list `L` decodes (`cfg index L`) to a raw assembly of the
fixed platform, exactly as a program seed does.  This module decides, by a
primitive recursive test, whether a further list `h` of placements is a legal
temperature-one growth history from `L`:

* `attachB index L c`: the cell of `c` is vacant in `L`, the id of `c` is a
  platform id, `c` has `d` coordinates, and some neighbour listed in `L` binds
  the tile of `c` with positive strength;
* `valid index L h`: every entry of `h` attaches to the list grown so far.

`run_of_valid` turns a valid history into a genuine `PlacementRun` of any
temperature-one system with the platform's glue and tiles, ending at
`cfg index (L ++ h)`.  `valid_of_run` is the converse: every genuine run from
`cfg index L` is the replay of a valid history whose entries encode the run's
own positions and tiles.  Glue strengths enter only through the finite function
`bondB` on capped ids and directions, whose primitive recursion is
`Primrec.dom_finite`; no table is written.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation
namespace SeedListReplay

open ATAM Geometry

universe v

noncomputable section

/-! ## 1. Directions as data -/

/-- Signs as booleans. -/
def signEquiv : AxisSign ≃ Bool where
  toFun s := match s with
    | .negative => false
    | .positive => true
  invFun b := if b then .positive else .negative
  left_inv s := by cases s <;> rfl
  right_inv b := by cases b <;> rfl

instance : Primcodable AxisSign := Primcodable.ofEquiv _ signEquiv

instance : Finite AxisSign := Finite.of_equiv Bool signEquiv.symm

instance {d : ℕ} : Primcodable (Direction d) :=
  Primcodable.ofEquiv _ Direction.equivProd

/-- All directions, listed. -/
def dirs (d : ℕ) : List (Direction d) :=
  (List.finRange d).flatMap fun a => [⟨a, .negative⟩, ⟨a, .positive⟩]

theorem mem_dirs {d : ℕ} (e : Direction d) : e ∈ dirs d := by
  unfold dirs
  rw [List.mem_flatMap]
  refine ⟨e.axis, List.mem_finRange _, ?_⟩
  cases e with
  | mk a s => cases s <;> simp

/-! ## 2. Positions of codes -/

/-- Two codes denote the same `d`-dimensional cell. -/
def samePos (d : ℕ) (e c : SeedPlacementCode) : Bool :=
  (List.range d).all fun i => e.coords.getD i 0 == c.coords.getD i 0

theorem samePos_iff {d : ℕ} (e c : SeedPlacementCode) :
    samePos d e c = true ↔ e.position d = c.position d := by
  unfold samePos SeedPlacementCode.position
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h
    funext i
    exact h i i.2
  · intro h i hi
    exact congrFun h ⟨i, hi⟩

/-- The first listed code at the cell of `c`. -/
def lookupAt (d : ℕ) (L : List SeedPlacementCode) (c : SeedPlacementCode) :
    Option SeedPlacementCode :=
  L.find? fun e => samePos d e c

theorem find_pos_eq {d : ℕ} (L : List SeedPlacementCode) (c : SeedPlacementCode) :
    (L.find? fun e => decide (e.position d = c.position d)) = lookupAt d L c := by
  unfold lookupAt
  congr 1
  funext e
  rw [Bool.eq_iff_iff, decide_eq_true_iff, samePos_iff]

theorem lookupAt_eq_none_iff {d : ℕ} (L : List SeedPlacementCode) (c : SeedPlacementCode) :
    lookupAt d L c = none ↔ ∀ e ∈ L, e.position d ≠ c.position d := by
  unfold lookupAt
  rw [List.find?_eq_none]
  refine forall_congr' fun e => forall_congr' fun _ => ?_
  rw [samePos_iff]

theorem lookupAt_eq_some {d : ℕ} {L : List SeedPlacementCode} {c u : SeedPlacementCode}
    (h : lookupAt d L c = some u) : u ∈ L ∧ u.position d = c.position d := by
  unfold lookupAt at h
  have hp : samePos d u c = true := List.find?_some (p := fun e => samePos d e c) h
  exact ⟨List.mem_of_find?_eq_some h, (samePos_iff u c).1 hp⟩

/-- The code of a cell. -/
def posCode {d : ℕ} (p : Position d) : List ℤ := List.ofFn p

theorem getD_ofFn {d : ℕ} (f : Fin d → ℤ) (i : Fin d) : (List.ofFn f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  rfl

theorem position_posCode {d : ℕ} (p : Position d) (t : ℕ) :
    (⟨posCode p, t⟩ : SeedPlacementCode).position d = p := by
  funext i
  exact getD_ofFn p i

/-- The neighbouring cell of `c` across direction `e`. -/
def nbCode (d : ℕ) (c : SeedPlacementCode) (e : Direction d) : SeedPlacementCode :=
  ⟨List.ofFn fun i : Fin d => e.step i + c.coords.getD i 0, 0⟩

theorem nbCode_position {d : ℕ} (c : SeedPlacementCode) (e : Direction d) :
    (nbCode d c e).position d = Position.translate e.step (c.position d) := by
  funext i
  exact getD_ofFn _ i

/-! ## 3. Decoded configurations of lists -/

variable {d : ℕ} {Label : Type v} [DecidableEq Label] {platform : TilePlatform d Label}

/-- The raw assembly decoded from a bare placement list. -/
def cfg (index : PlatformTileIndex platform) (L : List SeedPlacementCode) :
    RawAssembly d (GluePort Label) :=
  (⟨0, L, []⟩ : ProgramData).decodeSeed index

theorem cfg_apply (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (p : Position d) :
    cfg index L p = (L.find? fun e => decide (e.position d = p)).map
      fun e => index.decodeTileId e.tileId := by
  unfold cfg ProgramData.decodeSeed
  dsimp only
  split <;> simp_all

theorem cfg_position (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (c : SeedPlacementCode) :
    cfg index L (c.position d) = (lookupAt d L c).map fun e => index.decodeTileId e.tileId := by
  rw [cfg_apply, find_pos_eq]

/-- A program's decoded seed is the decoded configuration of its list. -/
theorem decodeSeed_eq_cfg (index : PlatformTileIndex platform) (program : ProgramData) :
    program.decodeSeed index = cfg index program.seed := rfl

/-- Appending a placement at a vacant cell places its tile there. -/
theorem cfg_append_single (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (c : SeedPlacementCode) (hvac : lookupAt d L c = none) :
    cfg index (L ++ [c]) =
      (cfg index L).place (c.position d) (index.decodeTileId c.tileId) := by
  funext q
  rw [cfg_apply, List.find?_append]
  by_cases hq : q = c.position d
  · subst hq
    rw [Configuration.place_same, find_pos_eq L c, hvac, Option.none_or,
      List.find?_cons_of_pos (by simp)]
    rfl
  · rw [Configuration.place_of_ne _ _ hq, cfg_apply]
    cases hL : L.find? (fun e => decide (e.position d = q)) with
    | some e => rfl
    | none =>
        have hc : decide (c.position d = q) = false := decide_eq_false (Ne.symm hq)
        rw [Option.none_or, List.find?_cons, hc]
        rfl

/-! ## 4. The attachment test -/

/-- Positive bond between two decoded ids across `e`. -/
def bondB (index : PlatformTileIndex platform) (t u : ℕ) (e : Direction d) : Bool :=
  decide (0 < bondStrength platform.glue.interactionLaw
    (index.decodeTileId t) (index.decodeTileId u) e)

/-- One neighbour of `c` across `e` is listed and binds `c`. -/
def nbOK (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (c : SeedPlacementCode) (e : Direction d) : Bool :=
  Option.casesOn (lookupAt d L (nbCode d c e)) false fun u => bondB index c.tileId u.tileId e

/-- **The attachment test.** -/
def attachB (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (c : SeedPlacementCode) : Bool :=
  (lookupAt d L c).isNone && decide (c.tileId < index.tileCount) &&
    decide (c.coords.length = d) && (dirs d).any (nbOK index L c)

/-- **Validity of a growth history.** -/
def valid (index : PlatformTileIndex platform) :
    List SeedPlacementCode → List SeedPlacementCode → Bool
  | _, [] => true
  | L, c :: h => attachB index L c && valid index (L ++ [c]) h

theorem attachB_spec {index : PlatformTileIndex platform} {L : List SeedPlacementCode}
    {c : SeedPlacementCode} (h : attachB index L c = true) :
    lookupAt d L c = none ∧ c.tileId < index.tileCount ∧ c.coords.length = d ∧
      ∃ e, nbOK index L c e = true := by
  unfold attachB at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq,
    List.any_eq_true] at h
  obtain ⟨⟨⟨hvac, hlt⟩, hlen⟩, e, -, he⟩ := h
  exact ⟨hvac, hlt, hlen, e, he⟩

/-! ## 5. Soundness: valid histories are genuine runs -/

/-- The placements read off a history. -/
def placements (S : System d Label) (index : PlatformTileIndex platform)
    (h : List SeedPlacementCode) : List S.Placement :=
  h.map fun c => ⟨c.position d, index.decodeTileId c.tileId⟩

section Run

variable (S : System d Label) (hglue : S.glue = platform.glue)
  (htiles : S.tileSet = platform.tileSet) (htemp : S.temperature = 1)
include hglue htiles htemp

theorem canAttach_of_attachB (index : PlatformTileIndex platform)
    {L : List SeedPlacementCode} {c : SeedPlacementCode} (st : S.State)
    (hst : st.1 = cfg index L) (h : attachB index L c = true) :
    S.CanAttach st (c.position d) (index.decodeTileId c.tileId) := by
  obtain ⟨hvac, hlt, -, e, he⟩ := attachB_spec h
  refine ⟨htiles ▸ index.decodeTileId_mem hlt, ?_⟩
  rw [htemp, hglue, enabledAt_one_iff, hst]
  refine ⟨?_, e, ?_⟩
  · show cfg index L (c.position d) = none
    rw [cfg_position, hvac]
    rfl
  · unfold SupportingSide contribution
    rw [← nbCode_position, cfg_position]
    unfold nbOK at he
    cases hl : lookupAt d L (nbCode d c e) with
    | none =>
        rw [hl] at he
        exact absurd he (by simp)
    | some u =>
        rw [hl] at he
        unfold bondB at he
        exact of_decide_eq_true he

/-- **Soundness.** A valid history replays as a genuine run ending at the decoded
appended list. -/
theorem run_of_valid (index : PlatformTileIndex platform) :
    ∀ (h L : List SeedPlacementCode) (st : S.State), st.1 = cfg index L →
      valid index L h = true →
      ∃ fin : S.State, S.PlacementRun st (placements S index h) fin ∧
        fin.1 = cfg index (L ++ h)
  | [], L, st, hst, _ => ⟨st, System.PlacementRun.nil st, by rw [hst, List.append_nil]⟩
  | c :: h, L, st, hst, hv => by
      simp only [valid, Bool.and_eq_true] at hv
      have hA := canAttach_of_attachB S hglue htiles htemp index st hst hv.1
      have hvac := (attachB_spec hv.1).1
      obtain ⟨fin, hrun, hfin⟩ := run_of_valid index h (L ++ [c])
        (S.attachState st (c.position d) (index.decodeTileId c.tileId) hA)
        (by rw [S.attachState_val, hst, cfg_append_single index L c hvac]) hv.2
      refine ⟨fin, System.PlacementRun.cons hA hrun, ?_⟩
      rw [hfin, List.append_assoc]
      rfl

end Run

/-! ## 6. Completeness: genuine runs are valid histories -/

section Complete

variable (S : System d Label) (hglue : S.glue = platform.glue)
  (htiles : S.tileSet = platform.tileSet) (htemp : S.temperature = 1)
include hglue htiles htemp

omit htiles in
theorem attachB_of_canAttach (index : PlatformTileIndex platform)
    {L : List SeedPlacementCode} (st : S.State) (hst : st.1 = cfg index L)
    {p : Position d} {i : Fin index.tileCount}
    (hA : S.CanAttach st p (index.tileOf i)) :
    attachB index L ⟨posCode p, i.1⟩ = true := by
  obtain ⟨-, hen⟩ := hA
  rw [htemp, hglue, enabledAt_one_iff, hst] at hen
  obtain ⟨hvac, e, he⟩ := hen
  have hpos := position_posCode p i.1
  unfold attachB
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq,
    List.any_eq_true]
  refine ⟨⟨⟨?_, i.2⟩, ?_⟩, e, mem_dirs e, ?_⟩
  · have h0 : cfg index L ((⟨posCode p, i.1⟩ : SeedPlacementCode).position d) = none := by
      rw [hpos]; exact hvac
    rw [cfg_position] at h0
    cases hl : lookupAt d L ⟨posCode p, i.1⟩ with
    | none => rfl
    | some u => rw [hl] at h0; exact absurd h0 (by simp)
  · exact List.length_ofFn
  · unfold SupportingSide contribution at he
    rw [← hpos, ← nbCode_position, cfg_position] at he
    unfold nbOK
    cases hl : lookupAt d L (nbCode d ⟨posCode p, i.1⟩ e) with
    | none =>
        rw [hl] at he
        exact absurd he (by simp)
    | some u =>
        rw [hl] at he
        unfold bondB
        rw [index.decodeTileId_of_lt i.2]
        exact decide_eq_true he

/-- **Completeness.** Every genuine run from `cfg index L` is the replay of a
valid history encoding the run's own cells. -/
theorem valid_of_run (index : PlatformTileIndex platform) :
    ∀ {st fin : S.State} {pls : List S.Placement}, S.PlacementRun st pls fin →
      ∀ L : List SeedPlacementCode, st.1 = cfg index L →
        ∃ h : List SeedPlacementCode, h.length = pls.length ∧ valid index L h = true ∧
          cfg index (L ++ h) = fin.1 ∧
          ∀ c ∈ h, (∃ pl ∈ pls, c.coords = posCode pl.position) ∧
            c.tileId < index.tileCount := by
  intro st fin pls run
  induction run with
  | nil state =>
      intro L hst
      exact ⟨[], rfl, rfl, by rw [List.append_nil, hst], by simp⟩
  | @cons before finish placement rest enabled tail ih =>
      intro L hst
      have hmem : placement.tile ∈ platform.tileSet := htiles ▸ enabled.1
      obtain ⟨i, hi⟩ := index.tileOf_surjective placement.tile hmem
      have hA : S.CanAttach before placement.position (index.tileOf i) := hi ▸ enabled
      have hatt := attachB_of_canAttach S hglue htemp index before hst hA
      have hvac := (attachB_spec hatt).1
      have hnext : (S.attachState before placement.position placement.tile enabled).1 =
          cfg index (L ++ [⟨posCode placement.position, i.1⟩]) := by
        rw [S.attachState_val, hst, cfg_append_single index L _ hvac, position_posCode,
          index.decodeTileId_of_lt i.2, hi]
      obtain ⟨h, hlen, hv, hcfg, hcodes⟩ := ih (L ++ [⟨posCode placement.position, i.1⟩]) hnext
      refine ⟨⟨posCode placement.position, i.1⟩ :: h, by simp [hlen], ?_, ?_, ?_⟩
      · simp only [valid, Bool.and_eq_true]
        exact ⟨hatt, hv⟩
      · rw [← hcfg, List.append_assoc]
        rfl
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨⟨placement, List.mem_cons_self .., rfl⟩, i.2⟩
        · obtain ⟨⟨pl, hpl, hcp⟩, hlt⟩ := hcodes c hc
          exact ⟨⟨pl, List.mem_cons_of_mem _ hpl, hcp⟩, hlt⟩

end Complete

/-! ## 7. Seed validity of a grown list -/

theorem valid_invariant (index : PlatformTileIndex platform) :
    ∀ (h L : List SeedPlacementCode), valid index L h = true →
      ((L.map fun e => e.position d).Nodup → ((L ++ h).map fun e => e.position d).Nodup) ∧
      ∀ c ∈ h, c.coords.length = d ∧ c.tileId < index.tileCount
  | [], L, _ => ⟨by simp, by simp⟩
  | c :: h, L, hv => by
      simp only [valid, Bool.and_eq_true] at hv
      obtain ⟨hvac, hlt, hlen, -⟩ := attachB_spec hv.1
      obtain ⟨hnd, hall⟩ := valid_invariant index h (L ++ [c]) hv.2
      refine ⟨fun hL => ?_, ?_⟩
      · have hL' : ((L ++ [c]).map fun e => e.position d).Nodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hL, List.nodup_singleton _, ?_⟩
          intro a ha b hb
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
          rw [hb]
          exact (lookupAt_eq_none_iff L c).1 hvac e he
        have := hnd hL'
        rwa [List.append_assoc] at this
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hlen, hlt⟩
        · exact hall x hx

/-! ## 8. Primitive recursion -/

theorem coords_primrec : Primrec SeedPlacementCode.coords :=
  (Primrec.fst.comp (Primrec.of_equiv (e := SeedPlacementCode.equivData))).of_eq
    fun _ => rfl

theorem tileId_primrec : Primrec SeedPlacementCode.tileId :=
  (Primrec.snd.comp (Primrec.of_equiv (e := SeedPlacementCode.equivData))).of_eq
    fun _ => rfl

theorem mk_primrec : Primrec₂ (fun (l : List ℤ) (t : ℕ) => (⟨l, t⟩ : SeedPlacementCode)) :=
  ((Primrec.of_equiv_symm (e := SeedPlacementCode.equivData)).comp
    (Primrec.pair Primrec.fst Primrec.snd)).to₂

theorem all_eq_foldr {β : Type*} (p : β → Bool) :
    ∀ l : List β, l.all p = l.foldr (fun a acc => p a && acc) true
  | [] => rfl
  | a :: l => by rw [List.all_cons, List.foldr_cons, all_eq_foldr p l]

theorem any_eq_foldr {β : Type*} (p : β → Bool) :
    ∀ l : List β, l.any p = l.foldr (fun a acc => p a || acc) false
  | [] => rfl
  | a :: l => by rw [List.any_cons, List.foldr_cons, any_eq_foldr p l]

theorem find?_eq_foldr {β : Type*} (p : β → Bool) :
    ∀ l : List β, l.find? p = l.foldr (fun a acc => bif p a then some a else acc) none
  | [] => rfl
  | a :: l => by
      rw [List.find?_cons, List.foldr_cons, ← find?_eq_foldr p l]
      cases p a <;> rfl

theorem samePos_primrec (d : ℕ) :
    Primrec (fun x : SeedPlacementCode × SeedPlacementCode => samePos d x.1 x.2) := by
  have hstep : Primrec₂ (fun (x : SeedPlacementCode × SeedPlacementCode) (q : ℕ × Bool) =>
      (x.1.coords.getD q.1 0 == x.2.coords.getD q.1 0) && q.2) :=
    (Primrec.and.comp
      (Primrec.beq.comp
        ((Primrec.list_getD 0).comp (coords_primrec.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))
        ((Primrec.list_getD 0).comp (coords_primrec.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂
  have h := Primrec.list_foldr (f := fun _ : SeedPlacementCode × SeedPlacementCode =>
    List.range d) (g := fun _ => true) (Primrec.const _) (Primrec.const _) hstep
  refine h.of_eq fun x => ?_
  unfold samePos
  rw [all_eq_foldr]

theorem lookupAt_primrec (d : ℕ) :
    Primrec (fun x : List SeedPlacementCode × SeedPlacementCode => lookupAt d x.1 x.2) := by
  have hstep : Primrec₂ (fun (x : List SeedPlacementCode × SeedPlacementCode)
      (q : SeedPlacementCode × Option SeedPlacementCode) =>
      bif samePos d q.1 x.2 then some q.1 else q.2) :=
    (Primrec.cond ((samePos_primrec d).comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst)))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  have h := Primrec.list_foldr (f := fun x : List SeedPlacementCode × SeedPlacementCode => x.1)
    (g := fun _ => none) Primrec.fst (Primrec.const _) hstep
  refine h.of_eq fun x => ?_
  unfold lookupAt
  rw [find?_eq_foldr]

theorem nbCode_primrec (d : ℕ) :
    Primrec (fun x : SeedPlacementCode × Direction d => nbCode d x.1 x.2) := by
  have hl : Primrec (fun x : SeedPlacementCode × Direction d =>
      List.ofFn fun i : Fin d => x.2.step i + x.1.coords.getD i 0) := by
    refine Primrec.list_ofFn fun i => ?_
    exact IntPrimrec.add_primrec.comp ((Primrec.dom_finite fun e : Direction d => e.step i).comp
      Primrec.snd) ((Primrec.list_getD 0).comp (coords_primrec.comp Primrec.fst)
        (Primrec.const _))
  exact (mk_primrec.comp hl (Primrec.const 0)).of_eq fun _ => rfl

/-- Capped ids: every id at least the tile count decodes to the blank tile. -/
def capId (index : PlatformTileIndex platform) (t : ℕ) : Fin (index.tileCount + 1) :=
  ⟨min t index.tileCount, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem capId_primrec (index : PlatformTileIndex platform) : Primrec (capId index) :=
  Primrec.fin_val_iff.1 ((Primrec.nat_min.comp Primrec.id (Primrec.const _)).of_eq
    fun _ => rfl)

theorem decodeTileId_capId (index : PlatformTileIndex platform) (t : ℕ) :
    index.decodeTileId (capId index t) = index.decodeTileId t := by
  unfold capId
  dsimp only
  by_cases h : t < index.tileCount
  · rw [min_eq_left h.le]
  · rw [min_eq_right (not_lt.mp h), index.decodeTileId_of_le le_rfl,
      index.decodeTileId_of_le (not_lt.mp h)]

theorem bondB_primrec (index : PlatformTileIndex platform) :
    Primrec (fun x : ℕ × ℕ × Direction d => bondB index x.1 x.2.1 x.2.2) := by
  have hcap := capId_primrec index
  have h := (Primrec.dom_finite fun y : Fin (index.tileCount + 1) ×
      Fin (index.tileCount + 1) × Direction d => bondB index y.1 y.2.1 y.2.2).comp
    (Primrec.pair (hcap.comp Primrec.fst)
      (Primrec.pair (hcap.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)))
  refine h.of_eq fun x => ?_
  unfold bondB
  simp only [decodeTileId_capId]

theorem nbOK_primrec (index : PlatformTileIndex platform) :
    Primrec (fun x : (List SeedPlacementCode × SeedPlacementCode) × Direction d =>
      nbOK index x.1.1 x.1.2 x.2) := by
  have hlook : Primrec (fun x : (List SeedPlacementCode × SeedPlacementCode) × Direction d =>
      lookupAt d x.1.1 (nbCode d x.1.2 x.2)) :=
    (lookupAt_primrec d).comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      ((nbCode_primrec d).comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
  have hbond : Primrec₂ (fun (x : (List SeedPlacementCode × SeedPlacementCode) × Direction d)
      (u : SeedPlacementCode) => bondB index x.1.2.tileId u.tileId x.2) :=
    ((bondB_primrec index).comp (Primrec.pair
      (tileId_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.pair (tileId_primrec.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst)))).to₂
  exact (Primrec.option_casesOn hlook (Primrec.const false) hbond).of_eq fun _ => rfl

theorem attachB_primrec (index : PlatformTileIndex platform) :
    Primrec (fun x : List SeedPlacementCode × SeedPlacementCode => attachB index x.1 x.2) := by
  have hvac : Primrec (fun x : List SeedPlacementCode × SeedPlacementCode =>
      (lookupAt d x.1 x.2).isNone) :=
    (Primrec.option_casesOn (lookupAt_primrec d) (Primrec.const true)
      (Primrec.const false).to₂).of_eq fun x => by cases lookupAt d x.1 x.2 <;> rfl
  have hlt : Primrec (fun x : List SeedPlacementCode × SeedPlacementCode =>
      decide (x.2.tileId < index.tileCount)) :=
    Primrec.nat_lt.decide.comp (tileId_primrec.comp Primrec.snd) (Primrec.const _)
  have hlen : Primrec (fun x : List SeedPlacementCode × SeedPlacementCode =>
      decide (x.2.coords.length = d)) :=
    Primrec.eq.decide.comp (Primrec.list_length.comp (coords_primrec.comp Primrec.snd))
      (Primrec.const _)
  have hstep : Primrec₂ (fun (x : List SeedPlacementCode × SeedPlacementCode)
      (q : Direction d × Bool) => nbOK index x.1 x.2 q.1 || q.2) :=
    (Primrec.or.comp ((nbOK_primrec index).comp (Primrec.pair Primrec.fst
      (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)).to₂
  have hany := Primrec.list_foldr (f := fun _ : List SeedPlacementCode × SeedPlacementCode =>
    dirs d) (g := fun _ => false) (Primrec.const _) (Primrec.const _) hstep
  refine (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hvac hlt) hlen) hany).of_eq
    fun x => ?_
  unfold attachB
  rw [any_eq_foldr]

/-- The fold form of `valid`. -/
def validStep (index : PlatformTileIndex platform) (s : Bool × List SeedPlacementCode)
    (c : SeedPlacementCode) : Bool × List SeedPlacementCode :=
  (s.1 && attachB index s.2 c, s.2 ++ [c])

theorem foldl_validStep (index : PlatformTileIndex platform) :
    ∀ (h L : List SeedPlacementCode) (b : Bool),
      h.foldl (validStep index) (b, L) = (b && valid index L h, L ++ h)
  | [], L, b => by simp [valid]
  | c :: h, L, b => by
      rw [List.foldl_cons, show validStep index (b, L) c = (b && attachB index L c, L ++ [c])
        from rfl, foldl_validStep index h (L ++ [c])]
      simp only [valid, Bool.and_assoc, List.append_assoc, List.singleton_append]

theorem valid_primrec (index : PlatformTileIndex platform) :
    Primrec (fun x : List SeedPlacementCode × List SeedPlacementCode =>
      valid index x.1 x.2) := by
  have hstep : Primrec₂ (fun (_ : List SeedPlacementCode × List SeedPlacementCode)
      (q : (Bool × List SeedPlacementCode) × SeedPlacementCode) => validStep index q.1 q.2) :=
    ((Primrec.pair
      (Primrec.and.comp (Primrec.fst.comp Primrec.fst)
        ((attachB_primrec index).comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
          Primrec.snd)))
      (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))).comp
      Primrec.snd).to₂
  have h := Primrec.list_foldl (f := fun x : List SeedPlacementCode × List SeedPlacementCode =>
    x.2) (g := fun x => (true, x.1)) Primrec.snd
    (Primrec.pair (Primrec.const true) Primrec.fst) hstep
  refine (Primrec.fst.comp h).of_eq fun x => ?_
  rw [foldl_validStep]
  rfl

#print axioms cfg_append_single
#print axioms canAttach_of_attachB
#print axioms run_of_valid
#print axioms attachB_of_canAttach
#print axioms valid_of_run
#print axioms valid_invariant
#print axioms attachB_primrec
#print axioms valid_primrec

end

end SeedListReplay
end Simulation
end Tile
