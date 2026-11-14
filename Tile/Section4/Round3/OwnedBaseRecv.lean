/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedSource
import Tile.Section4.Round3.OwnedBaseAtWalk
import Tile.Section4.Round3.OwnedG2Present
import Tile.Section4.Round3.OwnedSpellInj
import Tile.Section4.Round3.Q6eTypedOwned

/-!
# `BaseOwned`: the owned receiver law inside the typed Z10B base, on the station routes

`OwnedSource.BaseOwned`: a Z10B source tile `x` (frame 0) receiving, across a face whose
neighbour is not yet occupied at every occurrence of the tile in the route, the spelled label of
a station tile `u` of the route (the fork excluded) is itself a spelled odd station tile.

Proof, by the component of `x` (`Z10BStructural.mem_base_stock`, `Z10BStructuralCore.mem_core_stock`):

* odd station component: `x` is a spelled station tile, done;
* every other component: its face labels are classified (`Rcv`): a label under a fine odd head
  (`OwnedZ10B.oddHeads`) is the working-reset entry `c43-r1-reset-start[o,Q6SER-complete]`
  or the DROP7 head's launch literal `lo[o,o:kQ6SER.HEAD,3]`.  The classification is the
  structural walk of `OwnedBaseAtWalk` with the leaf predicate exchanged: stems separate
  (`OwnedBaseAtWalk.P_sep`), the PROBE components are off the namespace
  (`Q6eTypedProbe`), and the two literals are named.  The presented label is under a fine
  odd head (`OwnedG2Present.oddPresents`), so it is one of the two literals:
  - the reset entry is `labelSpell (.resetStart true .complete)` (spelling injectivity,
    `OwnedSpellInj.labelSpell_injective`), and no station tile before the fork carries a
    `resetStart` label (`xsT_noRes`, typed, one case per piece);
  - the launch literal is `labelSpell (.north (.lo true .head 3))`, which sits only on the `zm`
    face of the LU cell (`OwnedG2Station.station_lo_head`), whose neighbour is the parent
    cell, occupied at every occurrence: the face is exempt.

No `sorry`, `axiom` or `native_decide`; no stock enumeration.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedBaseRecv

attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedG2 (Sz)
open Tile.Section4.Round3.OwnedZ10B (oddHeads)
open Tile.Section4.Round3.OwnedSource
open Tile.Section4.Round3.OwnedBaseAtWalk
open Tile.Section4.Round3.Q6eTypedOff (Off)
open Tile.Section4.Round3.Q6StructuralState (State)
open Tile.Section4.Round3.Q6StructuralReader (Label)
open Tile.Section4.Round3.Q6StructuralSpelling (labelSpell physicalSpell)
open Tile.Section4.Round3.Q6StructuralStation (stationPiece)

noncomputable section

/-! ## 1. Typed: no `resetStart` label before the fork -/

section NoRes

open Tile.Section4.Round3.Q6StructuralState Tile.Section4.Round3.Q6StructuralTransition
open Tile.Section4.Round3.Q6StructuralReader Tile.Section4.Round3.Q6StructuralStore
open Tile.Section4.Round3.Q6StructuralNativeReturn Tile.Section4.Round3.Q6StructuralStationShift
open Tile.Section4.Round3.Q6StructuralTail Tile.Section4.Round3.Q6StructuralStation
open Tile.Section4.Round3.Q6StructuralGuide (guidePiece guideTile)
open Tile.Section4.Round3.Q6StructuralBackwrite (backwritePiece backwriteTile)
open Tile.Section4.Round3.OwnedG2Station
  (PureN reader_spec shiftedStore_pure shiftedReturn_pure loTail_pure mem_ite_nil)

/-- No face carries a `resetStart` label. -/
def NoRes (t : PhysicalTile 3 Label) : Prop :=
  ∀ e l, t e = some l → ∀ p k, l ≠ .resetStart p k

/-- Close a `NoRes` obligation whose hypothesis is `some <non-reset literal> = some l` or
`none = some l`. -/
macro "res_close" h:ident : tactic =>
  `(tactic| (cases $h:ident <;> (intro p k hc; cases hc)))

theorem noRes_of_pure {t : PhysicalTile 3 Label} (ht : PureN t) : NoRes t := by
  intro e l h p k hl
  obtain ⟨g, rfl, -⟩ := ht e l h
  cases hl

theorem noRes_wrap (s : State) {t : PhysicalTile 3 Label} (ht : PureN t) :
    NoRes (wrapNative s t) := by
  intro e l h p k hl
  by_cases hT : hasTail s = true
  · rw [wrapNative, if_pos hT] at h
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp h
    cases hl
  · rw [wrapNative, if_neg hT] at h
    obtain ⟨g, rfl, -⟩ := ht e l h
    cases hl

theorem nativeStore_noRes (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureN t) : NoRes (nativeStoreTile true s b q t) := by
  intro e l h
  simp only [nativeStoreTile] at h
  split_ifs at h
  all_goals first
    | exact noRes_wrap s ht e l h
    | res_close h

theorem doubleIncoming_noRes (s : State) (b : Bool) (i : Fin 30) (p : Parity) (k : ResetKey) :
    doubleIncoming true s b i ≠ .resetStart p k := by
  unfold doubleIncoming
  split_ifs <;> (intro hc; cases hc)

theorem doubleOutgoing_noRes (s : State) (b : Bool) (i : Fin 30) (p : Parity) (k : ResetKey) :
    doubleOutgoing true s b i ≠ .resetStart p k := by
  unfold doubleOutgoing
  split_ifs <;> (intro hc; cases hc)

theorem double_noRes (s : State) (b : Bool) : ∀ m ∈ doublePiece true s b, NoRes m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : doubleTile true s b i e = some l := h
  simp only [doubleTile] at h
  split_ifs at h
  · cases h; exact doubleIncoming_noRes s b i
  · cases h; exact doubleOutgoing_noRes s b i

theorem nativeReturn_noRes (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureN t) : NoRes (nativeReturnTile true s b q t) := by
  intro e l h
  simp only [nativeReturnTile] at h
  split_ifs at h
  all_goals first
    | exact noRes_wrap s ht e l h
    | res_close h

theorem nativeLo_noRes (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureN t) : NoRes (nativeLoTile true s b q t) := by
  intro e l h
  simp only [nativeLoTile] at h
  split_ifs at h
  all_goals first
    | exact noRes_wrap s ht e l h
    | res_close h

theorem marker_noRes (next : State) : ∀ m ∈ markerPiece true next, NoRes m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : markerTile true next i e = some l := h
  simp only [markerTile, markerIncoming, markerOutgoing] at h
  split_ifs at h <;> res_close h

theorem backwrite_noRes : ∀ m ∈ backwritePiece, NoRes m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : backwriteTile i e = some l := h
  simp only [backwriteTile, Q6StructuralBackwrite.incoming, Q6StructuralBackwrite.outgoing] at h
  split_ifs at h <;> res_close h

theorem guide_noRes (next : State) : ∀ m ∈ guidePiece true next, NoRes m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : guideTile true next i e = some l := h
  simp only [guideTile] at h
  split_ifs at h <;> res_close h

theorem firstGuide_noRes (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : NoRes t) : NoRes (firstGuideTile true s b q t) := by
  intro e l h
  simp only [firstGuideTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | res_close h

/-- **No station tile before the fork carries a `resetStart` label.** -/
theorem xsT_noRes (t : State × Bool × List Bool) : ∀ m ∈ xsT t, NoRes m.2 := by
  intro m hm
  simp only [xsT, nativePiece, List.mem_append] at hm
  rcases hm with (((((((h1 | h2) | h3) | h4) | h5) | hA) | hB) | hC)
  · intro e l h p k hl
    rcases reader_spec t.1 t.2.1 m h1 e l h with ⟨g, rfl, -⟩ | ⟨g, rfl, -, -⟩ <;> cases hl
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp h2
    exact nativeStore_noRes t.1 t.2.1 q0 (shiftedStore_pure t.1 t.2.1 _ h0)
  · exact double_noRes t.1 t.2.1 m (mem_ite_nil h3)
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp h4
    exact nativeReturn_noRes t.1 t.2.1 q0 (shiftedReturn_pure t.1 t.2.1 _ h0)
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp h5
    exact nativeLo_noRes t.1 t.2.1 q0 (loTail_pure t.1 t.2.1 _ h0)
  · exact marker_noRes _ m (mem_ite_nil hA)
  · exact backwrite_noRes m (mem_ite_nil hB)
  · obtain ⟨⟨q0, t0⟩, h0, rfl⟩ := List.mem_map.mp hC
    exact firstGuide_noRes t.1 t.2.1 q0 (guide_noRes _ _ h0)

end NoRes

/-! ## 2. The two shared literals -/

theorem spell_resetEntry :
    labelSpell (.resetStart true .complete) = Q6StructuralWorkingReset.resetEntry := by
  decide +kernel

theorem spell_portLabel : labelSpell (.north (.lo true .head 3)) = DRPString.portLabel := by
  decide +kernel

/-! ## 3. String: the seven non-station components -/

/-- A face label of a non-station component: under a fine odd head it is one of the two
shared literals. -/
def Rcv (ℓ : String) : Prop :=
  HeadIn oddHeads ℓ → ℓ = Q6StructuralWorkingReset.resetEntry ∨ ℓ = DRPString.portLabel

theorem rcv_of_stem {ℓ : String} (h : StemIn P ℓ) : Rcv ℓ :=
  fun hh => absurd hh (not_headIn_of_stemIn P_sep h)

theorem rcv_of_off {ℓ : String} (h : Off ℓ) : Rcv ℓ :=
  fun hh => absurd hh (Q6eTypedOwned.not_headIn_of_clear h.clear)

theorem rcv_resetEntry : Rcv Q6StructuralWorkingReset.resetEntry := fun _ => Or.inl rfl

theorem rcv_portLabel : Rcv DRPString.portLabel := fun _ => Or.inr rfl

/-- Close an `Rcv` goal: a separated literal stem, or one of the two shared literals. -/
macro "rcv_tac" : tactic =>
  `(tactic| first
      | (apply rcv_of_stem
         (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         stem_tac
         done)
      | exact rcv_resetEntry
      | exact rcv_portLabel)

/-! ### Seed block -/

theorem leg_rcv (l : LegStructuralSource.Label) : Rcv (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> dsimp only [LegStructuralSource.spell] <;> rcv_tac

theorem root_rcv : Rcv Z10BStructuralSeed.privateRootGlue := by
  dsimp only [Z10BStructuralSeed.privateRootGlue]
  rcv_tac

theorem seed_rcv : ∀ τ ∈ Z10BStructuralSeed.family.stock, ∀ (e : Direction 3) (l : String),
    τ e = some l → Rcv l := by
  intro τ ht e l hl
  have hleg (r : LegStructuralSource.Role) (h : LegStructuralSource.tile r e = some l) :
      Rcv l := by
    obtain ⟨m, rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg_rcv m
  rw [Z10BStructuralSeed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Z10BStructuralSeed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Z10BStructuralSeed.controllerFamily, Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Z10BStructuralSeed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.predecessorTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_rcv .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_rcv)

/-! ### DROP block -/

section Drop

open Tile.Section4.Round3.Q6StructuralDropSource

theorem prefix_rcv (g : String) : Rcv (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · rcv_tac
  · rcv_tac

theorem bridge_rcv (g : String) (k : Nat) : Rcv (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  rcv_tac

theorem oldLaunch_rcv : Rcv (DRPString.oldLaunch false) := by
  simp only [DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  rcv_tac

theorem private_prefix_rcv (g : String) : Rcv ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  rcv_tac

theorem old_rcv : ∀ τ ∈ Z10BStructuralDrop.oldFamily.stock, ∀ (e : Direction 3) (l : String),
    τ e = some l → Rcv l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.oldFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_rcv g))
    (fun g k hg => hn (hg ▸ bridge_rcv g k))
    (fun hg => hn (hg ▸ oldLaunch_rcv))] at hm
  exact Finset.notMem_empty _ hm

theorem private_rcv : ∀ τ ∈ Z10BStructuralDrop.privateFamily.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → Rcv l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.privateFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ rcv_portLabel))
    (fun g hg => hn (hg ▸ private_prefix_rcv g))] at hm
  exact Finset.notMem_empty _ hm

theorem drop_rcv : ∀ τ ∈ Z10BStructuralDrop.family.stock, ∀ (e : Direction 3) (l : String),
    τ e = some l → Rcv l := by
  intro τ hτ e l hl
  rw [Z10BStructuralDrop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_rcv τ h e l hl
  · exact private_rcv τ h e l hl

end Drop

/-! ### Working reset, periodic return, seal -/

theorem reset_namespace_rcv (l : String) :
    Rcv (Q6StructuralWorkingReset.namespaceReset l) := by
  dsimp only [Q6StructuralWorkingReset.namespaceReset]
  rcv_tac

theorem reset_first_rcv (a : Q6StructuralStitch.ResetPhase) :
    Rcv (Q6StructuralWorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Q6StructuralWorkingReset.firstLabel,
    Q6StructuralWorkingReset.namespaceReset] <;> rcv_tac

theorem reset_final_rcv (a : Q6StructuralStitch.ResetPhase) :
    Rcv (Q6StructuralWorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Q6StructuralWorkingReset.finalLabel,
    Q6StructuralWorkingReset.returnEntry, Q6StructuralWorkingReset.namespaceReset] <;> rcv_tac

theorem reset_edge_rcv (a : Q6StructuralStitch.ResetPhase) (k : Nat) :
    Rcv (Q6StructuralWorkingReset.edge a k) := by
  dsimp only [Q6StructuralWorkingReset.edge, Q6StructuralWorkingReset.namespaceReset]
  rcv_tac

theorem reset_role_rcv (r : Q6StructuralWorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Q6StructuralWorkingReset.faces r e = some l) : Rcv l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_rcv _
      | with_reducible exact reset_final_rcv _
      | with_reducible exact reset_edge_rcv _ _
  | inr b =>
    cases b <;>
      simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_rcv _
      | with_reducible exact reset_namespace_rcv _

theorem reset_rcv : ∀ τ ∈ Q6StructuralWorkingReset.family.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → Rcv l := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Q6StructuralWorkingReset.recipe.gen_surjective i
  change Q6StructuralWorkingReset.recipe.gen i e = some l at h
  rw [← hr] at h
  exact reset_role_rcv r e l h

theorem return_port_rcv (a : Q6StructuralReturn.Port) : Rcv (Q6StructuralReturn.spell a) := by
  cases a <;> dsimp only [Q6StructuralReturn.spell, Q6StructuralReturn.lab] <;> rcv_tac

theorem return_rcv : ∀ τ ∈ Q6StructuralReturn.family.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → Rcv l := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Q6StructuralReturn.recipe.gen_surjective i
  change Q6StructuralReturn.recipe.gen i e = some l at h
  rw [← hr] at h
  change (Q6StructuralReturn.typedFaces r e).map Q6StructuralReturn.spell = some l at h
  obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact return_port_rcv m

theorem seal_port_rcv (a : Q6StructuralSealLN.Port) : Rcv (Q6StructuralSealLN.spell a) := by
  cases a with
  | launch =>
    exact rcv_of_off (Q6eTypedProbe.probe_label_off (.north (.lo false .head 3)))
  | _ => dsimp only [Q6StructuralSealLN.spell, Q6StructuralSealLN.oddNamespace,
      Q6StructuralWorkingReset.returnExit]; rcv_tac

theorem seal_rcv : ∀ τ ∈ Q6StructuralSealLN.family.stock,
    ∀ (e : Direction 3) (l : String), τ e = some l → Rcv l := by
  intro τ hτ e l h
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hτ
  obtain ⟨r, hr⟩ := Q6StructuralSealLN.recipe.gen_surjective i
  change Q6StructuralSealLN.recipe.gen i e = some l at h
  rw [← hr] at h
  change (Q6StructuralSealLN.typedFaces r e).map Q6StructuralSealLN.spell = some l at h
  obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact seal_port_rcv m

/-! ## 4. The law -/

/-- A shared literal received across a live face of a station tile is impossible. -/
theorem absurd_of_rcv {t : State × Bool × List Bool} {final : Bool} {k : ℕ}
    (hk : k + 1 < (piece t).length) {e : Direction 3} {l : Label}
    (hl : ((piece t)[k]'(Nat.lt_of_succ_lt hk)).2 e = some l)
    (he : ¬ XRouteG (pieceOcc t final) (piece t) ((piece t)[k]'(Nat.lt_of_succ_lt hk)).2 e)
    (hr : Rcv (labelSpell l)) : False := by
  have hk0 : k < (piece t).length := Nat.lt_of_succ_lt hk
  have hmem : (piece t)[k] ∈ piece t := List.getElem_mem hk0
  have hpiece : (((piece t)[k]).1, ((piece t)[k]).2) ∈ stationPiece true t.1 t.2.1 := hmem
  have hhead : HeadIn oddHeads (labelSpell l) :=
    OwnedG2Present.oddPresents t.1 t.2.1 _ _ hpiece e l hl
  rcases hr hhead with hR | hP
  · have hl' : l = .resetStart true .complete :=
      OwnedSpellInj.labelSpell_injective (hR.trans spell_resetEntry.symm)
    subst hl'
    have hk1 : k < (xsT t).length := by
      have := hk
      rw [piece_eq t, List.length_append, List.length_singleton] at this
      omega
    have hx' : (xsT t ++ [forkMove t])[k]'hk0 = (xsT t)[k]'hk1 :=
      List.getElem_append_left (as := xsT t) (bs := [forkMove t]) hk1 (h' := hk0)
    have hmx : (xsT t)[k]'hk1 ∈ xsT t := List.getElem_mem hk1
    rw [← hx'] at hmx
    exact xsT_noRes t _ hmx e _ hl true .complete rfl
  · have hl' : l = .north (.lo true .head 3) :=
      OwnedSpellInj.labelSpell_injective (hP.trans spell_portLabel.symm)
    subst hl'
    obtain ⟨-, -, rfl⟩ := OwnedG2Station.station_lo_head hpiece hl
    apply he
    intro k' hk' hk'u
    have hk'0 : k' < (piece t).length := Nat.lt_of_succ_lt hk'
    have hpiece' : (((piece t)[k']).1, ((piece t)[k']).2) ∈ stationPiece true t.1 t.2.1 :=
      List.getElem_mem hk'0
    have hl'' : ((piece t)[k']).2 zm = some (.north (.lo true .head 3)) := by
      rw [hk'u]; exact hl
    obtain ⟨-, hq, -⟩ := OwnedG2Station.station_lo_head hpiece' hl''
    rw [hq, OwnedG2Present.nbr_lu_zm]
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)

/-- **The owned receiver law inside the typed Z10B base, on the station routes.** -/
theorem baseOwned : BaseOwned := by
  intro t final u hu e he x hx hxe hs
  obtain ⟨k, hk, hku⟩ := hu
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp hs
  change physicalSpell u e = some ℓ at hℓ
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hℓ
  have hxe' : x e.opposite = some (labelSpell l) := by
    rw [← hℓ]; exact hxe
  subst hku
  change x ∈ Z10BStructural.base.stock at hx
  rw [Z10BStructural.mem_base_stock] at hx
  rcases hx with hseed | hdrop | hcore
  · exact (absurd_of_rcv hk hl he (seed_rcv x hseed _ _ hxe')).elim
  · exact (absurd_of_rcv hk hl he (drop_rcv x hdrop _ _ hxe')).elim
  · rw [Z10BStructuralCore.mem_core_stock] at hcore
    rcases hcore with hodd | hreset | hret | hseal | hps | hpr
    · change x ∈ Tile.Section4.Round3.Q6StructuralOddFamily.stationFamily.stock.image
        physicalSpell
      rw [Tile.Section4.Round3.Q6StructuralOddFamily.stringFamily, Family.stock_map] at hodd
      exact hodd
    · exact (absurd_of_rcv hk hl he (reset_rcv x hreset _ _ hxe')).elim
    · exact (absurd_of_rcv hk hl he (return_rcv x hret _ _ hxe')).elim
    · exact (absurd_of_rcv hk hl he (seal_rcv x hseal _ _ hxe')).elim
    · exact (absurd_of_rcv hk hl he
        (rcv_of_off (Q6eTypedProbe.station_off x hps _ _ hxe'))).elim
    · exact (absurd_of_rcv hk hl he
        (rcv_of_off (Q6eTypedProbe.reset_off x hpr _ _ hxe'))).elim

end
end Tile.Section4.Round3.OwnedBaseRecv

#print axioms Tile.Section4.Round3.OwnedBaseRecv.xsT_noRes
#print axioms Tile.Section4.Round3.OwnedBaseRecv.spell_resetEntry
#print axioms Tile.Section4.Round3.OwnedBaseRecv.spell_portLabel
#print axioms Tile.Section4.Round3.OwnedBaseRecv.baseOwned
