/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Chain.Platform
import Tile.Construction.Orientation.Projection
import Tile.Construction.Probe.RepairFamilyIdentity
import Tile.Construction.FrameZero.CoreWorkingReset
import Tile.Construction.Reset.WorkingResetBoundaryFibres
import Tile.Construction.Reset.WorkingResetEdgeFibres
import Tile.Construction.Reset.WorkingResetFrozenFrames
import Tile.Construction.Reset.SealWorkingResetExclusion
import Tile.Construction.Probe.ComponentsRepairedFibres
import Tile.Construction.Odd.StationPrivateExclusion
import Tile.Construction.Passes.Delay.DepositSignature
import Tile.Construction.Passes.Delay.DepositPrefixForeign
import Tile.Construction.Passes.Delay.DepositRepairFibres
import Tile.Construction.Passes.Delay.DepositBoundaryEncoding
import Tile.Construction.Passes.Delay.DepositRepairLabels
import Tile.Construction.Family.OwnedFrame

/-!
# Whole-U* outgoing contacts of every odd working-reset role

The final fork of a completed odd Q6SER station hands to the working-reset head
(`Tile.Construction.Prefix.StationContact.positive_contact`, third alternative).  This module proves
the outgoing law of the whole working reset (`Tile.Construction.Prefix.WorkingReset.family`: the
five serial phases tail, lowerFirst, lowerMiddle, west, head and the two reset forks), in every
installed frame `turn`:

* `positive_contact`: **every positive contact of the framed role `tile turn (faces r)` with
  ANY tile of the actual repaired stock U* is on the role's designated input face
  `turnJ turn (roleIn r)`, or with a framed working-reset role whose designated input is the
  opposite face (`ResetChild`), or (last head tile only, on its `zm` output) with the framed
  periodic-return entrance on its `zp` input.**

The U5 step is `Tile.Construction.Chain.Platform.platform_core` (every installed receiver of a CHAIN
label is a Z10B core tile), then the exact core fibres: the private working-reset namespace
(`CoreWorkingReset.actual_core_reset_fibre_eq`) and the direct-return head seam (odd
stations, seal and PROBE excluded here, Return entrance from
`WorkingResetFibres.reset_return_head_fibre`).  Frames are separated by closed labels
(`Tile.Construction.Labels.SourceLabelGrammar.frame_eq_of_unframed`).  N is excluded by the new-tile
boundary/fresh trichotomy with the DELAY query separation
(`Tile.Construction.Passes.Delay.DepositPrefixForeign.Head`). Each output fibre is one of the
earlier draft's source fibres (`edge_family_fibre`, the boundary fibres).

The roles are also in U5 and U* (`frame_mem_U5`, `frame_mem_star`).

No stock, catalogue or state enumeration; no new finite decision.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.WorkingResetContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.WorkingReset
open Tile.Construction.Prefix.Stitch (ResetPhase points)
open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face tile_face_opp)
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositRepairInternal
open Tile.Construction.Passes.Delay.DepositPrefixForeign
open Tile.Construction.Labels.SourceLabelGrammar (Closed)
open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-! ## 0. The framed roles and their installation -/

/-- The framed working-reset role. -/
def frameRole (turn : Fin 4) (r : ResetRole) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn (faces r)

theorem faces_mem_base (r : ResetRole) : faces r ∈
    Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  rw [Tile.Construction.FrameZero.Z10BStructural.mem_base_stock]
  right; right
  rw [Tile.Construction.FrameZero.Core.coreFamily]
  simp only [Tile.Construction.Family.Family.stock_union, Finset.mem_union]
  right; left
  have h : faces r ∈ recipe.family.stock := by
    rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
        Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
    exact ⟨r, rfl⟩
  exact h

/-- Inventory membership from a family, at an abstract inventory. -/
private theorem mem_of_family (I : Tile.Construction.Family.Inventory String) (f : I.Fam)
    (x : PhysicalTile 3 String) (h : x ∈ (I.family f).stock) : x ∈ I.stock :=
  Tile.Construction.Family.Inventory.mem_stock.mpr ⟨f, h⟩

/-- **Every framed working-reset role is an installed U5 tile** (Z10B frame `turn`, fixed by
the P5 seam repair). -/
theorem frame_mem_U5 (turn : Fin 4) (r : ResetRole) :
    frameRole turn r ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  have h : frameRole turn r ∈ ((Tile.Construction.Frames.Frozen.family turn
      Tile.Construction.FrameZero.Z10BStructural.base).map
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock := by
    rw [Tile.Construction.Family.Family.stock_map]
    refine Finset.mem_image.mpr ⟨Tile.Construction.Frames.Frozen.tile turn (faces r), ?_,
      Tile.Construction.Probe.RepairFamilyIdentity.working_reset_frozen_fixed turn r⟩
    rw [Tile.Construction.Frames.Frozen.stock_family]
    exact Finset.mem_image_of_mem _ (faces_mem_base r)
  unfold Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  exact mem_of_family (Tile.Construction.FrameZero.ApexSeamRepair.mapInventory
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
    Tile.Construction.Labels.Inventory.r5Inventory) (Tile.Construction.Labels.Inventory.Fam.z10b
        turn) _ h


/-! ## 1. E and N exclusion for a label with a DELAY-separating head -/

theorem head_ne_query {L : String} (hH : Head L) (turn : Fin 4)
    (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label turn L ≠ Tile.Construction.Family.F0DelayTagged.render
        (g,j) :=
  (hH.frame turn).ne_query (foreign_query_rendered μ p g hg j)

/-- A frozen tile all of whose faces have a separating head is not a DELAY excursion tile. -/
theorem frozen_not_E (t : PhysicalTile 3 String) (ht : ∀ d l, t d = some l → Head l)
    (turn : Fin 4) : Tile.Construction.Frames.Frozen.tile turn t ∉ E := by
  intro hE
  obtain ⟨e,μ,p,ph,bit,first,final,n,j,hface⟩ :=
      Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _ hE
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hface
  obtain ⟨g,hg,hspell⟩ := Option.map_eq_some_iff.mp hface
  exact head_ne_query (ht _ g hg) turn μ p _
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨ph,bit,first,final,n,rfl⟩)))) j hspell

theorem head_ne_final {L : String} (hH : Head L) (turn : Fin 4)
    (a : Params) (j : Fin 4) (d : Direction 3) (lab : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,lab)) :
    Tile.Construction.Frames.Frozen.label turn L ≠
        Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered lab j := by
  obtain ⟨ph,bit,first,final,hkey⟩ := key_deposit a
  rw [hkey] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    apply head_ne_query hH turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl
      ⟨.deposit ph bit first false,by rfl,rfl⟩))
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    apply head_ne_query hH turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- No face of a new deposit tile carries a framed headed label that some U5 tile carries. -/
theorem N_no_head {L : String} (hH : Head L) (turn : Fin 4) (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (dy : Direction 3)
    (hyl : y dy = some (Tile.Construction.Frames.Frozen.label turn L))
    (x : PhysicalTile 3 String) (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (Tile.Construction.Frames.Frozen.label turn L) := by
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff x).mp hx
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,lab,hf,_,hspell⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hspell
    exact head_ne_query hH turn a.1 a.2.1 _
      (Or.inl ⟨key a,Tile.Construction.Passes.Delay.DepositRepairFibres.key_live a,rfl⟩) j hspell
  · have hold : y ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ hy
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n)
        j
      y hold dy _ hyl hfresh.symm
  · exact head_ne_final hH turn a j d lab hf hspell

/-! ## 2. Closed labels and frame separation -/

theorem closed_lit {s : String} (h : Tile.Construction.Labels.SourceLabelGrammar.lastChar s =
    some ']') : Closed s := h

theorem namespaceReset_closed (l : String) : Closed (namespaceReset l) :=
  Tile.Construction.Labels.SourceLabelGrammar.lastChar_append ("c43-r1-Q6SER-working-reset[" ++ l)
      (b := "]")
    (by decide)

theorem resetEntry_closed : Closed resetEntry := closed_lit (by decide)

theorem returnEntry_closed : Closed returnEntry := closed_lit (by decide)

theorem edge_closed (p : ResetPhase) (k : Nat) : Closed (edge p k) :=
  namespaceReset_closed _

theorem firstLabel_closed (p : ResetPhase) : Closed (firstLabel p) := by
  cases p
  · exact resetEntry_closed
  all_goals exact namespaceReset_closed _

theorem finalLabel_closed (p : ResetPhase) : Closed (finalLabel p) := by
  cases p
  · exact namespaceReset_closed _
  · exact namespaceReset_closed _
  · exact namespaceReset_closed _
  · exact namespaceReset_closed _
  · exact returnEntry_closed

/-- **The faces of a serial role**: its input (first label or previous edge), its internal
output edge, or (last tile) its final label on the final direction. -/
theorem resetTile_some (p : ResetPhase) (i : Fin (points p).length) (d : Direction 3)
    (l : String) (h : resetTile p i d = some l) :
    (d = Tile.Construction.Reset.WorkingResetGeometry.incomingDir p i ∧
        l = if i.val = 0 then firstLabel p else edge p (i.val - 1)) ∨
      (∃ hi : i.val + 1 < (points p).length,
        d = Tile.Construction.Reset.WorkingResetGeometry.outgoingDir p i ∧ l = edge p i.val) ∨
      (¬ i.val + 1 < (points p).length ∧
        d = Tile.Construction.Reset.WorkingResetGeometry.outgoingDir p i ∧ l = finalLabel p) := by
  by_cases hc : d = Tile.Construction.Reset.WorkingResetGeometry.incomingDir p i
  · left
    refine ⟨hc, ?_⟩
    subst hc
    rw [Tile.Construction.Reset.WorkingResetGeometry.resetTile_incoming] at h
    exact (Option.some.inj h).symm
  · right
    unfold Tile.Construction.Reset.WorkingResetGeometry.incomingDir
      Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.incomingDir at hc
    unfold resetTile at h
    rw [if_neg hc] at h
    by_cases hi : i.val + 1 < (points p).length
    · rw [dif_pos hi] at h
      by_cases hn : d = Tile.Construction.Prefix.NativeReturn.toward ((points p)[i.val])
          ((points p)[i.val + 1]'hi)
      · rw [if_pos hn] at h
        refine Or.inl ⟨hi, ?_, (Option.some.inj h).symm⟩
        show d = (if h : i.val + 1 < (points p).length then _ else _)
        rw [dif_pos hi]
        exact hn
      · rw [if_neg hn] at h
        exact absurd h (by simp)
    · rw [dif_neg hi] at h
      by_cases hn : d = finalDirection p
      · rw [if_pos hn] at h
        refine Or.inr ⟨hi, ?_, (Option.some.inj h).symm⟩
        show d = (if h : i.val + 1 < (points p).length then _ else _)
        rw [dif_neg hi]
        exact hn
      · rw [if_neg hn] at h
        exact absurd h (by simp)

/-- **The faces of a fork**: input `xp`, outputs `zm` (lower phase entry) and `zp` (upper). -/
theorem resetFork_some (b : Bool) (d : Direction 3) (l : String) (h : resetFork b d = some l) :
    (d = xp ∧ l = namespaceReset (if b then "c43-r1-reset-tail-fork[o]"
        else "c43-r1-reset-arrive[o]")) ∨
      (d = zm ∧ l = firstLabel (if b then .lowerFirst else .lowerMiddle)) ∨
      (d = zp ∧ l = firstLabel .head) := by
  change (if d = xp then _ else if d = zm then _ else if d = zp then _ else none) = some l at h
  by_cases h1 : d = xp
  · rw [if_pos h1] at h
    exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · rw [if_neg h1] at h
    by_cases h2 : d = zm
    · rw [if_pos h2] at h
      exact Or.inr (Or.inl ⟨h2, (Option.some.inj h).symm⟩)
    · rw [if_neg h2] at h
      by_cases h3 : d = zp
      · rw [if_pos h3] at h
        exact Or.inr (Or.inr ⟨h3, (Option.some.inj h).symm⟩)
      · rw [if_neg h3] at h
        cases h

/-- Every face label of every working-reset role is closed. -/
theorem faces_closed (r : ResetRole) (e : Direction 3) (l : String)
    (h : faces r e = some l) : Closed l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    rcases resetTile_some a i e l h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · split
      · exact firstLabel_closed _
      · exact edge_closed _ _
    · exact edge_closed _ _
    · exact finalLabel_closed _
  | inr b =>
    rcases resetFork_some b e l h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact namespaceReset_closed _
    · exact firstLabel_closed _
    · exact firstLabel_closed _

theorem family_closed (u : PhysicalTile 3 String) (hu : u ∈ family.stock) (e : Direction 3)
    (l : String) (h : u e = some l) : Closed l := by
  obtain ⟨r, rfl, _⟩ := (mem_fibre_iff e l u).mp (Tile.Construction.Family.Family.mem_fibre.mpr
      ⟨hu, h⟩)
  exact faces_closed r e l h

theorem return_closed (u : PhysicalTile 3 String) (hu : u ∈
    Tile.Construction.Prefix.Return.family.stock)
    (e : Direction 3) (l : String) (h : u e = some l) : Closed l := by
  change u ∈ Tile.Construction.Prefix.Return.recipe.family.stock at hu
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at hu
  obtain ⟨r, rfl⟩ := (Tile.Construction.Prefix.Return.mem_stock_iff u).mp hu
  change (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spell = some l at h
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Tile.Construction.Return.PeriodicReturnFibres.spell_closed p

/-- **Frame separation by closed labels.** A tile of a frozen family whose labels are all
closed, presenting a closed label framed by `k`, lies in frame `k` and is the frame image of a
source tile presenting the unframed label on the unturned face. -/
theorem frozen_closed_fibre {F : Tile.Construction.Family.Family String}
    (hF : ∀ u ∈ F.stock, ∀ e l, u e = some l → Closed l)
    {j k : Fin 4} {D : Direction 3} {L : String} (hL : Closed L)
    {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Frames.Frozen.family j F).fibre D
        (some (Tile.Construction.Frames.Frozen.label k L))) :
    j = k ∧ ∃ u ∈ F.fibre ((turnJ k).symm D) (some L), x =
        Tile.Construction.Frames.Frozen.tile k u := by
  obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
  rw [Tile.Construction.Frames.Frozen.stock_family] at hs
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hd
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨rfl, rfl⟩ := Tile.Construction.Labels.SourceLabelGrammar.frame_eq_of_unframed
    (Closed.unframed (hF u hu _ m hm)) (Closed.unframed hL) hml
  exact ⟨rfl, u, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hu, hm⟩, rfl⟩

/-! ## 3. CHAIN membership of the output labels -/

theorem namespaceReset_chain (l : String) : ChainCls (namespaceReset l) := by
  dsimp only [namespaceReset]
  p5_head_tac

theorem returnEntry_chain : ChainCls returnEntry :=
  Tile.Construction.Family.ProbeTailOwnStrings.headIn_of_any (by decide)

/-! ## 4. Core receivers -/

private theorem frozen_union_fibre (F G : Tile.Construction.Family.Family String) (j : Fin 4)
    (d : Direction 3) (port : GluePort String) :
    (Tile.Construction.Frames.Frozen.family j (F.union G)).fibre d port =
      (Tile.Construction.Frames.Frozen.family j F).fibre d port ∪
        (Tile.Construction.Frames.Frozen.family j G).fibre d port := by
  simp only [Tile.Construction.Family.Family.fibre, Tile.Construction.Frames.Frozen.stock_family,
      Tile.Construction.Family.Family.stock_union,
    Finset.image_union, Finset.filter_union]

/-- The working-reset namespace inside a frozen frame of the Z10B core. -/
theorem core_reset_recv {j k : Fin 4} {D : Direction 3} {l : String} {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Core.coreFamily).fibre D
      (some (Tile.Construction.Frames.Frozen.label k (namespaceReset l)))) :
    ∃ u ∈ family.fibre ((turnJ k).symm D) (some (namespaceReset l)),
      x = Tile.Construction.Frames.Frozen.tile k u := by
  rw [Tile.Construction.FrameZero.CoreWorkingReset.actual_core_reset_fibre_eq] at hx
  exact (frozen_closed_fibre family_closed (namespaceReset_closed l) hx).2

/-- The framed seal never presents the framed direct-return head seam. -/
theorem seal_ne_entry (p : Tile.Construction.Prefix.SealLN.Port) (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Prefix.SealLN.spell p) ≠
        Tile.Construction.Frames.Frozen.label k returnEntry := by
  have hr : returnEntry = "c43-r1-Q6SER-direct-return[from-head]" ++ "" := rfl
  cases p with
  | edge ph i | forkIn | continuePort | stopPort =>
      have hs : ∀ a, Tile.Construction.Prefix.SealLN.oddNamespace a = "c43-r1-Q6SEAL-odd[" ++
          (a ++ "]") :=
        fun _ => String.append_assoc
      first
        | (rw [show Tile.Construction.Prefix.SealLN.spell (.edge ph i) = _ from hs _, hr])
        | (rw [show Tile.Construction.Prefix.SealLN.spell .forkIn = _ from hs _, hr])
        | (rw [show Tile.Construction.Prefix.SealLN.spell .continuePort = _ from hs _, hr])
        | (rw [show Tile.Construction.Prefix.SealLN.spell .stopPort = _ from hs _, hr])
      exact Tile.Construction.Odd.StationPrivateExclusion.framed_prefix_ne _ _ _ _ j k 11
        (by decide) (by decide) (by decide)
  | originalReset =>
      rw [hr]
      simpa only [String.append_empty] using
        Tile.Construction.Odd.StationPrivateExclusion.framed_prefix_ne
          (Tile.Construction.Prefix.SealLN.spell .originalReset)
              "c43-r1-Q6SER-direct-return[from-head]"
          "" "" j k 7 (by decide) (by decide) (by decide)
  | directReturn =>
      rw [hr]
      simpa only [String.append_empty] using
        Tile.Construction.Odd.StationPrivateExclusion.framed_prefix_ne
          (Tile.Construction.Prefix.SealLN.spell .directReturn)
              "c43-r1-Q6SER-direct-return[from-head]"
          "" "" j k 27 (by decide) (by decide) (by decide)
  | launch =>
      change Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo false .head 3))) ≠ _
      have h := Tile.Construction.Probe.PrivateExclusion.labelSpell_ne_q
        (.north (.lo false .head 3)) j k "6SER-direct-return[from-head]"
      exact h

theorem seal_entry_fibre_empty (j k : Fin 4) (d : Direction 3) :
    (Tile.Construction.Frames.Frozen.family j Tile.Construction.Prefix.SealLN.family).fibre d
      (some (Tile.Construction.Frames.Frozen.label k returnEntry)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  rw [Tile.Construction.Frames.Frozen.stock_family] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨r, rfl⟩ := (Tile.Construction.Prefix.SealLN.mem_stock_iff u).mp hu
  change ((Tile.Construction.Prefix.SealLN.typedFaces r _).map
      Tile.Construction.Prefix.SealLN.spell).map
    (Tile.Construction.Frames.Frozen.label j) = _ at he
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp ha
  subst a
  exact seal_ne_entry p j k he

/-- The direct-return head seam inside a frozen frame of the Z10B core: only the working
reset and the periodic return can present it. -/
theorem core_entry_recv {j k : Fin 4} {D : Direction 3} {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Core.coreFamily).fibre D
      (some (Tile.Construction.Frames.Frozen.label k returnEntry))) :
    ∃ u ∈ (family.union Tile.Construction.Prefix.Return.family).fibre ((turnJ k).symm D)
      (some returnEntry), x = Tile.Construction.Frames.Frozen.tile k u := by
  have hq : returnEntry =
      Tile.Construction.Odd.StationPrivateExclusion.QueryHead.directReturn.text ++ "from-head]" :=
          rfl
  have hQ : returnEntry = "c43-r1-Q" ++ "6SER-direct-return[from-head]" := rfl
  unfold Tile.Construction.FrameZero.Core.coreFamily at hx
  simp only [frozen_union_fibre, Finset.mem_union] at hx
  rcases hx with hx | hx | hx | hx | hx | hx
  · rw [hq, Tile.Construction.Odd.StationPrivateExclusion.oddStation_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · obtain ⟨_, u, hu, rfl⟩ := frozen_closed_fibre family_closed returnEntry_closed hx
    exact ⟨u, by rw [Tile.Construction.Family.Family.fibre_union]; exact Finset.mem_union_left _ hu,
        rfl⟩
  · obtain ⟨_, u, hu, rfl⟩ := frozen_closed_fibre return_closed returnEntry_closed hx
    exact ⟨u, by rw [Tile.Construction.Family.Family.fibre_union]; exact Finset.mem_union_right _
                    hu, rfl⟩
  · rw [seal_entry_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · rw [hQ, Tile.Construction.Probe.PrivateExclusion.probeStation_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · rw [hQ, Tile.Construction.Probe.PrivateExclusion.probeReset_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)

/-! ## 5. Whole-U* receivers of the two output namespaces -/

/-- Every U* receiver of a framed working-reset namespace output is the frame image of a
working-reset source receiver on the opposite face. -/
theorem star_reset_recv (turn : Fin 4) (r : ResetRole) (d : Direction 3) (l : String)
    (hface : faces r d = some (namespaceReset l)) (x : PhysicalTile 3 String)
    (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn d).opposite = some (Tile.Construction.Frames.Frozen.label turn
        (namespaceReset l))) :
    ∃ u ∈ family.fibre d.opposite (some (namespaceReset l)), x =
        Tile.Construction.Frames.Frozen.tile turn u := by
  rcases (mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
  · obtain ⟨j, hj⟩ := Tile.Construction.Chain.Platform.platform_core turn _ (namespaceReset_chain l)
      _ x
      hold hf
    obtain ⟨u, hu, rfl⟩ := core_reset_recv hj
    refine ⟨u, ?_, rfl⟩
    rwa [← turnJ_opp, Equiv.symm_apply_apply] at hu
  · exfalso
    have hsrc : frameRole turn r (turnJ turn d) =
        some (Tile.Construction.Frames.Frozen.label turn (namespaceReset l)) := by
      rw [frameRole, tile_face, hface]; rfl
    exact N_no_head (reset_namespace_head l) turn _ (frame_mem_U5 turn r) _ hsrc x hnew _ hf

/-- The last head tile of the working reset. -/
abbrev headLast :
    ResetRole := .inl ⟨.head, Tile.Construction.Reset.WorkingResetFibres.lastIndex .head⟩

theorem headLast_face : faces headLast zm = some returnEntry :=
  Tile.Construction.Reset.WorkingResetFibres.last_exposes .head

/-- The periodic-return entrance tile receiving the direct-return head seam. -/
abbrev entranceTile : PhysicalTile 3 String :=
  Tile.Construction.Prefix.Return.faces (.entrance ⟨0, by decide⟩)

/-- Every U* receiver of the framed direct-return head seam is the framed periodic-return
entrance. -/
theorem star_entry_recv (turn : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn zm).opposite = some (Tile.Construction.Frames.Frozen.label turn
        returnEntry)) :
    x = Tile.Construction.Frames.Frozen.tile turn entranceTile := by
  rcases (mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
  · obtain ⟨j, hj⟩ := Tile.Construction.Chain.Platform.platform_core turn _ returnEntry_chain _ x
      hold hf
    obtain ⟨u, hu, rfl⟩ := core_entry_recv hj
    rw [← turnJ_opp, Equiv.symm_apply_apply,
      show zm.opposite = zp from rfl,
          Tile.Construction.Reset.WorkingResetFibres.reset_return_head_fibre,
      Finset.mem_singleton] at hu
    rw [hu]
  · exfalso
    have hsrc : frameRole turn headLast (turnJ turn zm) =
        some (Tile.Construction.Frames.Frozen.label turn returnEntry) := by
      rw [frameRole, tile_face, headLast_face]; rfl
    exact N_no_head (reset_final_head .head) turn _ (frame_mem_U5 turn headLast) _ hsrc x
      hnew _ hf

/-! ## 6. Role geometry -/

/-- The designated input face of a working-reset role. -/
def roleIn : ResetRole → Direction 3
  | .inl ⟨p, i⟩ => Tile.Construction.Reset.WorkingResetGeometry.incomingDir p i
  | .inr _ => xp

/-- A framed working-reset role with its designated input direction. -/
def ResetChild (turn : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  ∃ r : ResetRole, x = frameRole turn r ∧ turnJ turn (roleIn r) = d

theorem first_input (p : ResetPhase) :
    roleIn (.inl ⟨p, Tile.Construction.Reset.WorkingResetFibres.firstIndex p⟩) =
        Tile.Construction.Reset.WorkingResetFibres.firstDirection p :=
  Tile.Construction.Reset.WorkingResetFibres.incoming_first p

/-! ## 7. The family law -/

theorem child_first (turn : Fin 4) (p : ResetPhase) (x : PhysicalTile 3 String) (d : Direction 3)
    (hx : x = Tile.Construction.Frames.Frozen.tile turn
        (resetTile p (Tile.Construction.Reset.WorkingResetFibres.firstIndex p)))
    (hd : Tile.Construction.Reset.WorkingResetFibres.firstDirection p = d.opposite) :
    ResetChild turn x (turnJ turn d).opposite :=
  ⟨.inl ⟨p, Tile.Construction.Reset.WorkingResetFibres.firstIndex p⟩,
      hx, by rw [first_input, hd, turnJ_opp]⟩

theorem child_fork (turn : Fin 4) (b : Bool) (x : PhysicalTile 3 String)
    (hx : x = Tile.Construction.Frames.Frozen.tile turn (resetFork b)) :
    ResetChild turn x (turnJ turn xm).opposite :=
  ⟨.inr b, hx, by rw [← turnJ_opp]; rfl⟩

/-- The last tile of a serial phase. -/
theorem last_contact (turn : Fin 4) (p : ResetPhase) (x : PhysicalTile 3 String)
    (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn (finalDirection p)).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (finalLabel p))) :
    ResetChild turn x (turnJ turn (finalDirection p)).opposite ∨
      (x = Tile.Construction.Frames.Frozen.tile turn entranceTile ∧
        (turnJ turn (finalDirection p)).opposite = turnJ turn zp) := by
  have hl := Tile.Construction.Reset.WorkingResetFibres.last_exposes p
  cases p with
  | tail =>
    left
    obtain ⟨u, hu, rfl⟩ := star_reset_recv turn
      (.inl ⟨.tail, Tile.Construction.Reset.WorkingResetFibres.lastIndex .tail⟩) xm
          "c43-r1-reset-tail-fork[o]"
      hl x hx hf
    have hu' : u ∈ family.fibre xp (some (finalLabel .tail)) := hu
    rw [Tile.Construction.Reset.WorkingResetFibres.tailFork_family_fibre, Finset.mem_singleton]
        at hu'
    exact child_fork turn true _ (by rw [hu'])
  | lowerFirst =>
    left
    obtain ⟨u, hu, rfl⟩ := star_reset_recv turn
      (.inl ⟨.lowerFirst, Tile.Construction.Reset.WorkingResetFibres.lastIndex .lowerFirst⟩) xm
      "c43-r1-reset-west-in[o]" hl x hx hf
    have hu' : u ∈ family.fibre xp (some (firstLabel .west)) := hu
    rw [Tile.Construction.Reset.WorkingResetFibres.westIn_family_fibre, Finset.mem_singleton] at hu'
    exact child_first turn .west _ xm (by rw [hu']) rfl
  | lowerMiddle =>
    left
    obtain ⟨u, hu, rfl⟩ := star_reset_recv turn
      (.inl ⟨.lowerMiddle, Tile.Construction.Reset.WorkingResetFibres.lastIndex .lowerMiddle⟩) xm
      "c43-r1-reset-west-in[o]" hl x hx hf
    have hu' : u ∈ family.fibre xp (some (firstLabel .west)) := hu
    rw [Tile.Construction.Reset.WorkingResetFibres.westIn_family_fibre, Finset.mem_singleton] at hu'
    exact child_first turn .west _ xm (by rw [hu']) rfl
  | west =>
    left
    obtain ⟨u, hu, rfl⟩ := star_reset_recv turn
      (.inl ⟨.west, Tile.Construction.Reset.WorkingResetFibres.lastIndex .west⟩) xm
          "c43-r1-reset-arrive[o]"
      hl x hx hf
    have hu' : u ∈ family.fibre xp (some (finalLabel .west)) := hu
    rw [Tile.Construction.Reset.WorkingResetFibres.arrive_family_fibre, Finset.mem_singleton] at hu'
    exact child_fork turn false _ (by rw [hu'])
  | head =>
    right
    exact ⟨star_entry_recv turn x hx hf, by rw [← turnJ_opp]; rfl⟩

/-- **Whole-U* outgoing law of every odd working-reset role.** Every positive contact of a
framed working-reset role with a tile of the actual U* stock is on its designated input face,
or with a framed working-reset role whose designated input is the opposite face, or (last
head tile, `zm` output) with the framed periodic-return entrance on its `zp` input. -/
theorem positive_contact (turn : Fin 4) (r : ResetRole) (x : PhysicalTile 3 String)
    (e : Direction 3) (hx : x ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (frameRole turn r) x e) :
    e = turnJ turn (roleIn r) ∨ ResetChild turn x e.opposite ∨
      (x = Tile.Construction.Frames.Frozen.tile turn entranceTile ∧ e.opposite =
          turnJ turn zp) := by
  obtain ⟨g, hu, hv⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  rw [frameRole, tile_face] at hu
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hu
  have hf : x (turnJ turn d).opposite = some (Tile.Construction.Frames.Frozen.label turn l) := hv
  cases r with
  | inl pi =>
    obtain ⟨p, i⟩ := pi
    rcases resetTile_some p i d l hl with ⟨rfl, _⟩ | ⟨hi, rfl, rfl⟩ | ⟨hi, rfl, rfl⟩
    · exact Or.inl rfl
    · right; left
      have hlab := Tile.Construction.Reset.WorkingResetGeometry.resetTile_internal_outgoing p i hi
      obtain ⟨u, hu', rfl⟩ := star_reset_recv turn (.inl ⟨p, i⟩) _ _ hlab x hx hf
      have hout : Tile.Construction.Reset.WorkingResetGeometry.outgoingDir p i =
          Tile.Construction.Prefix.NativeReturn.toward ((points p)[i.val])
              ((points p)[i.val + 1]'hi) :=
        dif_pos hi
      have hu2 : u ∈ family.fibre (Tile.Construction.Prefix.NativeReturn.toward ((points p)[i.val])
          ((points p)[i.val + 1]'hi)).opposite (some (edge p i.val)) := by
        rw [← hout]; exact hu'
      rw [Tile.Construction.Reset.WorkingResetFibres.edge_family_fibre p i hi, Finset.mem_singleton]
          at hu2
      have hu' := hu2
      refine ⟨.inl ⟨p, ⟨i.val + 1, hi⟩⟩, by rw [hu']; rfl, ?_⟩
      show turnJ turn (Tile.Construction.Reset.WorkingResetGeometry.incomingDir p ⟨i.val + 1, hi⟩) =
          _
      rw [Tile.Construction.Reset.WorkingResetGeometry.next_incomingDir p i hi, turnJ_opp]
    · have hlast : i = Tile.Construction.Reset.WorkingResetFibres.lastIndex p :=
        Fin.ext (by unfold Tile.Construction.Reset.WorkingResetFibres.lastIndex; dsimp only; omega)
      subst hlast
      rw [Tile.Construction.Reset.WorkingResetFibres.outgoing_last] at hf ⊢
      rcases last_contact turn p x hx hf with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  | inr b =>
    rcases resetFork_some b d l hl with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · right; left
      cases b with
      | true =>
        have hz : faces (.inr true) zm =
            some (namespaceReset "c43-r1-reset-lower[o,first]") := rfl
        obtain ⟨u, hu', rfl⟩ := star_reset_recv turn (.inr true) zm _ hz x hx hf
        have hu : u ∈ family.fibre zp (some (firstLabel .lowerFirst)) := hu'
        rw [Tile.Construction.Reset.WorkingResetFibres.lowerFirst_family_fibre,
            Finset.mem_singleton] at hu
        exact child_first turn .lowerFirst _ zm (by rw [hu]) rfl
      | false =>
        have hz : faces (.inr false) zm =
            some (namespaceReset "c43-r1-reset-lower[o,middle]") := rfl
        obtain ⟨u, hu', rfl⟩ := star_reset_recv turn (.inr false) zm _ hz x hx hf
        have hu : u ∈ family.fibre zp (some (firstLabel .lowerMiddle)) := hu'
        rw [Tile.Construction.Reset.WorkingResetFibres.lowerMiddle_family_fibre,
            Finset.mem_singleton] at hu
        exact child_first turn .lowerMiddle _ zm (by rw [hu]) rfl
    · right; left
      have hz : faces (.inr b) zp = some (namespaceReset "c43-r1-reset-upper[o]") := by
        cases b <;> rfl
      obtain ⟨u, hu', rfl⟩ := star_reset_recv turn (.inr b) zp _ hz x hx hf
      have hu : u ∈ family.fibre zm (some (firstLabel .head)) := hu'
      rw [Tile.Construction.Reset.WorkingResetFibres.upper_family_fibre, Finset.mem_singleton] at hu
      exact child_first turn .head _ zp (by rw [hu]) rfl

/-- **Every framed working-reset role is a U* tile.** -/
theorem frame_mem_star (turn : Fin 4) (r : ResetRole) :
    frameRole turn r ∈ starInventory.stock :=
  old_mem_star _ (frame_mem_U5 turn r)
    (frozen_not_E (faces r) (fun d l h => reset_role_head r d l h) turn)

end Tile.Construction.Prefix.WorkingResetContact

#print axioms Tile.Construction.Prefix.WorkingResetContact.positive_contact
#print axioms Tile.Construction.Prefix.WorkingResetContact.frame_mem_star
#print axioms Tile.Construction.Prefix.WorkingResetContact.star_entry_recv
