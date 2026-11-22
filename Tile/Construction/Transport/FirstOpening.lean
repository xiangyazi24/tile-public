/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Transport.SenderPrime
import Tile.Construction.Dispatch.Cube
import Tile.Construction.Select.Cube

/-!
# `FirstOpeningSponsor` from the sender induction (transport proof §4.4, consumer 6)

A finitely produced state `before`, a legal attachment `p, tile` into a block `B` all of whose cells
are vacant.  Append the attachment to the placement run of `before`: the new tile is the occurrence
of maximal rank of the appended finite history, and every other occurrence is a placement of
`before`'s run, hence present in `before` and so outside `B`.  `BirthAuthentication` supplies the
records; the sender induction (`Tile.Construction.Transport.SenderPrime.inv_all`) gives, by the
registration kind of the new tile:

* a receiver role of `r`: `B` is `r`'s receiver block (`receiverCube`); the HEAD of `r` is the new
  tile itself (a strictly earlier HEAD would occupy `B`), so its `SrcEnc` witness, backed by strict
  ancestors, moves into `before`: the source block one `segDir` step away is represented;
* a SELECT station or return: its receiver's CD occurrence is strictly earlier and lies in `B`;
* a dispatch piece: the Commit witness at the owner block has a strictly earlier centre cell in `B`;
* an outgoing piece: `EnvelopeAt` of the chain invariant puts `B` at the owner block (a backed
  centre cell lies in it) or at a face neighbour of it, where the owner's Commit is represented.

In each case `NearRepresented` holds; the `StatewiseHolds BlockNearRepresented` premise is not used.
-/

set_option autoImplicit false

namespace Tile.Construction.Transport.FirstOpening

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Invariant.SourceAncestry Tile.Construction.Prefix.DecoderWitness
open Tile.Construction.Transport.WitnessTransport
  Tile.Construction.Transport.SenderCommit Tile.Construction.Transport.SenderPrime

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-! ## 1. Geometry of neighbouring blocks -/

/-- Embedded neighbouring blocks are adjacent. -/
theorem embed_adjacent (y : Position 2) (e : Direction 2) :
    Geometry.Adjacent (Tile.Construction.Encoding.GridLayout.slice.embed y)
      (Tile.Construction.Encoding.GridLayout.slice.embed (Position.translate e.step y)) := by
  obtain ⟨ax, sg⟩ := e
  refine ⟨⟨⟨ax.val, by have := ax.isLt; omega⟩, sg⟩, ?_⟩
  change Tile.Construction.Encoding.GridLayout.slice.embed (Direction.step ⟨ax, sg⟩ + y) =
    Direction.step _ + Tile.Construction.Encoding.GridLayout.slice.embed y
  rw [map_add]
  congr 1
  fin_cases ax <;> cases sg <;> (ext i; fin_cases i <;> rfl)

/-- A block and its face neighbour across `f` are adjacent. -/
theorem adjacent_vec (b : Position 3) (f : Fin 4) :
    Geometry.Adjacent b (b + Tile.Construction.Chain.RetentionHome.vec
        (Tile.Construction.Chain.RetentionCommit.dirOf f)) := by
  fin_cases f
  · refine ⟨⟨1, .positive⟩, ?_⟩
    ext i; fin_cases i <;> simp [Position.translate, Tile.Construction.Chain.RetentionHome.vec,
        Tile.Construction.Chain.RetentionCommit.dirOf,
      Direction.step, AxisSign.coefficient, Pi.single_apply, add_comm]
  · refine ⟨⟨0, .positive⟩, ?_⟩
    ext i; fin_cases i <;> simp [Position.translate, Tile.Construction.Chain.RetentionHome.vec,
        Tile.Construction.Chain.RetentionCommit.dirOf,
      Direction.step, AxisSign.coefficient, Pi.single_apply, add_comm]
  · refine ⟨⟨1, .negative⟩, ?_⟩
    ext i; fin_cases i <;> simp [Position.translate, Tile.Construction.Chain.RetentionHome.vec,
        Tile.Construction.Chain.RetentionCommit.dirOf,
      Direction.step, AxisSign.coefficient, Pi.single_apply, add_comm]
  · refine ⟨⟨0, .negative⟩, ?_⟩
    ext i; fin_cases i <;> simp [Position.translate, Tile.Construction.Chain.RetentionHome.vec,
        Tile.Construction.Chain.RetentionCommit.dirOf,
      Direction.step, AxisSign.coefficient, Pi.single_apply, add_comm]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The centre is a cell of every witness. -/
theorem center_mem_cells {st : (simulator code hcode hseed).State} {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed st block target) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center ∈ w.cells := by
  cases w <;> simp [ExactDecoderWitness.cells]

/-! ## 2. The sponsor -/

/-- **`FirstOpeningSponsor`** from the chain facts and `BirthAuthentication`. -/
theorem firstOpeningSponsor (F : ChainFacts code hcode hseed)
    (hBA : Tile.Construction.Passes.Cbp.Adm0.BirthAuthentication code hcode hseed) :
    Tile.Construction.Invariant.RootOwnership.FirstOpeningSponsor code hcode hseed := by
  intro before hfin _hstate p tile hcan hvac
  obtain ⟨pl, hpos, htile⟩ : ∃ pl : (simulator code hcode hseed).Placement,
      pl.position = p ∧ pl.tile = tile := ⟨⟨p, tile⟩, rfl, rfl⟩
  subst hpos
  subst htile
  obtain ⟨placements, run⟩ :=
    System.PlacementRun.exists_of_finiteProduces (simulator code hcode hseed) hfin
  have run' := System.PlacementRun.snoc (simulator code hcode hseed) run (placement := pl) hcan rfl
  have hafter : ((simulator code hcode hseed).attachState before pl.position pl.tile hcan).1 =
      before.1.place pl.position pl.tile :=
    (simulator code hcode hseed).attachState_val before pl.position pl.tile hcan
  obtain ⟨raw, ancestry, -⟩ := hBA _ (SourceHistory.finite (placements ++ [pl]) run')
  -- the new occurrence
  obtain ⟨o, ho⟩ : ∃ o : Fin (placements ++ [pl]).length, o.val = placements.length :=
    ⟨⟨placements.length, by simp⟩, rfl⟩
  have hpo : ((SourceHistory.finite (placements ++ [pl]) run').placement o).position =
      pl.position := by
    change ((placements ++ [pl]).get o).position = pl.position
    rw [List.get_eq_getElem, List.getElem_concat_length ho]
  -- every other occurrence is a placement of `before`'s run
  have hpresent : ∀ x : Fin (placements ++ [pl]).length, x ≠ o →
      before.1 ((SourceHistory.finite (placements ++ [pl]) run').placement x).position =
        some ((SourceHistory.finite (placements ++ [pl]) run').placement x).tile := by
    intro x hx
    have hxlt : x.val < placements.length := by
      have h1 := x.isLt
      simp only [List.length_append, List.length_singleton] at h1
      have hne : x.val ≠ placements.length := fun h => hx (Fin.ext (h.trans ho.symm))
      omega
    change before.1 ((placements ++ [pl]).get x).position =
      some ((placements ++ [pl]).get x).tile
    rw [List.get_eq_getElem, List.getElem_append_left hxlt]
    exact run.final_value_of_mem (simulator code hcode hseed) (List.getElem_mem _)
  have hvacB : ∀ q, Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      q =
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) pl.position →
          before.1 q = none :=
    fun q hq => hvac q ((Blocks.mem_cells_iff _ _ _).mpr hq)
  have hnot : ∀ x : Fin (placements ++ [pl]).length, x ≠ o →
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          ((SourceHistory.finite (placements ++ [pl]) run').placement x).position ≠
        Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
            pl.position := by
    intro x hx heq
    have h := hpresent x hx
    rw [hvacB _ heq] at h
    cases h
  have hseedsub : Configuration.IsSubconfiguration (simulator code hcode hseed).seed before.1 :=
    System.Produces.isSubconfiguration (simulator code hcode hseed) (Or.inl hfin)
  have hsub : Configuration.IsSubconfiguration before.1
      ((simulator code hcode hseed).attachState before pl.position pl.tile hcan).1 := by
    rw [hafter]
    intro q t h
    by_cases hq : q = pl.position
    · subst hq; rw [hcan.2.1] at h; cases h
    · rw [Configuration.place_of_ne _ _ hq]; exact h
  -- a witness backed below `o` has all its cells in `before`
  have hpresW : ∀ (b : Position 2) (t : TileType 2 (GluePort code.Label))
      (w : ExactDecoderWitness code hcode hseed
        ((simulator code hcode hseed).attachState before pl.position pl.tile hcan) b t),
      BackedBelow raw o w → ∀ cell ∈ w.cells, before.1 (cellPos b cell) ≠ none := by
    intro b t w hw cell hcell
    rcases hw cell hcell with hs | ⟨a, hapos, -, hlt⟩
    · intro hnone
      cases hsc : (simulator code hcode hseed).seed (cellPos b cell) with
      | none => exact hs hsc
      | some τ =>
        have := hseedsub _ _ hsc
        rw [hnone] at this
        cases this
    · have hao : a ≠ o := by
        intro h
        rw [h] at hlt
        exact lt_irrefl _ hlt
      have := hpresent a hao
      rw [hapos] at this
      rw [this]
      exact Option.some_ne_none _
  have hrep : ∀ (b : Position 2) (t : TileType 2 (GluePort code.Label))
      (w : ExactDecoderWitness code hcode hseed
        ((simulator code hcode hseed).attachState before pl.position pl.tile hcan) b t),
      BackedBelow raw o w →
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
          before.1 b = some t :=
    fun b t w hw => (w.of_present before hsub (hpresW b t w hw)).represented_eq
  -- the registration of the new tile
  have hinv := inv_all F ancestry o
  have hnode := (ancestry.registration o).node_eq
  rw [hpo] at hnode
  generalize hs : (ancestry.registration o).source = s at hinv hnode
  cases s with
  | receiver r role =>
    have hm : role.move.1 = pl.position := congrArg Prod.fst hnode
    have hB : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        pl.position =
        Tile.Construction.Encoding.GridLayout.slice.embed r.receiver := by
      rw [← hm]
      exact Tile.Construction.Intake.ReceiverCube.receiverCube (code := code) (hcode := hcode)
          (hseed := hseed) r role
    obtain ⟨head, -, ⟨col, idx, hhead, -, -⟩, -, p', s', hp', -, -, b, hb, w, hback⟩ := hinv
    have hho : head = o := by
      by_contra hne
      apply hnot head hne
      have hn := (ancestry.registration head).node_eq
      rw [hhead] at hn
      have hm' : (ReceiverRole.q6 (hcode := hcode) (hseed := hseed) col idx).move.1 =
          ((SourceHistory.finite (placements ++ [pl]) run').placement head).position :=
              congrArg Prod.fst hn
      rw [← hm', hB]
      exact Tile.Construction.Intake.ReceiverCube.receiverCube (code := code) (hcode := hcode)
          (hseed := hseed) r
        (.q6 col idx)
    rw [hho] at hback
    have hrepb := hrep _ _ w hback
    refine ⟨b, (Configuration.mem_support _ _).mpr (by rw [hrepb]; exact Option.some_ne_none _), ?_⟩
    rw [hB, hb]
    exact Or.inr (embed_adjacent r.receiver (Tile.Construction.Select.CarriedWordSelection.segDir
        s'))
  | selectStation role choice =>
    exfalso
    obtain ⟨src, context, index, -, hsrc, hw, hsd, hodd, hfr⟩ :=
      select_station_ancestor ancestry o role choice hs
    have hne : src ≠ o := by
      intro h
      rw [h, hs] at hsrc
      cases hsrc
    apply hnot src hne
    have hn := (ancestry.registration src).node_eq
    rw [hsrc] at hn
    have hm' : (ReceiverRole.cd (hcode := hcode) (hseed := hseed) index).move.1 =
        ((SourceHistory.finite (placements ++ [pl]) run').placement src).position :=
            congrArg Prod.fst hn
    have hpos : role.position = pl.position := congrArg Prod.fst hnode
    rw [← hm', ← hpos,
      Tile.Construction.Intake.ReceiverCube.receiverCube (code := code) (hcode := hcode)
          (hseed := hseed) context
        (.cd index),
      Tile.Construction.Select.Cube.selectCube (code := code) (hcode := hcode) (hseed := hseed) role
        ⟨context, hw, hsd, hodd, hfr⟩, hw]
    rfl
  | selectReturn role choice =>
    exfalso
    obtain ⟨src, context, index, hrs, hsrc, hw, hsd, hodd, hfr⟩ :=
      Tile.Construction.Select.Input.select_return_input ancestry o role choice hs
    have hne : src ≠ o := by
      intro h
      rw [h] at hrs
      exact lt_irrefl _ hrs
    apply hnot src hne
    have hn := (ancestry.registration src).node_eq
    rw [hsrc] at hn
    have hm' : (ReceiverRole.cd (hcode := hcode) (hseed := hseed) index).move.1 =
        ((SourceHistory.finite (placements ++ [pl]) run').placement src).position :=
            congrArg Prod.fst hn
    have hpos : role.position = pl.position := congrArg Prod.fst hnode
    rw [← hm', ← hpos,
      Tile.Construction.Intake.ReceiverCube.receiverCube (code := code) (hcode := hcode)
          (hseed := hseed) context
        (.cd index),
      Tile.Construction.Select.Cube.selectReturnCube (code := code) (hcode := hcode)
          (hseed := hseed) role
        ⟨context, hw, hsd, hodd, hfr⟩, hw]
    rfl
  | dispatch d =>
    exfalso
    obtain ⟨hA, -, a, ha, -, b, hb, w, hback⟩ := hinv
    have hpos : d.position = pl.position := congrArg Prod.fst hnode
    have hB : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        pl.position =
        Tile.Construction.Encoding.GridLayout.slice.embed b := by
      rw [← hpos, Tile.Construction.Dispatch.Cube.dispatchCube (code := code) (hcode := hcode)
          (hseed := hseed)
        d hA, Tile.Construction.Dispatch.Anchor.owner_eq, ← hb]
    apply hpresW _ _ w hback _ (center_mem_cells w)
    apply hvacB
    rw [hB]
    exact Blocks.blockIndex_cellOf _ _ _
  | outgoing x =>
    obtain ⟨ρ, bay, φ, φd, hφ, hroot, hancφ, hO⟩ := hinv
    have hpos : x.position = pl.position := congrArg Prod.fst hnode
    have hown := F.owner ρ bay x hO
    have henv := F.envelope ρ bay x hO
    rw [hown, hpos] at henv
    have ihφ := inv_all F ancestry φ
    rw [hφ] at ihφ
    change DispatchInv raw φ φd.source.root at ihφ
    rw [hroot] at ihφ
    obtain ⟨-, -, a, ha, -, b, hb, w, hback⟩ := ihφ
    have hback' : BackedBelow raw o w := hback.trans hancφ
    rcases henv with hB | ⟨-, f, hB, -⟩
    · exfalso
      apply hpresW _ _ w hback' _ (center_mem_cells w)
      apply hvacB
      rw [hB, ← hb]
      exact Blocks.blockIndex_cellOf _ _ _
    · have hrepb := hrep _ _ w hback'
      refine ⟨b, (Configuration.mem_support _ _).mpr (by rw [hrepb]; exact Option.some_ne_none _),
        ?_⟩
      rw [hB, hb]
      exact Or.inr (adjacent_vec _ f).symm

end

#print axioms embed_adjacent
#print axioms adjacent_vec
#print axioms center_mem_cells
#print axioms firstOpeningSponsor

end Tile.Construction.Transport.FirstOpening
