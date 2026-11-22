/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.CaseEntry
import Tile.Construction.Take.Classification
import Tile.Construction.Take.Auth
import Tile.Construction.Invariant.StationTake
import Tile.Construction.Family.SelectStock
import Tile.Construction.Take.Address
import Tile.Construction.Select.Trace

/-! # An actual semantic TAKE decodes its sender

`docs/r5-m4-proof.md` §2.4 ("No actual semantic TAKE is present") and §1
(NoPostSelectBeforeDecode): at an actual eligible semantic TAKE, O1/O3, native
address transport, the centred claim and the actual earlier advertised PASS
stores give `CommitLayout.decode_commit` at SA's birth. This module builds that
exact prime witness (`Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.commit`) in the
current actual state and so proves `Tile.Construction.Progress.CaseEntry.NoTakeBeforeDecode` from
two residuals.

## Proved here

* `choice_index_eight`: the only `Mode.choice` slot of an even read-zero CBP row
  is slot 8 (literal slot shapes, four sides by two written bits);
* `choice_tile`: the slot-8 tile of an even read-zero SELECT station is the
  rendered commit tile of its row; hence a semantic TAKE station carries a prime
  TAKE (`takePrime_of_named_row`) and a write-zero station a PASS
  (`renderedCommit_sourceWrite_of_rowNames`);
* `claim_sideOf`: the receiver claim gates side `2 + side` in the prime decoder;
* the centre: the TAKE's CD ancestor has the context's own actual claim
  (`retCd_own_claim`), at the decoder centre, not seed-classified
  (`Tile.Construction.Take.Classification.noSeedCentreBirth`);
* the TAKE: O1 (`take_position`) and O3 (`station_take_candidate`) put it at the
  positional station of an in-range site `k` with a defined candidate;
* the PASS stations `j < k`: the actual slot-8 ancestors at the site columns
  (`Tile.Construction.Select.Trace.column_ancestor_trace`, `slot_ancestor_trace`), read `0` by
  the encoding (`siteBitsZero_of_encodes`), at the positional stations
  (`commit_position`), whose written bit is entry `siteBit j` of the TAKE's own
  written prefix (`written_of_column_ancestor`);
* `noTakeBeforeDecode_of`.

## Residuals

```
NoTakeBeforeDecode
 ├─ CdInputEncoded   lane (A): the original input of an actual CD context encodes
 │                   a SELECT row (seed: Tile.Construction.Take.Auth.seed_sourceEncoded; TRAVEL:
 │                   the hTravel residual of first_decode_legality)
 └─ TakeSitesPassed  static automaton fact: a semantic TAKE station on an encoded
                     word wrote 0 at every earlier site bit
``` -/
set_option autoImplicit false
namespace Tile.Construction.Take.Decode
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Invariant.SourceAncestry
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

/-! ## 1. Tiles of the choice slot -/

/-- The only choice slot of an even read-zero row is slot 8. -/
theorem choice_index_eight (side : Fin 4) (bp : Bool) (i : Nat)
    (hi : i < ((Tile.Construction.Family.Select.evenData side).slots false bp).length)
    (hc : (((Tile.Construction.Family.Select.evenData side).slots false bp)[i]'hi).2.2 =
        Tile.Construction.Select.Select.Mode.choice) :
    i = 8 := by
  -- A choice slot sits on the commit cell `(0,-1,0)` (`choice_slot_pos`), slot `8` sits there
  -- (`commit_pos`), and the cells of a shape are distinct (`BF.data_nodup`).
  have hx := Tile.Construction.Take.Address.choice_slot_pos side false false bp rfl rfl _
    (List.getElem_mem hi) hc
  have h8 := (Tile.Construction.Select.ShapeIdx.commit_pos side bp).1
  have hnd : (((Tile.Construction.Family.Select.evenData side).slots false bp).map
      Prod.fst).Nodup := by
    rw [Tile.Construction.Family.Select.evenData_slots side]
    exact (List.nodup_append.mp (Tile.Construction.Select.Select.BF.data_nodup false bp false)).1
  have hi' : i < (((Tile.Construction.Family.Select.evenData side).slots false bp).map
      Prod.fst).length := by
    rw [List.length_map]
    exact hi
  apply (List.getElem?_inj hi' hnd).mp
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi, h8]
  exact congrArg some hx

/-- A semantic TAKE station sits at slot 8. -/
theorem take_slot (role : SelectStationRole) (hodd : role.odd = false) (htake : role.IsTake) :
    role.slot.val = 8 := by
  obtain ⟨-, -, -, -, hb, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names
      role.trace.row.s
    role.trace.row.t role.trace.row.b role.trace.row.bp htake.2
  have key : ∀ (o b : Bool) (i : Nat)
      (hi : i < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side o).slots b
          role.trace.row.bp).length),
      o = false → b = false →
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side o).slots b
          role.trace.row.bp)[i]'hi).2.2 =
        Tile.Construction.Select.Select.Mode.choice → i = 8 := by
    intro o b i hi ho hb' hc
    subst ho; subst hb'
    exact choice_index_eight role.side role.trace.row.bp i hi hc
  exact key role.odd role.trace.row.b role.slot.val role.slot.isLt hodd hb htake.1

/-- The slot-8 tile of an even read-zero SELECT station is its row's rendered
commit tile. -/
theorem choice_tile (role : SelectStationRole) (hodd : role.odd = false)
    (hb : role.trace.row.b = false) (hslot : role.slot.val = 8) :
    role.tile = Tile.Construction.Native.SelectClassifier.renderedCommit role.side false
        role.trace.row.bp
      role.trace.row := by
  have hget := Tile.Construction.Native.SelectClassifier.even_commit_getElem role.side
      role.trace.row.bp
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd =
      Tile.Construction.Family.Select.evenData role.side := by
    rw [hodd]; rfl
  have h8 : ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).slots
      role.trace.row.b
      role.trace.row.bp)[role.slot.val]? =
      some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind role.side false role.trace.row.bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
    rw [hslot, hD, hb]; exact hget
  have hsrc : role.station.sourceSlot =
      ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind role.side false role.trace.row.bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot
    simp only [SelectStationRole.station]
    exact (List.getElem_eq_iff role.slot.isLt).mpr h8
  unfold SelectStationRole.tile Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile
    Tile.Construction.Native.SelectClassifier.renderedCommit
        Tile.Construction.Native.SelectClassifier.renderSelect
    Tile.Construction.Native.SelectClassifier.commitTile
  rw [hsrc]
  simp only [SelectStationRole.station]
  have key : ∀ o : Bool, o = false →
      Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          role.side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell role.side
              (o, l))
            ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side o).tile
              (Tile.Construction.Native.SelectClassifier.commitKind role.side false
                  role.trace.row.bp)
              role.trace.row)) =
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            role.side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell role.side
              (false, l))
            ((Tile.Construction.Native.SelectClassifier.selectData role.side false).tile
              (Tile.Construction.Native.SelectClassifier.commitKind role.side false
                  role.trace.row.bp)
              role.trace.row)) := by
    intro o ho
    subst ho
    rfl
  exact key role.odd hodd

theorem row_mem_select (role : SelectStationRole) (hodd : role.odd = false) :
    role.trace.row ∈ (Tile.Construction.Native.SelectClassifier.selectData role.side
        false).rows := by
  have key : ∀ o : Bool, o = false →
      role.trace.row ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side o).rows →
      role.trace.row ∈ (Tile.Construction.Native.SelectClassifier.selectData role.side
          false).rows := by
    intro o ho h
    subst ho
    exact h
  exact key role.odd hodd role.trace.row_mem

/-- A semantic TAKE station carries a prime TAKE of its side, at every index. -/
theorem take_tile_prime (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) (k : Nat) :
    Tile.Construction.Take.Prime.TakePrime role.side k role.tile := by
  obtain ⟨-, -, -, -, hb, hbp, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names
      role.trace.row.s
    role.trace.row.t role.trace.row.b role.trace.row.bp htake.2
  rw [choice_tile role hodd hb (take_slot role hodd htake), hbp]
  exact (Tile.Construction.Take.PrimeRecognition.takePrime_of_named_row role.side k role.trace.row
    (row_mem_select role hodd) htake.2).2

/-- A write-zero slot-8 station carries a PASS of its side. -/
theorem pass_tile (role : SelectStationRole) (hodd : role.odd = false)
    (hb : role.trace.row.b = false) (hslot : role.slot.val = 8)
    (hbp : role.trace.row.bp = false) :
    Tile.Construction.Native.CommonSelectSourceDecoder.SourceWrite role.side false role.tile := by
  rw [choice_tile role hodd hb hslot, hbp]
  exact Tile.Construction.Select.SkipRows.renderedCommit_sourceWrite_of_rowNames role.side false
      false
    role.trace.row (Tile.Construction.Select.RowNamesTransfer.selectData_skipRowNames role.side
        false role.trace.row
      (row_mem_select role hodd))

/-! ## 2. The claim gate -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The receiver claim gates side `2 + side` in the prime decoder. -/
theorem claim_sideOf (context : ReceiverContext code) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).sideOf
        context.claimTile =
      some (2 + context.side) := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]
  change Tile.Construction.Native.CommonDecoder.sideOf
      (Tile.Construction.Native.CommonRaceSourceDecoder.framedClaim 2 context.side) = _
  exact Tile.Construction.Native.CommonRaceSourceDecoder.sideOf_framedClaim 2 context.side

theorem layout_seedOf (τ : TileType 3 (GluePort String)) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf τ =
      (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).seedOf τ := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl

theorem layout_entry (d : Fin 4) (k : Nat)
    (B : Configuration (Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
      (TileType 3 (GluePort String))) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entry d k B =
      Tile.Construction.Select.Sites.cand code code.tiles.length d k := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl

/-! ## 3. Residuals -/

/-- OPEN, lane (A) (M4 §1 ActualHeadHasBinder; M1/M2 §2.4): the original input
of every actual CD context encodes a SELECT row at the native counter width.
Proved for seed receivers (`Tile.Construction.Take.Auth.seed_sourceEncoded`); for TRAVEL-fed
receivers it is the `hTravel` residual of `first_decode_legality`. -/
def CdInputEncoded (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ (src : (SourceHistory.finite placements run).NonseedOccurrence)
        (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      (ancestry.registration src).source = .receiver context (.cd index) →
      ∃ (p : Nat) (s : Fin 4),
        Tile.Construction.Select.Payload.Encodes code hcode
            (Tile.Construction.Model.Scale.widths code.tiles.length).1
          context.original.bits p s

/-- OPEN, static (M4 §2.4 "the actual earlier advertised PASS stores"; M1/M2
§3.2): the option path of a semantic TAKE station on an encoded word wrote `0` at
every earlier site bit. (A semantic TAKE needs an untaken state, and a site flag
writes its T bit exactly at a semantic TAKE, `flag_step_written`.) -/
def TakeSitesPassed (code : CanonicalTargetCode 2) (hcode : code.Valid) : Prop :=
  ∀ (role : SelectStationRole), role.odd = false → role.IsTake →
    ∀ (p : Nat) (s : Fin 4),
      Tile.Construction.Select.Payload.Encodes code hcode
          (Tile.Construction.Model.Scale.widths code.tiles.length).1 role.word.bits p s →
    ∀ j, Tile.Construction.Select.Sites.siteBit code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1 j <
        role.column.val →
      role.trace.writtenPrefix[Tile.Construction.Select.Sites.siteBit code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1 j]? = some false

/-! ## 4. The decode -/

/-- An exact prime witness in the actual state is a defined representation. -/
theorem represented_of_witness {st : (simulator code hcode hseed).State} {y : Position 2}
    {t : TileType 2 (GluePort code.Label)}
    (w : Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness code hcode hseed st y t) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        y ≠ none := by
  have hR : representation code hcode hseed =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).toRepresentation
          (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [hR]
  intro hnone
  have hdec := w.decode
  change (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).decode
    (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) st.1
      (Tile.Construction.Encoding.GridLayout.slice.embed y)) = none at hnone
  rw [hdec] at hnone
  cases hnone

/-- The context's actual claim is at the decoder centre of its block. -/
theorem centre_present {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    {q : (SourceHistory.finite placements run).NonseedOccurrence} {context : ReceiverContext code}
    (hq : (ancestry.registration q).source = .receiver context .claim) :
    Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) st.1
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
        (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center =
            some context.claimTile ∧
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf
          context.claimTile = none := by
  have hqnode := (ancestry.registration q).node_eq
  rw [hq] at hqnode
  have hqpos : context.centre hcode hseed =
      ((SourceHistory.finite placements run).placement q).position := congrArg Prod.fst hqnode
  have hqtile : context.claimTile =
      ((SourceHistory.finite placements run).placement q).tile := congrArg Prod.snd hqnode
  refine ⟨?_, ?_⟩
  · rw [Blocks.extract_apply, Tile.Construction.Invariant.RootOwnership.layout_center]
    rw [← Tile.Construction.Intake.ReceiverCube.context_centre (hcode := hcode) (hseed := hseed)
        context,
      hqpos, hqtile]
    exact (SourceHistory.finite placements run).nodeAtFinal q
  · rw [layout_seedOf, hqtile]
    exact Tile.Construction.Take.Classification.noSeedCentreBirth code hcode hseed ancestry q

/-- An actual registered SELECT station is present at its position. -/
theorem station_occupied {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    {o : (SourceHistory.finite placements run).NonseedOccurrence} {role : SelectStationRole}
    {choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    (hreg : (ancestry.registration o).source = .selectStation role choice) :
    st.1 role.position = some role.tile := by
  have hnode := (ancestry.registration o).node_eq
  rw [hreg] at hnode
  have hp : role.position = ((SourceHistory.finite placements run).placement o).position :=
    congrArg Prod.fst hnode
  have ht : role.tile = ((SourceHistory.finite placements run).placement o).tile :=
    congrArg Prod.snd hnode
  rw [hp, ht]
  exact (SourceHistory.finite placements run).nodeAtFinal o

/-- The PASS station `j` before an actual TAKE at site `k`. -/
theorem pass_present (pass : TakeSitesPassed code hcode)
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw) (materials :
        SourceMaterial.AuthenticatedMaterials ancestry)
    {o : (SourceHistory.finite placements run).NonseedOccurrence} {role : SelectStationRole}
    {choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    (hreg : (ancestry.registration o).source = .selectStation role choice) (htake : role.IsTake)
    (context : ReceiverContext code)
    (hw : role.word = context.selectWord)
    (hsideIdx : role.side = Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
        (hodd : role.odd = false)
    (hframe : role.frame = context.selectFrame hcode hseed)
    (hz : Tile.Construction.Invariant.FirstDecodeChronology.SiteBitsZero context) {p : Nat}
        {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      role.word.bits p s)
    (k : Nat) (hk : k < Tile.Construction.Select.Sites.siteCount code.tiles.length)
    (hcol : role.column.val =
      Tile.Construction.Select.Sites.siteBit code.tiles.length
          (Tile.Construction.Model.Scale.widths code.tiles.length).1 k)
    (j : Nat) (hj : j < k) :
    ∃ τ, Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) st.1
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
        ((Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station
            (2 + context.side) j) = some τ ∧
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).IsPass
          (2 + context.side) j τ := by
  have hjk := Tile.Construction.Select.Sites.siteBit_strictMono code.tiles.length
    (Tile.Construction.Model.Scale.widths code.tiles.length).1 hj
  have hlenw : role.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5
      code.tiles.length := by
    rw [hw]; exact Tile.Construction.Invariant.FirstDecodeChronology.selectWord_length context
  have hm : role.column.val < Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
    rw [← hlenw]; exact role.column.isLt
  obtain ⟨a1, r1, c1, hanc1, hreg1, hcol1, hlast1, hw1, hs1, ho1, hf1, hpre1⟩ :=
    Tile.Construction.Select.Trace.column_ancestor_trace ancestry o role choice hreg _
      (by rw [hcol]; exact hjk)
  have hzj := hz j (by omega)
    (by rw [Tile.Construction.Invariant.FirstDecodeChronology.selectWord_length]; omega)
  have hb1 : r1.trace.row.b = false := by
    have := Tile.Construction.Invariant.FirstDecodeChronology.station_read (role := r1)
        (w := context.selectWord.bits) _
      (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits (hw1.trans hw)) hcol1
    rw [List.getElem?_eq_getElem
        (by rw [Tile.Construction.Invariant.FirstDecodeChronology.selectWord_length]; omega),
      hzj] at this
    exact (Option.some.inj this).symm
  have hodd1 : r1.odd = false := ho1.trans hodd
  have hlen8 : 8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r1.side r1.odd).slots
      r1.trace.row.b
      r1.trace.row.bp).length := by
    have key : ∀ (o b : Bool), o = false → b = false →
        8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r1.side o).slots b
            r1.trace.row.bp).length := by
      intro o b ho hb
      subst ho; subst hb
      exact (List.getElem?_eq_some_iff.mp
        (Tile.Construction.Native.SelectClassifier.even_commit_getElem r1.side r1.trace.row.bp)).1
    exact key _ _ hodd1 hb1
  obtain ⟨a2, r2, c2, hanc2, hreg2, hcol2, hslot2, hw2, hs2, ho2, hf2, -, hrow2⟩ :=
    Tile.Construction.Select.Trace.slot_ancestor_trace ancestry a1 r1 c1 hreg1 8 (by omega)
  have hb2 : r2.trace.row.b = false := by
    have := Tile.Construction.Invariant.FirstDecodeChronology.station_read (role := r2)
        (w := context.selectWord.bits) _
      (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits
          (hw2.trans (hw1.trans hw)))
      (hcol2.trans hcol1)
    rw [List.getElem?_eq_getElem
        (by rw [Tile.Construction.Invariant.FirstDecodeChronology.selectWord_length]; omega),
      hzj] at this
    exact (Option.some.inj this).symm
  have hodd2 : r2.odd = false := ho2.trans hodd1
  have hloc2 := Tile.Construction.Invariant.StationCell.commit_slot_eight r2 hodd2 hb2 hslot2
  have hm2 : r2.column.val < Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
    rw [hcol2, hcol1]; omega
  have hbp2 : r2.trace.row.bp = false := by
    have hwr := Tile.Construction.Select.Trace.written_of_column_ancestor hpre1
    rw [hcol1, pass role hodd htake p s hEnc j (by rw [hcol]; exact hjk)] at hwr
    rw [hrow2 hodd1 hb1 (le_refl 8)]
    exact (Option.some.inj hwr).symm
  have hpos2 := Tile.Construction.Invariant.StationCell.commit_position hcode hseed context r2
    (hf2.trans (hf1.trans hframe)) hloc2 hm2
  rw [hcol2, hcol1] at hpos2
  refine ⟨r2.tile, ?_, ?_⟩
  · rw [Blocks.extract_apply, Tile.Construction.Invariant.RootOwnership.layout_station]
    change st.1 (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      (Tile.Construction.Model.Repr.blockOff code.tiles.length
        (Tile.Construction.Select.Sites.rotQn (2 + context.side : Fin 4)
          (Tile.Construction.Invariant.StationCell.commitCell code.tiles.length
            (Tile.Construction.Select.Sites.siteBit code.tiles.length
                (Tile.Construction.Model.Scale.widths code.tiles.length).1 j))))) = _
    rw [← hpos2]
    exact station_occupied ancestry hreg2
  · rw [Tile.Construction.Platform.Construction.pass_iff]
    have hs2' : r2.side = Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side) :=
      hs2.trans (hs1.trans hsideIdx)
    rw [← hs2']
    exact pass_tile r2 hodd2 hb2 hslot2 hbp2

/-- **An actual semantic TAKE decodes its sender**, from lane (A)'s input
encoding and the earlier PASS stores. -/
theorem noTakeBeforeDecode_of (enc : CdInputEncoded code hcode hseed)
    (pass : TakeSitesPassed code hcode) :
    Tile.Construction.Progress.CaseEntry.NoTakeBeforeDecode code hcode hseed := by
  classical
  intro st placements run raw ancestry materials o role choice hreg htake
  obtain ⟨src, context, index, -, hsrc, hw, hs, hodd, hframe⟩ :=
    select_station_ancestor ancestry o role choice hreg
  obtain ⟨p, s, hEnc⟩ := enc st placements run raw ancestry materials src context index hsrc
  have hEnc' : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      role.word.bits p s := by
    rw [hw]
    exact Tile.Construction.Prefix.q6Run_head_encodes code hcode _ context.original.bits p s hEnc
  have hsideIdx : role.side = Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side) := by
    rw [hs]; rfl
  obtain ⟨k, hk, hcol, t, hcand, -⟩ :=
    Tile.Construction.Invariant.StationTake.station_take_candidate code hcode role hodd htake
        (2 + context.side)
      hsideIdx _ p s hEnc' (2 + context.side)
  have hrecv : role.word.sender = context.receiver := by rw [hw]; rfl
  rw [hrecv]
  obtain ⟨q, hq⟩ := Tile.Construction.Progress.CaseClaimNoEntry.retCd_own_claim ancestry hsrc
      (Or.inl trivial)
  obtain ⟨hcentre, hnonseed⟩ := centre_present ancestry hq
  have hbound : k < (Tile.Construction.Platform.Construction.layout code hcode hseed 0
      []).entryCount
      (2 + context.side) := by
    rw [Tile.Construction.Invariant.RootOwnership.layout_entryCount]; exact hk
  have htakePos := Tile.Construction.Take.Address.take_position hcode hseed context role hodd hframe
      htake k hk
    hcol
  have htakePresent : Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      st.1
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      ((Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station
          (2 + context.side) k) =
        some role.tile := by
    rw [Blocks.extract_apply, Tile.Construction.Invariant.RootOwnership.layout_station, ← htakePos]
    exact station_occupied ancestry hreg
  have htakeClass : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).IsTake
      (2 + context.side) k
      role.tile := by
    rw [Tile.Construction.Platform.Construction.take_iff, ← hsideIdx]
    exact take_tile_prime role hodd htake k
  have hz := Tile.Construction.Take.Auth.siteBitsZero_of_encodes code hcode context hEnc
  have hpass := fun j : Fin k => pass_present pass ancestry materials hreg htake context hw hsideIdx
    hodd hframe hz hEnc' k hk hcol j.val j.isLt
  have hentry : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entry
      (2 + context.side) k
      (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) st.1
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)) = some t := by
    rw [layout_entry]; exact hcand
  exact represented_of_witness (.commit context.claimTile hcentre hnonseed (2 + context.side) k
    (claim_sideOf context) hbound role.tile htakePresent htakeClass
    (fun j => Classical.choose (hpass j)) (fun j => (Classical.choose_spec (hpass j)).1)
    (fun j => (Classical.choose_spec (hpass j)).2) hentry)

#print axioms choice_index_eight
#print axioms take_slot
#print axioms choice_tile
#print axioms row_mem_select
#print axioms take_tile_prime
#print axioms pass_tile
#print axioms claim_sideOf
#print axioms layout_seedOf
#print axioms layout_entry
#print axioms represented_of_witness
#print axioms centre_present
#print axioms station_occupied
#print axioms pass_present
#print axioms noTakeBeforeDecode_of

end
end Tile.Construction.Take.Decode
