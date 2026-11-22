/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Lift.LftCopyReceiver
import Tile.Construction.Passes.Lift.CopyHandoffSeams
import Tile.Construction.Passes.Lift.CopyStripWriters
import Tile.Construction.Head.EvenOutRegistration
import Tile.Construction.Passes.Tdm.RouteRegistration
import Tile.Construction.Travel.HandoffSeams
import Tile.Construction.Travel.CopyTravelSeam

/-! Original whole-pass LIFT1/COPY source registration. The actual source
index is split into a station block or the emitted keyed route. Source
prefix cells and literal strip needs provide the local occupied cut. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Lift.LftCopyRegistration
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.PredCell
open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

private def framed (turn : Fin 4) (moves : List StringMove) : List StringMove :=
  moves.map fun m => (m.1,plainTile turn m.2)

end Tile.Construction.Passes.Lift.LftCopyRegistration
namespace Tile.Construction.Passes.Lift.LftCopyRegistration.Coordinates
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.PredCell
open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

open Tile.Construction.Travel.TrvStationOrient (rot)

/-- Direction pullback changes coordinates only: every original label and
all six faces of the same candidate tile remain present. -/
private def pull (turn : Fin 4) (tile : PhysicalTile 3 String) : PhysicalTile 3 String :=
  fun d => tile (rot turn d)

private theorem pull_injective (turn : Fin 4) : Function.Injective (pull turn) := by
  intro a b equal
  funext d
  have h:=congrFun equal ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow turn.val)).symm d)
  simpa only [pull,rot,Equiv.apply_symm_apply] using h

private theorem opposite (turn : Fin 4) (d : Direction 3) :
    rot turn d.opposite=(rot turn d).opposite :=
  QuarterTurn.rotateDirection_opposite _ d

/-- The auxiliary system uses precisely the image of the current inventory,
with its original glue. Its one-tile seed is irrelevant to local fibres. -/
private noncomputable def system (S : System 3 String) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet) : System 3 String :=
  Tile.Construction.Travel.TdnJ.oneTileSystem S.glue (S.tileSet.image (pull turn))
    (pull turn anchor) (Finset.mem_image.mpr ⟨anchor,member,rfl⟩)

private theorem incoming (S : System 3 String) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (a u : PhysicalTile 3 String) (d : Direction 3) :
    pull turn u ∈ incomingTiles (system S turn anchor member) (pull turn a) d ↔
      u ∈ incomingTiles S a (rot turn d) := by
  simp only [mem_incomingTiles,system,Tile.Construction.Travel.TdnJ.oneTileSystem,Finset.mem_image]
  constructor
  · rintro ⟨⟨v,hv,equal⟩,positive⟩
    have same:=pull_injective turn equal
    subst v
    refine ⟨hv,?_⟩
    simpa only [pull,opposite] using positive
  · rintro ⟨hu,positive⟩
    refine ⟨⟨u,hu,rfl⟩,?_⟩
    simpa only [pull,opposite] using positive

private theorem singleton (S : System 3 String) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (a b : PhysicalTile 3 String) (d : Direction 3) :
    incomingTiles (system S turn anchor member) (pull turn a) d={pull turn b} ↔
      incomingTiles S a (rot turn d)={b} := by
  constructor
  · intro native
    ext u
    constructor
    · intro hu
      have h:=(incoming S turn anchor member a u d).mpr hu
      rw [native,Finset.mem_singleton] at h
      exact Finset.mem_singleton.mpr (pull_injective turn h)
    · intro hu
      have same:=Finset.mem_singleton.mp hu
      subst u
      apply (incoming S turn anchor member a b d).mp
      rw [native]
      exact Finset.mem_singleton_self _
  · intro world
    ext v
    constructor
    · intro hv
      obtain ⟨stock,_⟩ := mem_incomingTiles.mp hv
      change v ∈ S.tileSet.image (pull turn) at stock
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp stock
      have h:=(incoming S turn anchor member a u d).mp hv
      rw [world,Finset.mem_singleton] at h
      subst u
      exact Finset.mem_singleton_self _
    · intro hv
      rw [Finset.mem_singleton] at hv
      subst v
      apply (incoming S turn anchor member a b d).mpr
      rw [world]
      exact Finset.mem_singleton_self _

private theorem empty (S : System 3 String) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (a : PhysicalTile 3 String) (d : Direction 3) :
    incomingTiles (system S turn anchor member) (pull turn a) d=∅ ↔
      incomingTiles S a (rot turn d)=∅ := by
  constructor
  · intro native
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have h:=(incoming S turn anchor member a u d).mpr hu
    rw [native] at h
    exact (Finset.notMem_empty _ h)
  · intro world
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨stock,_⟩ := mem_incomingTiles.mp hv
    change v ∈ S.tileSet.image (pull turn) at stock
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp stock
    have h:=(incoming S turn anchor member a u d).mp hv
    rw [world] at h
    exact (Finset.notMem_empty _ h)

/-- Transfer a native step back to the original system. The inventory is
not assumed rotation closed; the same full candidate is pulled both ways. -/
private theorem step_to_world (S : System 3 String) (frame : NativeFrame)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (B : Finset (Position 3)) (pred : Position 3) (a b : StringMove)
    (step : Tile.Construction.Passes.Out.BtermLiftJ.GoodStep (system S frame.turn anchor member) B
        pred
      (a.1,pull frame.turn a.2) (b.1,pull frame.turn b.2)) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodStep S (B.image frame.place) (frame.place pred)
      (frame.place a.1,a.2) (frame.place b.1,b.2) := by
  obtain ⟨out,edge,receivers,other⟩ := step
  refine ⟨rot frame.turn out,?_,(singleton S frame.turn anchor member a.2 b.2 out).mp receivers,?_⟩
  · change nbr (frame.place a.1) (Tile.Construction.Family.OwnedFrame.turnJ frame.turn
      out)=frame.place b.1
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,edge]
  · intro e different
    let d:=(Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow frame.turn.val)).symm e
    have direction : rot frame.turn d=e:=Equiv.apply_symm_apply _ e
    have notOut : d≠out:=by intro h; apply different; rw [←direction,h]
    rcases other d notOut with prior | blocked | blank
    · left
      rw [←direction]
      change nbr (frame.place a.1) (Tile.Construction.Family.OwnedFrame.turnJ frame.turn d)=_
      rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,prior]
    · right;left
      rw [←direction]
      change nbr (frame.place a.1) (Tile.Construction.Family.OwnedFrame.turnJ frame.turn d) ∈ _
      rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
      exact Finset.mem_image.mpr ⟨_,blocked,rfl⟩
    · right;right
      rw [←direction]
      exact (empty S frame.turn anchor member a.2 d).mp blank

end Tile.Construction.Passes.Lift.LftCopyRegistration.Coordinates
namespace Tile.Construction.Passes.Lift.LftCopyRegistration
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.PredCell
open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

end Tile.Construction.Passes.Lift.LftCopyRegistration
namespace Tile.Construction.Passes.Lift.LftCopyRegistration.StationGeometry
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.PredCell
open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

open Tile.Construction.Passes.Lift.Lift1J (Parity Ent ents tag spellG spellG2 inLab relabel)
open Tile.Construction.Passes.Lift.Lft1Control (State)
open Tile.Construction.Travel.TrvStationOrient (rot)

/-- A whole-stock singleton query is transported into the literal native
coordinate image. The original candidate and the original glue are fixed. -/
private theorem receiver (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (a b : PhysicalTile 3 String) (d : Direction 3) (label : String)
    (face : a d=some label)
    (fibre : Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        (rot turn d.opposite)
      (some (Tile.Construction.Frames.Frozen.label turn label))={plainTile turn b}) :
    incomingTiles (Coordinates.system S turn anchor member)
      (Coordinates.pull turn (plainTile turn a)) d =
      {Coordinates.pull turn (plainTile turn b)} := by
  apply (Coordinates.singleton S turn anchor member _ _ d).mpr
  have rendered : plainTile turn a (rot turn d)=some
      (Tile.Construction.Frames.Frozen.label turn label) := by
    rw [plainTile_eq,Tile.Construction.Frames.Frozen.tile_apply]
    simp only [rot,Equiv.symm_apply_apply,face,Option.map_some]
  rw [Tile.Construction.Family.Inventory.incomingTiles_eq_fibre
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory S stock
    (fun label => by rw [glue]; exact Nat.zero_lt_succ 0) _ _ _ rendered,
    ← Coordinates.opposite]
  exact fibre

private theorem blank (S : System 3 String) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (a : PhysicalTile 3 String) (d : Direction 3) (face : a d=none) :
    incomingTiles (Coordinates.system S turn anchor member)
      (Coordinates.pull turn (plainTile turn a)) d = ∅ := by
  apply (Coordinates.empty S turn anchor member _ d).mpr
  apply Tile.Construction.Family.Inventory.incomingTiles_eq_empty
  rw [plainTile_eq,Tile.Construction.Frames.Frozen.tile_apply]
  simp only [rot,Equiv.symm_apply_apply,face,Option.map_none]

/-- The original station check can now use the full installed receiver at
its designated next input, without a global reference-system law. -/
private theorem lift_next (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (p : Parity) (state : State) (bit : Bool) (a b : Ent)
    (next : b ∈ ents p bit (Tile.Construction.Passes.Lift.Lft1Control.written state bit))
    (face : a.t b.ind.opposite=some (inLab b)) :
    incomingTiles (Coordinates.system S turn anchor member)
      (Coordinates.pull turn
          (plainTile turn (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p state bit a)))
      b.ind.opposite =
      {Coordinates.pull turn
          (plainTile turn (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p state bit
          b))} := by
  apply receiver S stock glue turn anchor member _ _ _
    (spellG (tag p state bit (inLab b)))
  · simp only [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile,relabel,face,Option.map_some,
      Tile.Construction.Passes.Lift.Lift1J.spellG_tag]
  · simpa only [Direction.opposite_opposite,plainTile_eq] using
      Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_station p state bit b
          next turn

private theorem copy_next (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (p : Parity) (pass : Fin 2) (mode bit : Bool) (a b : Ent)
    (next : b ∈ ents p bit bit) (face : a.t b.ind.opposite=some (inLab b)) :
    incomingTiles (Coordinates.system S turn anchor member)
      (Coordinates.pull turn (plainTile turn
        (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass mode bit a)))
            b.ind.opposite =
      {Coordinates.pull turn (plainTile turn
        (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass mode bit b))} := by
  apply receiver S stock glue turn anchor member _ _ _
    (spellG2 pass mode (tag p Tile.Construction.Passes.Lift.CopyFamily.identityState bit (inLab b)))
  · simp only [Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile,relabel,face,
      Option.map_some]
  · simpa only [Direction.opposite_opposite,plainTile_eq] using
      Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_station p pass mode bit b
          next turn

/-- All original station states and both read/write shapes are retained.
The final exit is supplied at the actual source handoff rather than through
an artificial one-face reset tile. -/
private theorem lift_good (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (p : Parity) (state : State) (bit final : Bool) (exit : PhysicalTile 3 String)
    (exitReceiver : ∀ en ∈ ents p bit (Tile.Construction.Passes.Lift.Lft1Control.written state bit),
      Tile.Construction.Passes.Lift.Lift1J.exitDir final≠en.ind →
      en.t (Tile.Construction.Passes.Lift.Lift1J.exitDir final)=some
          (Tile.Construction.Passes.Lift.Lift1J.exitLab final) →
      incomingTiles (Coordinates.system S turn anchor member)
        (Coordinates.pull turn
            (plainTile turn (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p state bit
            en)))
        (Tile.Construction.Passes.Lift.Lift1J.exitDir final) =
            {Coordinates.pull turn (plainTile turn exit)}) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute (Coordinates.system S turn anchor member)
      (Tile.Construction.Passes.Lift.Lift1J.guardSet bit final)
          (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC)
      ((ents p bit (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).map
        (fun en => (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
          Coordinates.pull turn
              (plainTile turn (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p state bit
              en)))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Lift.Lift1J.exitCell
          final),Coordinates.pull turn (plainTile turn exit))]) := by
  apply Tile.Construction.Passes.Lift.Lift1J.good_of_ck (p:=p) (b:=bit) (final:=final)
  · intro a ha b hb different face
    exact lift_next S stock glue turn anchor member p state bit a b hb face
  · intro a ha d different face
    apply blank S turn anchor member
    simp only [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile,relabel,face,Option.map_none]
  · exact exitReceiver
  · intro x hx;exact hx
  · exact (Tile.Construction.Passes.Lift.Lift1J.allShapes p bit
      (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).ck final

private theorem copy_good (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (p : Parity) (pass : Fin 2) (mode bit final : Bool) (exit : PhysicalTile 3 String)
    (exitReceiver : ∀ en ∈ ents p bit bit,
      Tile.Construction.Passes.Lift.Lift1J.exitDir final≠en.ind →
      en.t (Tile.Construction.Passes.Lift.Lift1J.exitDir final)=some
          (Tile.Construction.Passes.Lift.Lift1J.exitLab final) →
      incomingTiles (Coordinates.system S turn anchor member)
        (Coordinates.pull turn
            (plainTile turn (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass
            mode bit en)))
        (Tile.Construction.Passes.Lift.Lift1J.exitDir final) =
            {Coordinates.pull turn (plainTile turn exit)}) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute (Coordinates.system S turn anchor member)
      (Tile.Construction.Passes.Lift.Lift1J.guardSet bit final)
          (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC)
      ((ents p bit bit).map
        (fun en => (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
          Coordinates.pull turn
              (plainTile turn (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass
              mode bit en)))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Lift.Lift1J.exitCell
          final),Coordinates.pull turn (plainTile turn exit))]) := by
  apply Tile.Construction.Passes.Lift.Lift1J.good_of_ck (p:=p) (b:=bit) (final:=final)
  · intro a ha b hb different face
    exact copy_next S stock glue turn anchor member p pass mode bit a b hb face
  · intro a ha d different face
    apply blank S turn anchor member
    simp only [Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile,relabel,face,
        Option.map_none]
  · exact exitReceiver
  · intro x hx;exact hx
  · exact (Tile.Construction.Passes.Lift.Lift1J.allShapes p bit bit).ck final

end Tile.Construction.Passes.Lift.LftCopyRegistration.StationGeometry
namespace Tile.Construction.Passes.Lift.LftCopyRegistration
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.PredCell
open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

/-- The original annotation records the actual preceding cell; its first
input direction follows from that cell and the checked first coordinate. -/
private theorem annotated_head (pred : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (moves : List Tile.Construction.Passes.Lift.Lift1J.MoveL)
        (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (head : (Tile.Construction.Passes.Lift.Lift1J.annotate pred moves).head?=some en) :
    en.ind=Tile.Construction.Passes.Lift.Lift1J.dirTo en.c pred := by
  cases moves with
  | nil => cases head
  | cons m rest =>
    simp only [Tile.Construction.Passes.Lift.Lift1J.annotate,List.head?_cons,Option.some.injEq]
        at head
    subst en
    rfl

private theorem station_head_input (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (head :
        (Tile.Construction.Passes.Lift.Lift1J.ents p b w).head?=some en)
    (cell : en.c=(-1,1,1)) : en.ind=Tile.Checker.TreeStock.zm := by
  have h:=annotated_head Tile.Construction.Passes.Lift.Lift1J.parentC
      (Tile.Construction.Passes.Lift.Lift1J.stationL p b w) en head
  rw [cell] at h
  exact h.trans (by decide)

/-- The next station LU is a genuine installed full tile for every original
semantic state. No one-face reference tile is inserted into the stock. -/
private theorem lift_lu_fibre (turn : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (state : Tile.Construction.Passes.Lift.Lft1Control.State) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Travel.TrvStationOrient.rot turn Tile.Checker.TreeStock.zm)
      (some
          (Tile.Construction.Frames.Frozen.label turn
          (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell (.lo p state 3)))) =
      {plainTile turn (Tile.Construction.Passes.Lift.Lft1Reader.readerTile p state false .lu)} := by
  obtain ⟨en,head,cell,tile⟩ :=
    (Tile.Construction.Passes.Lift.Lift1J.allShapes p false
        (Tile.Construction.Passes.Lift.Lft1Control.written state false)).head
  have direction:=station_head_input p false _ en head cell
  have label : Tile.Construction.Passes.Lift.Lift1J.spellG
      (Tile.Construction.Passes.Lift.Lift1J.tag p state false
      (Tile.Construction.Passes.Lift.Lift1J.inLab en))=
      Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell (.lo p state 3) := by
    rw [Tile.Construction.Passes.Lift.Lift1J.inLab,tile,direction]
    rfl
  have full : Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p state false en=
      Tile.Construction.Passes.Lift.Lft1Reader.readerTile p state false .lu := by
    rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile,tile,
        Tile.Construction.Passes.Lift.Lift1J.readerTile_eq]
  have h:=Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_station p state false
      en
    (List.mem_of_mem_head? head) turn
  rw [direction,label,full,←plainTile_eq] at h
  exact h

private theorem copy_lu_fibre (turn : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (pass : Fin 2) (mode : Bool) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Travel.TrvStationOrient.rot turn Tile.Checker.TreeStock.zm)
      (some
          (Tile.Construction.Frames.Frozen.label turn
          (Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mode
        (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
            (.lo p Tile.Construction.Passes.Lift.CopyFamily.identityState 3))))) =
      {plainTile turn (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mode)} := by
  obtain ⟨en,head,cell,tile⟩ := (Tile.Construction.Passes.Lift.Lift1J.allShapes p false false).head
  have direction:=station_head_input p false false en head cell
  have label : Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode
      (Tile.Construction.Passes.Lift.Lift1J.tag p
          Tile.Construction.Passes.Lift.CopyFamily.identityState false
          (Tile.Construction.Passes.Lift.Lift1J.inLab en))=
      Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mode
        (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
            (.lo p Tile.Construction.Passes.Lift.CopyFamily.identityState 3)) := by
    rw [Tile.Construction.Passes.Lift.Lift1J.inLab,tile,direction]
    rfl
  have full : Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass mode false en=
      Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mode := by
    rw [Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile,tile]
    rfl
  have h:=Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_station p pass mode
      false en
    (List.mem_of_mem_head? head) turn
  rw [direction,label,full,←plainTile_eq] at h
  exact h

/-- A nonterminal original LIFT1 station ends at the next state's genuine
full LU, including all its output faces. -/
private theorem lift_nonfinal_good (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (state :
        Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute (Coordinates.system S turn anchor member)
      (Tile.Construction.Passes.Lift.Lift1J.guardSet bit false)
          (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC)
      ((Tile.Construction.Passes.Lift.Lift1J.ents p bit
          (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).map
        (fun en => (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
          Coordinates.pull turn
              (plainTile turn (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p state bit
              en)))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1),Coordinates.pull turn
        (plainTile turn (Tile.Construction.Passes.Lift.Lft1Reader.readerTile p
            (Tile.Construction.Passes.Lift.Lft1Control.step state bit) false .lu)))]) := by
  apply StationGeometry.lift_good S stock glue turn anchor member p state bit false
  intro en hen different face
  apply StationGeometry.receiver S stock glue turn anchor member _ _ _
    (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
        (.lo p (Tile.Construction.Passes.Lift.Lft1Control.step state bit) 3))
  · change en.t Tile.Checker.TreeStock.zp=some (.lo true 3) at face
    simp only [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile,
        Tile.Construction.Passes.Lift.Lift1J.relabel,Tile.Construction.Passes.Lift.Lift1J.exitDir,
      Bool.false_eq_true,if_false,if_true,face,Option.map_some]
    rfl
  · exact lift_lu_fibre turn p (Tile.Construction.Passes.Lift.Lft1Control.step state bit)

private theorem copy_nonfinal_good (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2) (mode bit : Bool) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute (Coordinates.system S turn anchor member)
      (Tile.Construction.Passes.Lift.Lift1J.guardSet bit false)
          (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC)
      ((Tile.Construction.Passes.Lift.Lift1J.ents p bit bit).map
        (fun en => (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
          Coordinates.pull turn (plainTile turn
            (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass mode bit en)))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1),Coordinates.pull turn
        (plainTile turn (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mode)))]) := by
  apply StationGeometry.copy_good S stock glue turn anchor member p pass mode bit false
  intro en hen different face
  apply StationGeometry.receiver S stock glue turn anchor member _ _ _
    (Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mode
      (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
          (.lo p Tile.Construction.Passes.Lift.CopyFamily.identityState 3)))
  · change en.t Tile.Checker.TreeStock.zp=some (.lo true 3) at face
    simp only [Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile,
        Tile.Construction.Passes.Lift.Lift1J.relabel,Tile.Construction.Passes.Lift.Lift1J.exitDir,
      Bool.false_eq_true,if_false,if_true,face,Option.map_some]
    change some (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode
      (Tile.Construction.Passes.Lift.Lift1J.tag p
          Tile.Construction.Passes.Lift.CopyFamily.identityState bit (.lo true 3)))=_
    simp only [Tile.Construction.Passes.Lift.Lift1J.tag,Tile.Construction.Passes.Lift.Lift1J.tag',
        Tile.Construction.Passes.Lift.CopyFamily.identity_step]
    rfl
  · exact copy_lu_fibre turn p pass mode

private theorem tail_head_member :
    Tile.Construction.Passes.Lift.Lift1RouteJ.headE Tile.Construction.Passes.Lift.Lift1RouteJ.eT ∈
        Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE := by
  have first : Tile.Construction.Passes.Lift.Lift1RouteJ.headE
              Tile.Construction.Passes.Lift.Lift1RouteJ.eT ∈
              Tile.Construction.Passes.Lift.Lift1RouteJ.eT := by
    cases shape : Tile.Construction.Passes.Lift.Lift1RouteJ.eT with
    | nil => exact (Tile.Construction.Passes.Lift.Lift1RouteJ.eT_ne shape).elim
    | cons a rest => simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.headE,shape,
        List.headD_cons,List.mem_cons_self]
  simp only [Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE,List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl first)))

private theorem tail_head_data :
    (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
        Tile.Construction.Passes.Lift.Lift1RouteJ.eT).ind=Tile.Checker.TreeStock.ym ∧
      Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR
          (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
          Tile.Construction.Passes.Lift.Lift1RouteJ.eT)=.resetStart := by
  constructor <;> rfl

private theorem lift_tail_fibre (turn : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Travel.TrvStationOrient.rot turn Tile.Checker.TreeStock.ym)
      (some
          (Tile.Construction.Frames.Frozen.label turn
          (Tile.Construction.Passes.Lift.Lft1Route.resetStart p key))) =
      {plainTile turn (Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p key
        (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
            Tile.Construction.Passes.Lift.Lift1RouteJ.eT))} := by
  have h:=Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_route p key _
      tail_head_member turn
  rw [tail_head_data.1,tail_head_data.2,←plainTile_eq] at h
  exact h

private theorem copy_tail_fibre (turn : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (pass : Fin 2) (mode : Bool) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Travel.TrvStationOrient.rot turn Tile.Checker.TreeStock.ym)
      (some (Tile.Construction.Frames.Frozen.label turn
        (Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mode
            (Tile.Construction.Passes.Lift.Lft1Route.resetStart p .D)))) =
      {plainTile turn (Tile.Construction.Passes.Lift.LftCopyGrammar.copyRouteTile p pass mode
        (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
            Tile.Construction.Passes.Lift.Lift1RouteJ.eT))} := by
  have h:=Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_route p pass mode _
      tail_head_member turn
  rw [tail_head_data.1,tail_head_data.2,←plainTile_eq] at h
  exact h

/-- Productive final control comes from the retained source key. The real
keyed-route head replaces only the unused reference reset stand-in. -/
private theorem lift_final_good (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (state :
        Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Tile.Construction.Passes.Lift.Lft1Control.step state bit)=some key) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute (Coordinates.system S turn anchor member)
      (Tile.Construction.Passes.Lift.Lift1J.guardSet bit true)
          (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC)
      ((Tile.Construction.Passes.Lift.Lift1J.ents p bit
          (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).map
        (fun en => (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
          Coordinates.pull turn
              (plainTile turn (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p state bit
              en)))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (31,2,0),Coordinates.pull turn
        (plainTile turn (Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p key
          (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
              Tile.Construction.Passes.Lift.Lift1RouteJ.eT))))]) := by
  apply StationGeometry.lift_good S stock glue turn anchor member p state bit true
  intro en hen different face
  apply StationGeometry.receiver S stock glue turn anchor member _ _ _
    (Tile.Construction.Passes.Lift.Lft1Route.resetStart p key)
  · change en.t Tile.Checker.TreeStock.yp=some .reset at face
    simp only [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile,
        Tile.Construction.Passes.Lift.Lift1J.relabel,Tile.Construction.Passes.Lift.Lift1J.exitDir,
      Bool.false_eq_true,if_false,if_true,face,Option.map_some]
    change some (Tile.Construction.Passes.Lift.Lift1J.spellG
        (.rdr p (Tile.Construction.Passes.Lift.Lft1Control.step state bit) .reset))=_
    rw [Tile.Construction.Passes.Lift.Lift1J.final_reset_spell p _ key live]
  · exact lift_tail_fibre turn p key

private theorem copy_final_good (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2) (mode bit : Bool) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute (Coordinates.system S turn anchor member)
      (Tile.Construction.Passes.Lift.Lift1J.guardSet bit true)
          (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC)
      ((Tile.Construction.Passes.Lift.Lift1J.ents p bit bit).map
        (fun en => (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
          Coordinates.pull turn (plainTile turn
            (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass mode bit en)))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (31,2,0),Coordinates.pull turn
        (plainTile turn (Tile.Construction.Passes.Lift.LftCopyGrammar.copyRouteTile p pass mode
          (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
              Tile.Construction.Passes.Lift.Lift1RouteJ.eT))))]) := by
  apply StationGeometry.copy_good S stock glue turn anchor member p pass mode bit true
  intro en hen different face
  apply StationGeometry.receiver S stock glue turn anchor member _ _ _
    (Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mode
        (Tile.Construction.Passes.Lift.Lft1Route.resetStart p .D))
  · change en.t Tile.Checker.TreeStock.yp=some .reset at face
    simp only [Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile,
        Tile.Construction.Passes.Lift.Lift1J.relabel,Tile.Construction.Passes.Lift.Lift1J.exitDir,
      Bool.false_eq_true,if_false,if_true,face,Option.map_some]
    change some (Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mode
      (Tile.Construction.Passes.Lift.Lift1J.spellG (.rdr p
          (Tile.Construction.Passes.Lift.Lft1Control.step
          Tile.Construction.Passes.Lift.CopyFamily.identityState bit) .reset)))=_
    rw [Tile.Construction.Passes.Lift.CopyFamily.identity_step,
      Tile.Construction.Passes.Lift.Lift1J.final_reset_spell p _ .D
          Tile.Construction.Passes.Lift.PaintLiftCopy.identity_key]
  · exact copy_tail_fibre turn p pass mode

end Tile.Construction.Passes.Lift.LftCopyRegistration
namespace Tile.Construction.Passes.Lift.LftCopyRegistration.RouteGeometry
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.PredCell
open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

open Tile.Construction.Passes.Lift.Lift1RouteJ
open Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership (actualE)

private theorem all_entries (en : EntR) (member : en ∈ allE) :
    en ∈ actualE ∨ en=luE := by
  have split : allE=actualE++[luE] := by
    simp only [allE,actualE,List.append_assoc]
  simpa only [split,List.mem_append,List.mem_singleton] using member

private theorem actual_not_launch (en : EntR) (member : en ∈ actualE) :
    inLabR en≠.launch := by
  have nodup:=nodup_all
  have split : allE=actualE++[luE] := by
    simp only [allE,actualE,List.append_assoc]
  rw [split,List.map_append,List.map_singleton] at nodup
  intro equal
  have separate:=(List.nodup_append.mp nodup).2.2
  exact separate _ (List.mem_map_of_mem member) _ (List.mem_singleton_self _)
    (by change inLabR en=.launch;exact equal)

private theorem actual_not_lu (en : EntR) (member : en ∈ actualE) : en.t≠luTileR := by
  intro equal
  have all : en ∈ allE := by
    have split : allE=actualE++[luE] := by
      simp only [allE,actualE,List.append_assoc]
    rw [split]
    exact List.mem_append_left _ member
  have incoming:=inFaceR en (faces_all en all).1
  have direction : en.ind=Tile.Checker.TreeStock.zm := by
    by_contra different
    rw [equal] at incoming
    simp only [luTileR,if_neg different] at incoming
    cases incoming
  apply actual_not_launch en member
  rw [inLabR,equal,direction]
  rfl

/-- Only the prospective terminal reference tile is replaced. Every emitted
producer keeps its original full source tile and all blank faces. -/
private noncomputable def tileMap (turn : Fin 4) (spell : LR → String)
    (terminal : PhysicalTile 3 String) (t : PhysicalTile 3 LR) : PhysicalTile 3 String :=
  Coordinates.pull turn (plainTile turn (if t=luTileR then
      terminal else Tile.Construction.Passes.Lift.Lift1J.relabel spell t))

private theorem map_actual (turn : Fin 4) (spell : LR → String)
    (terminal : PhysicalTile 3 String) (en : EntR) (member : en ∈ actualE) :
    tileMap turn spell terminal en.t=
      Coordinates.pull turn (plainTile turn (Tile.Construction.Passes.Lift.Lift1J.relabel spell
          en.t)) := by
  rw [tileMap,if_neg (actual_not_lu en member)]

/-- Original block annotation identifies an arbitrary full-tile map on the
actual emitted route. This is the existing source map proof, with no
restriction to a relabeling and no stock evaluation. -/
private theorem routeM_map (M : PhysicalTile 3 LR → PhysicalTile 3 String) (n : Nat) :
    routeM M n=(routeR n).map (fun m => (m.1,M m.2)) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),M luTileR)] := by
  have tail : eT.map (mvS M (sh32 ((n:Int)-1)))=
      (TR.map (txR (32*(n:Int)-32))).map (fun m => (m.1,M m.2)) := by
    rw [show 32*(n:Int)-32=32*((n:Int)-1) by ring,
      show eT=annotateR (31,1,0) TR from rfl,annotateR_mvS]
  have segments : segG eLo eW M n n=
      ((List.range n).reverse.flatMap (fun i =>
        (LoR (decide (i+1=n))++WR).map (txR (32*(i:Int))))).map
          (fun m => (m.1,M m.2)) := by
    rw [List.map_flatMap]
    simp only [segG]
    congr 1
    funext i
    rw [List.map_append,List.map_append,
      show eLo (decide (i+1=n))=annotateR (31,8,5) (LoR (decide (i+1=n))) from rfl,
      show eW=annotateR (30,8,5) WR from rfl,
      annotateR_mvS,annotateR_mvS,List.map_append]
  have head : headM M=HR.map (fun m => (m.1,M m.2)) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),M luTileR)] := by
    simp only [headM,List.map_append,List.map_cons,List.map_nil]
    rw [show eH=annotateR (-1,8,5) HR from rfl,annotateR_mvS,
      List.map_congr_left (fun m _ => Tile.Construction.Passes.Lift.PaintLiftRoute.txR_zero m),
          List.map_id']
    rfl
  rw [routeM,tail,segments,head,routeR,List.map_append,List.map_append]
  simp only [List.append_assoc]

private theorem source_shape (turn : Fin 4) (spell : LR → String)
    (terminal : PhysicalTile 3 String) (n : Nat) :
    routeM (tileMap turn spell terminal) n=
      ((routeR n).map (Tile.Construction.Passes.Lift.Lift1J.relabelMove spell)).map
        (fun m => (m.1,Coordinates.pull turn (plainTile turn m.2))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),
          Coordinates.pull turn (plainTile turn terminal))] := by
  rw [routeM_map,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro m member
    obtain ⟨en,hen,same⟩ :=
        Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.routeR_actual n m member
    change (m.1,tileMap turn spell terminal m.2)=
      (m.1,Coordinates.pull turn (plainTile turn (Tile.Construction.Passes.Lift.Lift1J.relabel spell
          m.2)))
    rw [←same,map_actual turn spell terminal en hen]

/-- Source-local route checking includes every actual emitted tile and a
real complete handoff receiver. The terminal tile has no producer duty. -/
private theorem good (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (spell : LR → String) (terminal : PhysicalTile 3 String)
    (internal : ∀ en ∈ actualE,
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
          (Tile.Construction.Travel.TrvStationOrient.rot turn en.ind)
        (some (Tile.Construction.Frames.Frozen.label turn (spell (inLabR en))))=
        {plainTile turn (Tile.Construction.Passes.Lift.Lift1J.relabel spell en.t)})
    (last : Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Travel.TrvStationOrient.rot turn Tile.Checker.TreeStock.zm)
      (some (Tile.Construction.Frames.Frozen.label turn (spell .launch)))={plainTile turn terminal})
    (n : Nat) (nonempty : 1≤n) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute (Coordinates.system S turn anchor member)
        (BR n)
      (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,1,0)+sh32 ((n:Int)-1)))
      (((routeR n).map (Tile.Construction.Passes.Lift.Lift1J.relabelMove spell)).map
        (fun m => (m.1,Coordinates.pull turn (plainTile turn m.2))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),
          Coordinates.pull turn (plainTile turn terminal))]) := by
  rw [←source_shape turn spell terminal n]
  apply Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry.good_routeM
  · intro en hen next hnext different face
    rw [map_actual turn spell terminal en hen]
    rcases all_entries next hnext with actual | rfl
    · rw [map_actual turn spell terminal next actual]
      apply StationGeometry.receiver S stock glue turn anchor member _ _ _ (spell (inLabR next))
      · simp only [Tile.Construction.Passes.Lift.Lift1J.relabel,face,Option.map_some]
      · simpa only [Direction.opposite_opposite] using internal next actual
    · simp only [tileMap,luE,if_pos rfl]
      apply StationGeometry.receiver S stock glue turn anchor member _ _ _ (spell .launch)
      · change en.t Tile.Checker.TreeStock.zm.opposite=some .launch at face
        exact congrArg (Option.map spell) face
      · exact last
  · intro en hen d different blank
    rw [map_actual turn spell terminal en hen]
    apply StationGeometry.blank S turn anchor member
    simp only [Tile.Construction.Passes.Lift.Lift1J.relabel,blank,Option.map_none]
  · exact nonempty

end Tile.Construction.Passes.Lift.LftCopyRegistration.RouteGeometry
namespace Tile.Construction.Passes.Lift.LftCopyRegistration
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.PredCell
open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

private theorem lift_launch_fibre (turn : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Travel.TrvStationOrient.rot turn Tile.Checker.TreeStock.zm)
      (some
          (Tile.Construction.Frames.Frozen.label turn
          (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p key)))=
      {plainTile turn (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p.flip 0
          (decide (key=.T)))} := by
  have same:=Option.some.inj (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU_zm p key)
  change Tile.Construction.Passes.Lift.CopyFamily.copySpell 0 (decide (key=.T))
    (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
        (.lo p.flip Tile.Construction.Passes.Lift.CopyFamily.identityState 3))=
      Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p key at same
  have h:=copy_lu_fibre turn p.flip 0 (decide (key=.T))
  rw [same] at h
  exact h

private theorem copy0_launch_fibre (turn : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (mode : Bool) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Travel.TrvStationOrient.rot turn Tile.Checker.TreeStock.zm)
      (some
          (Tile.Construction.Frames.Frozen.label turn
          (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 0 mode)))=
      {plainTile turn (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p.flip 1 mode)} := by
  have same:=Option.some.inj (Tile.Construction.Passes.Lift.PaintLiftCopy.copyLU_zm_lift3 p mode)
  change Tile.Construction.Passes.Lift.CopyFamily.copySpell 1 mode
    (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
        (.lo p.flip Tile.Construction.Passes.Lift.CopyFamily.identityState 3))=
      Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 0 mode at same
  have h:=copy_lu_fibre turn p.flip 1 mode
  rw [same] at h
  exact h

private def copyTerminal (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
    (mode : Bool) :
    PhysicalTile 3 String :=
  if pass.val=0 then Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p.flip 1 mode else
    Tile.Construction.Travel.TrvReader.readerTile p.flip
        (Tile.Construction.Travel.TrvControl.initial (if mode then .T else .D)) false .lu

private theorem copy_launch_fibre (turn : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (pass : Fin 2) (mode : Bool) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Travel.TrvStationOrient.rot turn Tile.Checker.TreeStock.zm)
      (some
          (Tile.Construction.Frames.Frozen.label turn
          (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p pass mode)))=
      {plainTile turn (copyTerminal p pass mode)} := by
  by_cases zero : pass.val=0
  · have equal : pass=0:=Fin.ext zero
    subst pass
    simpa only [copyTerminal,Fin.val_zero,ite_true] using copy0_launch_fibre turn p mode
  · have equal : pass=1:=Fin.ext (by omega)
    subst pass
    have h:=Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal.copy1_launch_fibre turn p mode
    have fixed : Tile.Construction.Travel.TrvStationOrient.rot turn Tile.Checker.TreeStock.zm=
        Tile.Checker.TreeStock.zm := by fin_cases turn <;> rfl
    cases mode <;>
      simpa only [fixed,copyTerminal,Fin.val_one,if_neg (by decide : ¬(1:Nat)=0),
        Bool.false_eq_true,if_false,if_true,plainTile_eq,
        Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU,
            Tile.Construction.Passes.Delay.DepositTravelBoundary.initialLU,
        Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode] using h

/-- Complete original LIFT1 emitted return path, with the actual full COPY0
first tile appended solely as a receiver. -/
private theorem lift_route_good (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (key :
        Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (n : Nat) (nonempty : 1≤n) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute (Coordinates.system S turn anchor member)
      (Tile.Construction.Passes.Lift.Lift1RouteJ.BR n)
      (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,1,
          0)+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((n:Int)-1)))
      ((Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
          (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key n)).map
        (fun m => (m.1,Coordinates.pull turn (plainTile turn m.2))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),Coordinates.pull turn
        (plainTile turn (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p.flip 0
            (decide (key=.T)))))]) := by
  rw [Tile.Construction.Passes.Lift.Lift1RouteJ.shearedRoute_eq p key n nonempty]
  apply RouteGeometry.good S stock glue turn anchor member
  · intro en hen
    simpa only [plainTile_eq,Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile] using
      Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_route p key en hen turn
  · exact lift_launch_fibre turn p key
  · exact nonempty

/-- Both original COPY returns keep pass/mode and the real terminal
receiver: COPY1 for pass0 and the original TRAVEL initial LU for pass1. -/
private theorem copy_route_good (S : System 3 String)
    (stock : S.tileSet=Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (glue : S.glue=Tile.Construction.Platform.TileNumbering.glue) (turn : Fin 4)
    (anchor : PhysicalTile 3 String) (member : anchor ∈ S.tileSet)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2) (mode : Bool) (n : Nat)
        (nonempty : 1≤n) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute (Coordinates.system S turn anchor member)
      (Tile.Construction.Passes.Lift.Lift1RouteJ.BR n)
      (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,1,
          0)+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((n:Int)-1)))
      (((Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove
        (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
            (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)))).map
        (fun m => (m.1,Coordinates.pull turn (plainTile turn m.2))) ++
      [(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),Coordinates.pull turn
        (plainTile turn (copyTerminal p pass mode)))]) := by
  apply RouteGeometry.good S stock glue turn anchor member
  · intro en hen
    simpa only [plainTile_eq,Tile.Construction.Passes.Lift.LftCopyGrammar.copyRouteTile] using
      Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_route p pass mode en hen
          turn
  · exact copy_launch_fibre turn p pass mode
  · exact nonempty

/-- The source's complete LIFT1 station prefix, retaining every semantic
state of the original driver and its suffix-indexed positions. -/
private def liftStations (word : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    List StringMove :=
  Tile.Construction.Passes.Lift.Lift1J.passMoves
    (Tile.Construction.Passes.Lift.Lift1J.liftDriver (Tile.Construction.Passes.Lift.Lift1J.relabel
        Tile.Construction.Passes.Lift.Lift1J.spellG) p
      (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)))
    Tile.Construction.Passes.Lift.Lft1Control.initial word.bits

private theorem lift_source (word : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Engine.finalState .lift1 word.bits)=some key)
    (turn : Fin 4) (nonempty : word.bits≠[]) :
    (SourcePiece.lift1 word p key live).moves turn =
      framed turn (liftStations word p ++
        Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
          (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key word.bits.length)) := by
  simp only [SourcePiece.moves]
  rw [Tile.Construction.Passes.Lift.Lift1J.shearedPass_source p key word.bits nonempty]
  rfl

private theorem copy_source (word : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (pass : Fin 2) (mu : Bool) (turn : Fin 4) (nonempty : word.bits≠[]) :
    (SourcePiece.copy word p pass mu).moves turn =
      framed turn (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mu 0
          word.bits ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR word.bits.length).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove
            (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
                (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mu)))) := by
  simp only [SourcePiece.moves]
  rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_eq p pass mu word.bits nonempty]
  rfl

/-- An original pass index selects a particular original driver station,
with its exact global offset and local ordinal. The state witness comes
from the original stations recursion, rather than a new reachability field. -/
private theorem pass_ordinal (D : Tile.Construction.Passes.Driver.Driver 3 String) :
    ∀ (bits : List Bool) (state : D.State) (i : Nat)
      (bound : i < (Tile.Construction.Passes.Lift.Lift1J.passMoves D state bits).length),
    ∃ (t : D.State × Bool × List Bool), t ∈ D.stations state bits ∧
      ∃ (pre : List StringMove) (j : Nat),
        j < (D.placed t.1 t.2.1 t.2.2.length).length ∧
        Tile.Construction.Passes.Lift.Lift1J.passMoves D state bits =
          pre ++ D.placed t.1 t.2.1 t.2.2.length ++
            Tile.Construction.Passes.Lift.Lift1J.passMoves D (D.step t.1 t.2.1) t.2.2 ∧
        i = pre.length+j ∧
        ((pre=[] ∧ t.2.2.length+1=bits.length) ∨
          ∃ oldState oldBit, ∀ m ∈ D.placed oldState oldBit (t.2.2.length+1),m ∈ pre) := by
  intro bits
  induction bits with
  | nil => intro state i bound; simp [Tile.Construction.Passes.Lift.Lift1J.passMoves] at bound
  | cons b bits ih =>
    intro state i bound
    by_cases here : i < (D.placed state b bits.length).length
    · refine ⟨(state,b,bits),List.mem_cons_self,[],i,here,?_,by simp,?_⟩
      · rfl
      · exact Or.inl ⟨rfl,by simp⟩
    · have next : i-(D.placed state b bits.length).length <
          (Tile.Construction.Passes.Lift.Lift1J.passMoves D (D.step state b) bits).length := by
        simp only [Tile.Construction.Passes.Lift.Lift1J.passMoves,List.length_append] at bound
        omega
      obtain ⟨t,member,pre,j,localBound,shape,index,old⟩ :=
        ih (D.step state b) (i-(D.placed state b bits.length).length) next
      refine ⟨t,List.mem_cons_of_mem _ member,
        D.placed state b bits.length ++ pre,j,localBound,?_,?_,?_⟩
      · simp only [Tile.Construction.Passes.Lift.Lift1J.passMoves,shape,List.append_assoc]
      · simp only [List.length_append]
        omega
      · right
        rcases old with ⟨empty,length⟩ | ⟨oldState,oldBit,old⟩
        · refine ⟨state,b,?_⟩
          intro m hm
          rw [length] at hm
          exact List.mem_append_left _ hm
        · exact ⟨oldState,oldBit,fun m hm => List.mem_append_right _ (old m hm)⟩

/-- The final station's retained state yields the actual final control.
Only the original driver recursion is used. -/
private theorem station_final_state (D : Tile.Construction.Passes.Driver.Driver 3 String) :
    ∀ (bits : List Bool) (state : D.State) (t : D.State × Bool × List Bool),
      t ∈ D.stations state bits → t.2.2=[] →
      bits.foldl D.step state=D.step t.1 t.2.1 := by
  intro bits
  induction bits with
  | nil => intro state t member; simp only [Tile.Construction.Passes.Driver.Driver.stations,
              List.not_mem_nil] at member
  | cons b bits ih =>
    intro state t member empty
    simp only [Tile.Construction.Passes.Driver.Driver.stations,List.mem_cons] at member
    rcases member with rfl | member
    · simp only at empty
      subst bits
      rfl
    · exact ih (D.step state b) t member empty

private theorem bitRun_final {State : Type} (delta : State → Bool → Bool × State) :
    ∀ (bits : List Bool) (state : State),
      (bitRun delta state bits).2=bits.foldl (fun s b => (delta s b).2) state := by
  intro bits
  induction bits with
  | nil => intro state;rfl
  | cons b bits ih => intro state;exact ih (delta state b).2

/-- The preceding original LIFT1 station really writes the next station's
input predecessor. This is the source-only geometry from parent_produced,
independent of any reference receiver law. -/
private theorem lift_parent_member (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (v : Position 3)
    (state : Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool) (k : Nat) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    ∃ m ∈ D.placed state bit (k+1),
      m.1=Position.translate (D.origin k) (Position.translate v
          (Tile.Construction.Passes.Out.BtermLiftJ.P
          Tile.Construction.Passes.Lift.Lift1J.parentC)) := by
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p v
  change ∃ m ∈ D.placed state bit (k+1),_
  obtain ⟨en,last,cell⟩ := (Tile.Construction.Passes.Lift.Lift1J.allShapes p bit
      (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).last
  let tile:=Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.tag p
      state bit) en.t)
  let m:=translateMove v (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,tile)
  refine ⟨translateMove (D.origin (k+1)) m,?_,?_⟩
  · apply List.mem_map.mpr
    refine ⟨m,?_,rfl⟩
    change m ∈ ((Tile.Construction.Passes.Lift.Lift1J.ents p bit
        (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).map
      (fun en => (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
                  Tile.Construction.Passes.Lift.Lift1J.relabel
                  Tile.Construction.Passes.Lift.Lift1J.spellG
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.tag p
            state bit) en.t)))).map (translateMove v)
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_getLast? last))
  · change Position.translate (D.origin (k+1)) (Position.translate v
      (Tile.Construction.Passes.Out.BtermLiftJ.P en.c))=_
    rw [D.translate_origin_succ,cell]
    change Position.translate (D.origin k)
      (Position.translate (Tile.Construction.Passes.Out.BtermLiftJ.P (-32,0,0))
        (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,0))))=_
    rw [Tile.Construction.Passes.Lift.Lift1J.translate_P_shift]
    rfl

private theorem initial_parent_position (n k : Nat) (length : k+1=n)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) :
    let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((n:Int)-1),0,0)
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    Position.translate (D.origin k) (Position.translate v
        (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC))=
      Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC := by
  have cast : (n:Int)=(k:Int)+1 := by exact_mod_cast length.symm
  funext axis
  simp only [Position.translate_apply,Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases axis <;>
    simp [Tile.Construction.Passes.Lift.Lift1J.liftDriver,Tile.Construction.Passes.Out.BtermLiftJ.P,
        Tile.Construction.Passes.Lift.Lift1J.parentC,cast] <;> ring

private def liftEnd (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (state : Tile.Construction.Passes.Lift.Lft1Control.State)
    (bit : Bool) (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (final : Bool) :
        StringMove :=
  if final then
    (Tile.Construction.Passes.Out.BtermLiftJ.P (31,2,0),
        Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p key
      (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
          Tile.Construction.Passes.Lift.Lift1RouteJ.eT))
  else (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1),
    Tile.Construction.Passes.Lift.Lft1Reader.readerTile p
        (Tile.Construction.Passes.Lift.Lft1Control.step state bit) false .lu)

private theorem lift_placed_head (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (v : Position 3)
    (state : Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool) (k : Nat) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    (D.placed state bit k).head?=
      some (translateMove (D.origin k) (D.first state bit)) := by
  obtain ⟨en,head,cell,tile⟩ :=
    (Tile.Construction.Passes.Lift.Lift1J.allShapes p bit
        (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).head
  simp only [Tile.Construction.Passes.Driver.Driver.placed,
      Tile.Construction.Passes.Lift.Lift1J.liftDriver,List.head?_map,
    head,Option.map_some,cell,tile]

/-- The remaining original source begins at the complete next LU, or at
its actual keyed route head in the terminal station. -/
private theorem lift_following_head (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (v : Position 3)
    (state : Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool) (suffix : List Bool)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (n : Nat) (positive : 0<n)
    (anchor : v=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((n:Int)-1),0,0)) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    (Tile.Construction.Passes.Lift.Lift1J.passMoves D (D.step state bit) suffix ++
      Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
          (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key n)).head?=
      some (translateMove (Position.translate (D.origin suffix.length) v)
        (liftEnd p state bit key (decide (suffix=[])))) := by
  cases suffix with
  | nil =>
    simp only [Tile.Construction.Passes.Lift.Lift1J.passMoves,List.nil_append,List.length_nil,
      decide_true,liftEnd,if_true]
    rw [Tile.Construction.Passes.Lift.PaintLiftRoute.route_head p key n positive]
    congr 1
    apply Prod.ext
    · change Tile.Construction.Passes.Out.BtermLiftJ.P
          ((Tile.Construction.Passes.Lift.Lift1RouteJ.headE Tile.Construction.Passes.Lift.Lift1RouteJ.eT).c+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((n:Int)-1))=_
      have headCell : (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
          Tile.Construction.Passes.Lift.Lift1RouteJ.eT).c=(31,2,0) := rfl
      rw [headCell]
      subst v
      funext axis
      fin_cases axis <;>
        simp [Tile.Construction.Passes.Lift.Lift1RouteJ.sh32,
            Tile.Construction.Passes.Driver.Driver.origin_zero,
          Tile.Construction.Passes.Out.BtermLiftJ.P,translateMove,Position.translate] <;> ring
    · rfl
  | cons b rest =>
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    have head:=lift_placed_head p v (Tile.Construction.Passes.Lift.Lft1Control.step state bit) b
        rest.length
    change (D.placed (D.step state bit) b rest.length).head?=
      some (translateMove (D.origin rest.length) (D.first (D.step state bit) b)) at head
    change (D.placed (D.step state bit) b rest.length ++ _ ++ _).head?=_
    rw [List.append_assoc,List.head?_append,head]
    simp only [Option.some_or,List.length_cons,List.cons_ne_nil,decide_false,liftEnd,if_false]
    congr 1
    have first:=Tile.Construction.Passes.Lift.Lift1J.first_source p v
        (Tile.Construction.Passes.Lift.Lft1Control.step state bit) b
    change D.first (D.step state bit) b=_ at first
    rw [first]
    simp only [Bool.false_eq_true,if_false]
    apply Prod.ext
    · change Position.translate (D.origin rest.length)
          (Position.translate v (pos (-1) 1 1))=
        Position.translate (Position.translate (D.origin (rest.length+1)) v)
          (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1))
      calc
        Position.translate (D.origin rest.length) (Position.translate v (pos (-1) 1 1)) =
            Position.translate (D.origin rest.length)
              (Position.translate (Tile.Construction.Passes.Out.BtermLiftJ.P (-32,0,0))
                (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1)))) := by
          rw [Tile.Construction.Passes.Lift.Lift1J.translate_P_shift]
          rfl
        _ = Position.translate (D.origin (rest.length+1))
              (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1))) :=
          (D.translate_origin_succ rest.length _).symm
        _ = Position.translate (Position.translate (D.origin (rest.length+1)) v)
              (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1)) := by
          funext axis
          simp only [Position.translate_apply]
          omega
    · rfl

/-- An actual driver station writes any source cell present in each of
its original shapes. The control and remaining suffix come from the pass. -/
private theorem pass_cell_member (F : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1J.GLab →
    PhysicalTile 3 String)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (v : Position 3)
        (cell : Tile.Construction.Passes.Lift.Lift1J.Pt)
    (present : ∀ (state : Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool),
      ∃ en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p bit
          (Tile.Construction.Passes.Lift.Lft1Control.written state bit),en.c=cell) :
    ∀ (bits : List Bool) (state : Tile.Construction.Passes.Lift.Lft1Control.State) (column : Nat),
      column<bits.length →
      let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver F p v
      ∃ m ∈ Tile.Construction.Passes.Lift.Lift1J.passMoves D state bits,
        m.1=Position.translate (D.origin (bits.length-1-column))
          (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P cell)) := by
  intro bits
  induction bits with
  | nil => intro state column bound;simp at bound
  | cons bit bits ih =>
    intro state column bound
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver F p v
    cases column with
    | zero =>
      obtain ⟨en,member,coordinate⟩ := present state bit
      let m:=translateMove (D.origin bits.length)
        (translateMove v (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
            F
            (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.tag
            p state bit) en.t)))
      refine ⟨m,List.mem_append_left _ ?_,?_⟩
      · apply List.mem_map.mpr
        refine ⟨_,?_,rfl⟩
        exact List.mem_map_of_mem (List.mem_map_of_mem member)
      · simp only [List.length_cons,Nat.add_sub_cancel,Nat.sub_zero]
        change Position.translate (D.origin bits.length) (Position.translate v
            (Tile.Construction.Passes.Out.BtermLiftJ.P en.c))=_
        rw [coordinate]
    | succ column =>
      obtain ⟨m,member,coordinate⟩ := ih (Tile.Construction.Passes.Lift.Lft1Control.step state bit)
          column (by simp only [List.length_cons] at bound;omega)
      refine ⟨m,List.mem_append_right _ member,?_⟩
      have remaining : (bit::bits).length-1-(column+1)=bits.length-1-column := by
        simp only [List.length_cons]
        omega
      rw [remaining]
      exact coordinate

/-- The original driver origin depends only on its common geometric
shift, independently of which original spelling is used for full tiles. -/
private theorem driver_origin_eq
    (F G : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1J.GLab → PhysicalTile 3 String)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (v : Position 3) (k : Nat) :
    (Tile.Construction.Passes.Lift.Lift1J.liftDriver F p v).origin
        k=(Tile.Construction.Passes.Lift.Lift1J.liftDriver G p v).origin k := by
  funext axis
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply,
      Tile.Construction.Passes.Driver.Driver.origin_apply]
  rfl

/-- The installed COPY word sequence is exactly its original identity-state
driver, at the same original right anchor. Every colour and tile is kept. -/
private theorem copy_stations_driver (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (pass : Fin 2) (mode : Bool) :
    ∀ (bits : List Bool) (column : Nat) (v : Position 3),
      v=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((column:Int)+bits.length-1),0,0) →
      Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode column bits=
        Tile.Construction.Passes.Lift.Lift1J.passMoves
          (Tile.Construction.Passes.Lift.Lift1J.liftDriver
              (Tile.Construction.Passes.Lift.Lift1J.relabel
              (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode)) p v)
          Tile.Construction.Passes.Lift.CopyFamily.identityState bits := by
  intro bits
  induction bits with
  | nil => intro column v anchor;rfl
  | cons bit bits ih =>
    intro column v anchor
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p v
    have first : D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit bits.length=
        (Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p pass mode bit).map
          (Tile.Construction.Passes.Lift.Lift1J.tx (32*(column:Int))) := by
      have template:=Tile.Construction.Passes.Lift.Lift1J.template_copy p pass mode v bit
      change D.template Tile.Construction.Passes.Lift.CopyFamily.identityState bit=_ at template
      change (D.template Tile.Construction.Passes.Lift.CopyFamily.identityState bit).map
          (translateMove (D.origin bits.length))=_
      rw [template,List.map_map]
      apply List.map_congr_left
      intro m member
      change translateMove (D.origin bits.length) (translateMove v m)=_
      rw [driver_origin_eq (Tile.Construction.Passes.Lift.Lift1J.relabel
          (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode))
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
            v bits.length]
      apply Tile.Construction.Passes.Lift.Lift1J.translate_tx p v bits.length (32*(column:Int)) m
      rw [anchor]
      funext axis
      fin_cases axis <;>
        simp [Tile.Construction.Passes.Out.BtermLiftJ.P,List.length_cons,Nat.cast_add,
            Nat.cast_one] <;> ring
    have step : D.step Tile.Construction.Passes.Lift.CopyFamily.identityState
        bit=Tile.Construction.Passes.Lift.CopyFamily.identityState :=
      Tile.Construction.Passes.Lift.CopyFamily.identity_step bit
    change (Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p pass mode bit).map
      (Tile.Construction.Passes.Lift.Lift1J.tx (32*(column:Int))) ++
        Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode (column+1) bits=
      D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit bits.length++
        Tile.Construction.Passes.Lift.Lift1J.passMoves D (D.step
            Tile.Construction.Passes.Lift.CopyFamily.identityState bit) bits
    rw [first,step]
    congr 1
    apply ih (column+1) v
    rw [anchor]
    funext axis
    fin_cases axis <;>
      simp [Tile.Construction.Passes.Out.BtermLiftJ.P,List.length_cons,Nat.cast_add,
          Nat.cast_one] <;> ring

/-- Every state reached by the original COPY driver is its original
absorbing identity control. This is an induction over the source word. -/
private theorem copy_station_identity (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (pass : Fin 2) (mode : Bool)
    (v : Position 3) :
    ∀ (bits : List Bool) (t : Tile.Construction.Passes.Lift.Lft1Control.State × Bool × List Bool),
      t ∈ (Tile.Construction.Passes.Lift.Lift1J.liftDriver
          (Tile.Construction.Passes.Lift.Lift1J.relabel
          (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode)) p v).stations
        Tile.Construction.Passes.Lift.CopyFamily.identityState bits →
            t.1=Tile.Construction.Passes.Lift.CopyFamily.identityState := by
  have absorbing : ∀ (D : Tile.Construction.Passes.Driver.Driver 3 String) (s : D.State),
      (∀ bit,D.step s bit=s) →
      ∀ (bits : List Bool) (t : D.State × Bool × List Bool),
        t ∈ D.stations s bits → t.1=s := by
    intro D s step bits
    induction bits with
    | nil => intro t member;simp only [Tile.Construction.Passes.Driver.Driver.stations,
                List.not_mem_nil] at member
    | cons bit bits ih =>
      intro t member
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons,List.mem_cons] at member
      rcases member with rfl | member
      · rfl
      · rw [step] at member
        exact ih t member
  exact absorbing
    (Tile.Construction.Passes.Lift.Lift1J.liftDriver (Tile.Construction.Passes.Lift.Lift1J.relabel
        (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode)) p v)
    Tile.Construction.Passes.Lift.CopyFamily.identityState
        Tile.Construction.Passes.Lift.CopyFamily.identity_step

private theorem copy_placed_shape (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
    (mode : Bool)
    (v : Position 3) (bit : Bool) (k : Nat) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p v
    D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit k=
      ((Tile.Construction.Passes.Lift.Lift1J.ents p bit bit).map (fun en =>
        (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
            Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass mode bit en))).map
        (translateMove (Position.translate (D.origin k) v)) := by
  simp only [Tile.Construction.Passes.Driver.Driver.placed,
      Tile.Construction.Passes.Lift.Lift1J.liftDriver,
      Tile.Construction.Passes.Lift.CopyFamily.identity_written,
    Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro en member
  exact Prod.ext (Position.translate_translate _ _ _) rfl

private theorem placed_cell_member
    (F : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1J.GLab → PhysicalTile 3 String)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (v : Position 3)
        (state : Tile.Construction.Passes.Lift.Lft1Control.State)
    (bit : Bool) (k : Nat) (cell : Tile.Construction.Passes.Lift.Lift1J.Pt)
    (present : ∃ en∈Tile.Construction.Passes.Lift.Lift1J.ents p bit
        (Tile.Construction.Passes.Lift.Lft1Control.written state bit),en.c=cell) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver F p v
    ∃ m∈D.placed state bit k,m.1=Position.translate (D.origin k)
      (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P cell)) := by
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver F p v
  obtain ⟨en,member,coordinate⟩ := present
  let m:=translateMove (D.origin k)
    (translateMove v (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
        F (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.tag p
        state bit) en.t)))
  refine ⟨m,?_,?_⟩
  · apply List.mem_map.mpr
    refine ⟨_,?_,rfl⟩
    exact List.mem_map_of_mem (List.mem_map_of_mem member)
  · change Position.translate (D.origin k) (Position.translate v
      (Tile.Construction.Passes.Out.BtermLiftJ.P en.c))=_
    rw [coordinate]

private theorem copy_parent_member (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
    (mode : Bool)
    (v : Position 3) (state : Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool)
        (k : Nat) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p v
    ∃ m∈D.placed state bit (k+1),m.1=Position.translate (D.origin k)
      (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P
          Tile.Construction.Passes.Lift.Lift1J.parentC)) := by
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
      pass mode)) p v
  obtain ⟨en,last,cell⟩ := (Tile.Construction.Passes.Lift.Lift1J.allShapes p bit
      (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).last
  obtain ⟨m,member,coordinate⟩ := placed_cell_member
    (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass
        mode)) p v state bit (k+1) (31,1,0)
    ⟨en,List.mem_of_getLast? last,cell⟩
  refine ⟨m,member,?_⟩
  rw [coordinate,D.translate_origin_succ]
  change Position.translate (D.origin k)
    (Position.translate (Tile.Construction.Passes.Out.BtermLiftJ.P (-32,0,0))
      (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,0))))=_
  rw [Tile.Construction.Passes.Lift.Lift1J.translate_P_shift]
  rfl

private def copyEnd (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
    (mode final : Bool) : StringMove :=
  if final then
    (Tile.Construction.Passes.Out.BtermLiftJ.P (31,2,0),
        Tile.Construction.Passes.Lift.LftCopyGrammar.copyRouteTile p pass mode
      (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
          Tile.Construction.Passes.Lift.Lift1RouteJ.eT))
  else (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1),
          Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mode)

private theorem copy_placed_head (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
    (mode : Bool)
    (v : Position 3) (bit : Bool) (k : Nat) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p v
    (D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit k).head?=
      some (translateMove (D.origin k)
        (translateMove v (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1),
            Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mode))) := by
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
      pass mode)) p v
  have template:=Tile.Construction.Passes.Lift.Lift1J.template_copy p pass mode v bit
  change D.template Tile.Construction.Passes.Lift.CopyFamily.identityState bit=_ at template
  change ((D.template Tile.Construction.Passes.Lift.CopyFamily.identityState bit).map
      (translateMove (D.origin k))).head?=_
  rw [template,List.head?_map,List.head?_map,
      Tile.Construction.Passes.Lift.PaintLiftCopy.copy_station_head]
  rfl

private theorem copy_route_head (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
    (mode : Bool) (n : Nat) :
    ((Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove
      (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)))).head?=
      some (Tile.Construction.Passes.Lift.Lift1RouteJ.mvS
        (Tile.Construction.Passes.Lift.Lift1J.relabel
            (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
            (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)))
        (Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((n:Int)-1))
            (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
            Tile.Construction.Passes.Lift.Lift1RouteJ.eT)) := by
  let spell:=Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
      (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)
  have head:=Tile.Construction.Passes.Lift.PaintLiftCopy.route_head_gen spell n
  rw [List.head?_append] at head
  cases original : ((Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove spell)).head? with
  | none =>
    rw [original] at head
    simp only [Option.none_or,List.head?_cons,Option.some.injEq] at head
    have y:=congrArg (fun m : StringMove => m.1 1) head
    have cell : (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
        Tile.Construction.Passes.Lift.Lift1RouteJ.eT).c=(31,2,0) := rfl
    have impossible : (18:Int)=2 := by
      simpa only [Tile.Construction.Passes.Lift.Lift1RouteJ.mvS,cell,
          Tile.Construction.Passes.Lift.Lift1RouteJ.sh32,Tile.Construction.Passes.Out.BtermLiftJ.P,
        Matrix.cons_val_one,Matrix.cons_val_zero,Prod.fst_add,Prod.snd_add,Int.add_zero] using y
    norm_num at impossible
  | some m =>
    rw [original] at head
    simpa only [Option.some_or] using head

/-- COPY's original remaining word starts at its actual full next LU;
the final suffix instead starts at its own coloured keyed-route head. -/
private theorem copy_following_head (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
    (mode : Bool)
    (v : Position 3) (suffix : List Bool) (n : Nat)
    (anchor : v=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((n:Int)-1),0,0)) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p v
    (Tile.Construction.Passes.Lift.Lift1J.passMoves D
        Tile.Construction.Passes.Lift.CopyFamily.identityState suffix++
      (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove
        (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
            (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)))).head?=
      some (translateMove (Position.translate (D.origin suffix.length) v)
        (copyEnd p pass mode (decide (suffix=[])))) := by
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
      pass mode)) p v
  cases suffix with
  | nil =>
    simp only [Tile.Construction.Passes.Lift.Lift1J.passMoves,List.nil_append,List.length_nil,
        decide_true,copyEnd,if_true]
    rw [copy_route_head]
    congr 1
    apply Prod.ext
    · have cell : (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
        Tile.Construction.Passes.Lift.Lift1RouteJ.eT).c=(31,2,0) := rfl
      change Tile.Construction.Passes.Out.BtermLiftJ.P
          ((Tile.Construction.Passes.Lift.Lift1RouteJ.headE
          Tile.Construction.Passes.Lift.Lift1RouteJ.eT).c+
        Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((n:Int)-1))=_
      rw [cell]
      subst v
      funext axis
      fin_cases axis <;>
        simp [Tile.Construction.Passes.Lift.Lift1RouteJ.sh32,
            Tile.Construction.Passes.Driver.Driver.origin_zero,
          Tile.Construction.Passes.Out.BtermLiftJ.P,translateMove,Position.translate] <;> ring
    · rfl
  | cons bit bits =>
    have head:=copy_placed_head p pass mode v bit bits.length
    change (D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit bits.length).head?=_
        at head
    change (D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit
        bits.length++_++_).head?=_
    rw [List.append_assoc,List.head?_append,head]
    simp only [Option.some_or,List.length_cons,List.cons_ne_nil,decide_false,
      copyEnd,Bool.false_eq_true,if_false]
    congr 1
    apply Prod.ext
    · change Position.translate (D.origin bits.length)
        (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1)))=
        Position.translate (Position.translate (D.origin (bits.length+1)) v)
            (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1))
      calc
        _ = Position.translate (D.origin bits.length)
            (Position.translate (Tile.Construction.Passes.Out.BtermLiftJ.P (-32,0,0))
              (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1)))) := by
          rw [Tile.Construction.Passes.Lift.Lift1J.translate_P_shift]
          rfl
        _ = Position.translate (D.origin (bits.length+1))
            (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P (31,1,1))) :=
          (D.translate_origin_succ bits.length _).symm
        _ = _ := by
          funext axis
          simp only [Position.translate_apply]
          omega
    · rfl

/-- A bond to the original one-face LU stand-in pins the sender's exact
last cell. This reference is used for geometry only; actual receivers
remain complete original source tiles. -/
private theorem last_position (moves : List StringMove) (label : String)
    (chain : Tile.Construction.Passes.Lift.PaintChain.BondChain
      (moves++[(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),
        fun e => if e=Tile.Checker.TreeStock.zm then some label else none)]))
    (a : StringMove) (last : moves.getLast?=some a) :
    a.1=Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,7) := by
  obtain ⟨e,neighbor,positive⟩ := Tile.Construction.Passes.Lift.PaintChain.BondChain.last_bonds _ _
      a chain last
  obtain ⟨l,_,receives⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  have opposite : e.opposite=Tile.Checker.TreeStock.zm := by
    by_contra different
    simp only [if_neg different] at receives
    cases receives
  have direction : e=Tile.Checker.TreeStock.zp := by
    have h:=congrArg Direction.opposite opposite
    have flip : (Tile.Checker.TreeStock.zm : Direction 3).opposite=
        Tile.Checker.TreeStock.zp := by decide
    simpa only [Direction.opposite_opposite,flip] using h
  subst e
  calc
    a.1 = nbr (nbr a.1 Tile.Checker.TreeStock.zp) Tile.Checker.TreeStock.zm :=
      (nbr_nbr_opposite a.1 Tile.Checker.TreeStock.zp).symm
    _ = nbr (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8)) Tile.Checker.TreeStock.zm := by
        rw [neighbor]
    _ = Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,7) := by
      funext axis
      fin_cases axis <;> rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Platform.Construction.simulator

/-- A checked local source step is consumed at the actual raw birth. The
only blocked cells used here must already belong to this occurrence's
original predecessor/needs/strict-prefix cut. -/
private theorem good_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (B : Finset (Position 3)) (pred : Position 3) (next : StringMove)
    (prior : pred ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (blocked : ∀ q ∈ B,q ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (good : Tile.Construction.Passes.Out.BtermLiftJ.GoodStep (simulator code hcode hseed) B
      pred (r.position,r.tile) next) :
    ((history.placement c).position,(history.placement c).tile)=next := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have candidate : (history.placement c).tile ∈
      incomingTiles (simulator code hcode hseed) r.tile e := by
    rw [mem_incomingTiles,Tile.Construction.Platform.Construction.simulator_stock]
    refine ⟨stock,?_⟩
    change 0<(simulator code hcode hseed).glue.interactionLaw.strength
      ((history.placement c).tile e.opposite) (r.tile e)
    rw [Tile.Construction.Platform.Construction.simulator_glue,
        Tile.Construction.Platform.TileNumbering.glue.interactionLaw.symmetric]
    exact positive
  obtain ⟨out,edge,receivers,other⟩ := good
  have forward : e=out := by
    by_contra different
    rcases other e different with back | occupied | empty
    · apply fresh
      rw [position,back]
      exact prior
    · apply fresh
      rw [position]
      exact blocked _ occupied
    · rw [empty] at candidate
      exact Finset.notMem_empty _ candidate
  rw [forward,receivers,Finset.mem_singleton] at candidate
  exact Prod.ext (position.trans (by rw [forward];exact edge)) candidate

/-- Only moves strictly before the actual occurrence index enter the cut.
In particular, route guides will be obtained from earlier station blocks. -/
private theorem prefix_blocked (r : Occurrence) (m : StringMove)
    (member : m ∈ (r.source.moves r.frame.turn).take r.index.val) :
    r.frame.place m.1 ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  change r.frame.place m.1 ∈
    ((r.source.moves r.frame.turn).take r.index.val).map (fun x => r.frame.place x.1)
  exact List.mem_map_of_mem member

/-- The read, exit and head-stop cells are the original literal strip;
no completed future pass is used as an occupancy witness. -/
private theorem strip_blocked (r : Occurrence) (need :
    Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.Need)
    (member : need ∈ Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip r.source.context.word
        r.frame) :
    need.position ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  simpa only [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.stage,
      Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.needs,
    Option.elim_some] using
        (List.mem_map_of_mem (f:=Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.Need.position)
        member)

/-- The original entry-parent need remains available even after ordinal
zero; it is not replaced by a presumed future source writer. -/
private theorem parent_strip_blocked (r : Occurrence) :
    r.frame.place (pos (-1) 1 0) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply strip_blocked r ⟨.parent,r.frame.place (pos (-1) 1 0)⟩
  unfold Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip
  exact List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Station read and exit blockers are the literal inherited strip at the
actual source column. This statement introduces no future writer. -/
private theorem guards_blocked (r : Occurrence) (word : WordVersion)
    (context : r.source.context.word=word) (column : Fin word.bits.length)
    (q : Position 3)
    (member : q ∈ Tile.Construction.Passes.Lift.Lift1J.guardSet (word.bits.get column)
      (decide (column.val+1=word.bits.length))) :
    r.frame.place (Position.translate (columnOrigin word.bits.length column.val) q) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  simp only [Tile.Construction.Passes.Lift.Lift1J.guardSet,Finset.mem_insert,Finset.mem_singleton]
      at member
  rcases member with rfl | rfl
  · have coordinate : Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Lift.Lift1J.readGuardC (word.bits.get column))=
        Tile.Construction.Passes.Delay.Driver.readGuard (word.bits.get column) := by
      cases word.bits.get column <;> rfl
    rw [coordinate]
    apply strip_blocked r ⟨.read column.val (word.bits.get column),
      r.frame.place (Position.translate (columnOrigin word.bits.length column.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard (word.bits.get column)))⟩
    rw [context]
    unfold Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨column,List.mem_finRange _,List.mem_cons_self⟩
  · have coordinate : Tile.Construction.Passes.Out.BtermLiftJ.P
        (Tile.Construction.Passes.Lift.Lift1J.exitGuardC (decide (column.val+1=word.bits.length)))=
        Tile.Construction.Passes.Delay.Driver.exitGuard (decide
            (column.val+1=word.bits.length)) := by
      cases decide (column.val+1=word.bits.length) <;> rfl
    rw [coordinate]
    apply strip_blocked r ⟨.exit column.val (decide (column.val+1=word.bits.length)),
      r.frame.place (Position.translate (columnOrigin word.bits.length column.val)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (column.val+1=word.bits.length))))⟩
    rw [context]
    unfold Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨column,List.mem_finRange _,List.mem_cons_of_mem _ List.mem_cons_self⟩

private theorem take_length_add_append {α : Type} (pre post : List α) (n : Nat) :
    (pre++post).take (pre.length+n)=pre++post.take n := by
  induction pre with
  | nil => simp
  | cons x pre ih =>
    simpa only [List.cons_append,List.length_cons,Nat.succ_add,List.take_succ_cons] using
      congrArg (List.cons x) ih

private theorem native_prefix_blocked (r : Occurrence) (native : List StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (q : Position 3) (member : q ∈ (native.take r.index.val).map Prod.fst) :
    r.frame.place q ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp member
  apply prefix_blocked r (m.1,plainTile r.frame.turn m.2)
  generalize r.index.val=k at *
  rw [source,framed,←List.map_take]
  exact List.mem_map_of_mem hm

/-- A local source certificate sees only the portion before this exact
index, including completed earlier station blocks and the current prefix. -/
private theorem segment_prefix_blocked (r : Occurrence) (native : List StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (pre segment post : List StringMove) (j : Nat)
    (shape : native=pre++segment++post) (index : r.index.val=pre.length+j)
    (bound : j ≤ segment.length) (q : Position 3)
    (member : q ∈ (pre++segment.take j).map Prod.fst) :
    r.frame.place q ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply native_prefix_blocked r native source q
  rw [shape,index,List.append_assoc,take_length_add_append,
    List.take_append_of_le_length bound]
  exact member

/-- A completed prefix of the original source belongs to its strict cut.
The source index, rather than a future pass schedule, supplies completion. -/
private theorem completed_prefix_blocked (r : Occurrence) (native pre rest : List StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (shape : native=pre++rest) (done : pre.length≤r.index.val)
    (q : Position 3) (member : q∈pre.map Prod.fst) :
    r.frame.place q∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply native_prefix_blocked r native source q
  rw [shape,show r.index.val=pre.length+(r.index.val-pre.length) by omega,
    take_length_add_append,List.map_append,List.mem_append]
  exact Or.inl member

/-- Every noninitial local predecessor is an actual earlier source move.
At local zero the parent witness is supplied by the preceding original block. -/
private theorem segment_previous_blocked (r : Occurrence) (native : List StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (pre segment post : List StringMove) (j : Nat)
    (shape : native=pre++segment++post) (index : r.index.val=pre.length+j)
    (bound : j < segment.length) (pred : Position 3)
    (initial : r.frame.place pred ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk) :
    r.frame.place (Tile.Construction.Passes.Tdm.RouteRegistration.previous pred segment j) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  cases j with
  | zero => exact initial
  | succ k =>
    have hk : k < segment.length := by omega
    rw [Tile.Construction.Passes.Tdm.RouteRegistration.previous,List.getElem?_eq_getElem hk]
    simp only [Option.map_some,Option.getD_some]
    apply segment_prefix_blocked r native source pre segment post (k+1) shape index
      (by omega) (segment[k]).1
    apply List.mem_map.mpr
    refine ⟨segment[k],List.mem_append_right _ ?_,rfl⟩
    exact List.mem_take_iff_getElem.mpr ⟨k,by omega,rfl⟩

/-- The current station parent is in the actual original cut. Its first
column uses the entry need; every later column uses a completed prior fork. -/
private theorem lift_parent_blocked (r : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (native : List StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (state : Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool) (k : Nat)
    (pre post : List StringMove) (j : Nat)
    (shape : native=pre++
      (Tile.Construction.Passes.Lift.Lift1J.liftDriver (Tile.Construction.Passes.Lift.Lift1J.relabel
          Tile.Construction.Passes.Lift.Lift1J.spellG) p
        (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0))).placed
            state bit k++post)
    (index : r.index.val=pre.length+j)
    (bound : j < ((Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0))).placed
            state bit k).length)
    (old : (pre=[] ∧ k+1=word.bits.length) ∨
      ∃ oldState oldBit, ∀ m ∈
        (Tile.Construction.Passes.Lift.Lift1J.liftDriver
            (Tile.Construction.Passes.Lift.Lift1J.relabel
            Tile.Construction.Passes.Lift.Lift1J.spellG) p
          (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0))).placed
              oldState oldBit (k+1),
        m ∈ pre) :
    let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    r.frame.place (Position.translate (D.origin k)
      (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P
          Tile.Construction.Passes.Lift.Lift1J.parentC))) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p v
  change r.frame.place (Position.translate (D.origin k)
    (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P
        Tile.Construction.Passes.Lift.Lift1J.parentC))) ∈ _
  rcases old with ⟨empty,length⟩ | ⟨oldState,oldBit,member⟩
  · rw [initial_parent_position word.bits.length k length p]
    exact parent_strip_blocked r
  · obtain ⟨m,hm,cell⟩ := lift_parent_member p v oldState oldBit k
    rw [←cell]
    apply segment_prefix_blocked r native source pre (D.placed state bit k) post j
      shape index bound.le m.1
    exact List.mem_map.mpr ⟨m,List.mem_append_left _ (member m hm),rfl⟩

private theorem copy_parent_blocked (r : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2) (mode : Bool)
        (native : List StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (bit : Bool) (k : Nat) (pre post : List StringMove) (j : Nat)
    (shape : native=pre++
      (Tile.Construction.Passes.Lift.Lift1J.liftDriver (Tile.Construction.Passes.Lift.Lift1J.relabel
          (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode)) p
        (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0))).placed
        Tile.Construction.Passes.Lift.CopyFamily.identityState bit k++post)
    (index : r.index.val=pre.length+j)
    (bound : j<((Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p
      (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0))).placed
      Tile.Construction.Passes.Lift.CopyFamily.identityState bit k).length)
    (old : (pre=[] ∧ k+1=word.bits.length) ∨
      ∃ oldState oldBit,∀ m∈(Tile.Construction.Passes.Lift.Lift1J.liftDriver
          (Tile.Construction.Passes.Lift.Lift1J.relabel
          (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode)) p
        (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0))).placed
            oldState oldBit (k+1),m∈pre) :
    let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p v
    r.frame.place (Position.translate (D.origin k)
      (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P
          Tile.Construction.Passes.Lift.Lift1J.parentC)))∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
      pass mode)) p v
  change r.frame.place (Position.translate (D.origin k)
    (Position.translate v (Tile.Construction.Passes.Out.BtermLiftJ.P
        Tile.Construction.Passes.Lift.Lift1J.parentC)))∈_
  rcases old with ⟨empty,length⟩ | ⟨oldState,oldBit,member⟩
  · rw [driver_origin_eq (Tile.Construction.Passes.Lift.Lift1J.relabel
      (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode))
      (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p v
          k,
      initial_parent_position word.bits.length k length p]
    exact parent_strip_blocked r
  · obtain ⟨m,hm,cell⟩ :=copy_parent_member p pass mode v oldState oldBit k
    rw [←cell]
    apply segment_prefix_blocked r native source pre
      (D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit k) post j shape index
          bound.le m.1
    exact List.mem_map.mpr ⟨m,List.mem_append_left _ (member m hm),rfl⟩

/-- A checked native step is used at the actual raw birth, after its
source-specific predecessor and literal blockers have been established. -/
private theorem local_step_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (frame : NativeFrame) (anchor : PhysicalTile 3 String)
    (member : anchor ∈ (simulator code hcode hseed).tileSet)
    (B : Finset (Position 3)) (pred : Position 3) (current next : StringMove)
    (move : (r.position,r.tile)=(frame.place current.1,current.2))
    (prior : frame.place pred ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (blocked : ∀ q ∈ B,frame.place q ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (good : Tile.Construction.Passes.Out.BtermLiftJ.GoodStep
      (Coordinates.system (simulator code hcode hseed) frame.turn anchor member) B pred
      (current.1,Coordinates.pull frame.turn current.2)
      (next.1,Coordinates.pull frame.turn next.2)) :
    ((history.placement c).position,(history.placement c).tile)=
      (frame.place next.1,next.2) := by
  apply good_node T c hc a ha parent r registered (B.image frame.place)
    (frame.place pred) (frame.place next.1,next.2) prior
  · intro q hq
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
    exact blocked v hv
  · rw [move]
    exact Coordinates.step_to_world _ frame anchor member B pred current next good

/-- The suffix-indexed driver offset equals the actual source column.
The prefix is obtained from original stations membership. -/
private theorem lift_column_position (n k column : Nat) (length : n=column+1+k)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) :
    let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((n:Int)-1),0,0)
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    Position.translate (D.origin k) v=columnOrigin n column := by
  have bound : column<n := by omega
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords n column bound]
  have cast : (n:Int)=(column:Int)+1+(k:Int) := by exact_mod_cast length
  funext axis
  simp only [Position.translate_apply,Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases axis <;>
    simp [Tile.Construction.Passes.Lift.Lift1J.liftDriver,Tile.Construction.Passes.Out.BtermLiftJ.P,
        pos,cast] <;> ring

/-- Reading a station at a retained prefix gives its original word bit,
column and final/nonfinal guard flag. No state or word is guessed. -/
private theorem lift_station_guards (r : Occurrence) (word : WordVersion)
    (context : r.source.context.word=word) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (beforeBits suffix : List Bool) (bit : Bool) (wordShape : word.bits=beforeBits++bit::suffix)
    (q : Position 3) (member : q ∈ Tile.Construction.Passes.Lift.Lift1J.guardSet bit
        (decide (suffix=[]))) :
    let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    r.frame.place (Position.translate (D.origin suffix.length)
      (Position.translate v q)) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  have length : word.bits.length=beforeBits.length+1+suffix.length := by
    simp only [wordShape,List.length_append,List.length_cons]
    omega
  have bound : beforeBits.length<word.bits.length := by omega
  have bitAt : word.bits.get ⟨beforeBits.length,bound⟩=bit := by
    have lookup : word.bits[beforeBits.length]?=some bit := by
      rw [wordShape,List.getElem?_append_right (by omega)]
      simp only [Nat.sub_self,List.getElem?_cons_zero]
    exact Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup)
  have final : decide (suffix=[])=decide (beforeBits.length+1=word.bits.length) := by
    congr 1
    apply propext
    constructor
    · intro empty; subst suffix; simp only [List.length_nil] at length; omega
    · intro last
      apply List.length_eq_zero_iff.mp
      omega
  have occupied:=guards_blocked (code:=code) (hcode:=hcode) (hseed:=hseed) r word context
      ⟨beforeBits.length,bound⟩ q
    (by simpa only [bitAt,←final] using member)
  have offset:=lift_column_position word.bits.length suffix.length beforeBits.length length p
  change r.frame.place (Position.translate
    ((Tile.Construction.Passes.Lift.Lift1J.liftDriver (Tile.Construction.Passes.Lift.Lift1J.relabel
        Tile.Construction.Passes.Lift.Lift1J.spellG) p
      (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0))).origin
          suffix.length)
    (Position.translate (Tile.Construction.Passes.Out.BtermLiftJ.P
        (32*((word.bits.length:Int)-1),0,0)) q)) ∈ _
  rw [Position.translate_translate]
  change r.frame.place (Position.translate
    (Position.translate
      ((Tile.Construction.Passes.Lift.Lift1J.liftDriver
          (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG)
          p
        (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0))).origin
            suffix.length)
      (Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0))) q) ∈ _
  rw [offset]
  exact occupied

private theorem previous_map (phi : Position 3 → Position 3)
    (psi : PhysicalTile 3 String → PhysicalTile 3 String)
    (pred : Position 3) (xs : List StringMove) (j : Nat) :
    Tile.Construction.Passes.Tdm.RouteRegistration.previous (phi pred)
      (xs.map (fun m => (phi m.1,psi m.2))) j=
      phi (Tile.Construction.Passes.Tdm.RouteRegistration.previous pred xs j) := by
  cases j with
  | zero => rfl
  | succ k =>
    simp only [Tile.Construction.Passes.Tdm.RouteRegistration.previous,List.getElem?_map]
    cases value : xs[k]? <;> rfl

private theorem previous_append (pred : Position 3) (xs ys : List StringMove)
    (j : Nat) (bound : j≤xs.length) :
    Tile.Construction.Passes.Tdm.RouteRegistration.previous pred (xs++ys) j=
      Tile.Construction.Passes.Tdm.RouteRegistration.previous pred xs j := by
  cases j with
  | zero => rfl
  | succ k =>
    simp only [Tile.Construction.Passes.Tdm.RouteRegistration.previous,
      List.getElem?_append_left (show k<xs.length by omega)]

/-- Recover the actual source move at a particular original segment index.
This uses the original source list, without changing its Fin witness. -/
private theorem source_segment_current (r : Occurrence) (native : List StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (pre segment post : List StringMove) (j : Nat)
    (shape : native=pre++segment++post) (index : r.index.val=pre.length+j)
    (bound : j<segment.length) :
    r.localMove=((segment[j]'bound).1,plainTile r.frame.turn (segment[j]'bound).2) := by
  have actual : (r.source.moves r.frame.turn)[r.index.val]?=some r.localMove :=
    List.getElem?_eq_getElem r.index.isLt
  have lookup : (r.source.moves r.frame.turn)[r.index.val]?=
      some ((segment[j]'bound).1,plainTile r.frame.turn (segment[j]'bound).2) := by
    rw [index,source,framed,List.getElem?_map,shape,List.append_assoc,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left bound,List.getElem?_eq_getElem bound]
    rfl
  exact Option.some.inj (actual.symm.trans lookup)

/-- The original driver's positioned full tiles are exactly the original
station entries, shifted to its suffix-indexed source column. -/
private theorem lift_placed_shape (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (v : Position 3)
    (state : Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool) (k : Nat) :
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    D.placed state bit k=
      ((Tile.Construction.Passes.Lift.Lift1J.ents p bit
          (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).map
        (fun en => (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
                    Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p state bit en))).map
        (translateMove (Position.translate (D.origin k) v)) := by
  simp only [Tile.Construction.Passes.Driver.Driver.placed,
      Tile.Construction.Passes.Lift.Lift1J.liftDriver,List.map_map,Function.comp_apply]
  apply List.map_congr_left
  intro en member
  apply Prod.ext
  · exact Position.translate_translate _ _ _
  · exact (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq p state bit en).symm

/-- Construct the actual first COPY occurrence from its source word. The
complete LU and its outer frame are retained, with no chosen source alias. -/
private theorem copy_first (before : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (pass : Fin 2) (mu : Bool)
    (frame : NativeFrame) (ref : EntryRef) (nonempty : word.bits≠[]) :
    ∃ after : Occurrence, after.source=.copy word p pass mu ∧ after.frame=frame ∧
      after.index.val=0 ∧ after.ref=ref ∧ after.parent=before.ref ∧ after.choice=none ∧
      after.localMove=(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1),plainTile frame.turn
        (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mu)) := by
  let piece:=SourcePiece.copy word p pass mu
  have head : (piece.moves frame.turn).head?=some
      (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1),plainTile frame.turn
        (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mu)) := by
    obtain ⟨b,bits,wordBits⟩ := List.exists_cons_of_ne_nil nonempty
    simp only [piece,SourcePiece.moves,List.head?_map,wordBits,
      Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_head,Option.map_some]
  have positive : 0 < (piece.moves frame.turn).length := by
    cases shape : piece.moves frame.turn with
    | nil => rw [shape] at head; cases head
    | cons x xs => simp
  let after : Occurrence:=⟨ref,before.ref,piece,frame,by trivial,nonempty,
    ⟨0,positive⟩,none,rfl⟩
  refine ⟨after,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  change (piece.moves frame.turn)[0]'positive=_
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem positive] at head
  exact Option.some.inj head

/-- The literal first TRAVEL station of COPY1's target. Its input word,
mode, parity and full reader are fixed by the original handoff. -/
private theorem travel_first (before : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (mu : Tile.Construction.Travel.TrvKey.Mode)
    (frame : NativeFrame) (ref : EntryRef) (nonempty : word.bits≠[]) :
    ∃ after : Occurrence, after.source.context=⟨word,.travel p mu⟩ ∧ after.frame=frame ∧
      after.index.val=0 ∧ after.ref=ref ∧ after.parent=before.ref ∧ after.choice=none ∧
      after.localMove=(pos (-1) 1 1,plainTile frame.turn
        (Tile.Construction.Travel.TrvReader.readerTile p
            (Tile.Construction.Travel.TrvControl.initial mu) false .lu)) ∧
      after.source.producer=pos (-1) 1 0 := by
  have length : 0 < word.bits.length:=List.length_pos_of_ne_nil nonempty
  let column : Fin word.bits.length:=⟨0,length⟩
  let piece:=SourcePiece.travelStation word p mu column
  have origin : columnOrigin word.bits.length 0=pos 0 0 0 := by
    simpa [pos] using Tile.Construction.Dispatch.Cube.columnOrigin_coords word.bits.length 0 length
  have head : (piece.moves frame.turn).head?=some
      (pos (-1) 1 1,plainTile frame.turn
        (Tile.Construction.Travel.TrvReader.readerTile p
            (Tile.Construction.Travel.TrvControl.initial mu) false .lu)) := by
    simp only [piece,SourcePiece.moves,shiftMoves,List.head?_map,
      Tile.Construction.Arm.Parents.Travel.station_head,Option.map_some]
    change some (Position.translate (columnOrigin word.bits.length 0) (pos (-1) 1 1),
      plainTile frame.turn (Tile.Construction.Travel.TrvReader.readerTile p
        (Engine.stateAt (.travel mu) word.bits 0) (word.bits[0]'length) .lu))=_
    rw [origin]
    have zero : pos 0 0 0=(0 : Position 3):=by
      funext axis
      fin_cases axis <;> rfl
    rw [zero]
    simp only [Position.translate,zero_add]
    rfl
  have positive : 0 < (piece.moves frame.turn).length := by
    cases shape : piece.moves frame.turn with
    | nil => rw [shape] at head; cases head
    | cons x xs => simp
  let after : Occurrence:=⟨ref,before.ref,piece,frame,by trivial,nonempty,
    ⟨0,positive⟩,none,rfl⟩
  refine ⟨after,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · change (piece.moves frame.turn)[0]'positive=_
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem positive] at head
    exact Option.some.inj head
  · change Position.translate (columnOrigin word.bits.length 0) (pos (-1) 1 0)=_
    rw [origin]
    funext axis
    fin_cases axis <;> rfl

private theorem framed_last_position (r : Occurrence) (native : List StringMove)
    (label : String) (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (chain : Tile.Construction.Passes.Lift.PaintChain.BondChain
      (native++[(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),
        fun e => if e=Tile.Checker.TreeStock.zm then some label else none)]))
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.localMove.1=Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,7) := by
  have actual : (r.source.moves r.frame.turn).getLast?=some r.localMove := by
    rw [List.getLast?_eq_getElem?,
      show (r.source.moves r.frame.turn).length-1=r.index.val by omega,
      List.getElem?_eq_getElem r.index.isLt]
    rfl
  rw [source,framed,List.getLast?_map] at actual
  cases original : native.getLast? with
  | none => rw [original,Option.map_none] at actual; cases actual
  | some a =>
    rw [original,Option.map_some,Option.some.injEq] at actual
    rw [←actual]
    exact last_position native label chain a original

private theorem lift_last (r : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits)=some key)
    (source : r.source=.lift1 word p key live)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.localMove.1=Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,7) := by
  have nonempty : word.bits≠[] := by
    have h:=r.nonemptyWord
    simpa only [source,SourcePiece.context] using h
  have routeKey : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Lift.Lft1Shear.stationRun p
          Tile.Construction.Passes.Lift.Lft1Control.initial 0 word.bits).2=some key := by
    rw [Tile.Construction.Arm.Parents.lift_stationRun_state]
    exact live
  have chain:=Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_chain p key word.bits nonempty
      routeKey
  rw [Tile.Construction.Passes.Lift.PaintLiftRoute.lu_spelled] at chain
  exact framed_last_position r (Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key word.bits)
      _
    (by rw [source]; rfl) chain last

private theorem copy_last (r : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (pass : Fin 2) (mu : Bool)
    (source : r.source=.copy word p pass mu)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.localMove.1=Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,7) := by
  have nonempty : word.bits≠[] := by
    have h:=r.nonemptyWord
    simpa only [source,SourcePiece.context] using h
  have chain:=Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_chain p pass mu word.bits
      nonempty
  rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copy_lu_spelled] at chain
  exact framed_last_position r (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p pass mu
      word.bits) _
    (by rw [source]; rfl) chain last

/-- Serial advancement uses the existing original choice algorithm. Both
source constructors will derive the zero-choice premise by reduction. -/
private theorem serial_target (r : Occurrence) (ref : EntryRef)
    (zero : ∀ i, r.source.choiceReached i=false)
    (next : r.index.val+1 < (r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref=ref ∧
      after.parent=r.ref ∧ after.choice=none ∧ after.frame=r.frame ∧
      after.predecessorLocal=r.localMove.1 ∧
      after.localMove=(r.source.moves r.frame.turn)[r.index.val+1] := by
  obtain ⟨after,href,parent,source,frame,index,choice⟩ :=
    Tile.Construction.Head.EvenOutRegistration.serial_child r ref next (by
      intro reached; rw [zero] at reached; cases reached)
  have none : after.choice=none := by
    have zeroAfter : after.source.choiceReached after.index.val=false := by
      generalize after.index.val=k
      rw [source,zero]
    have h:=after.choice_eq
    rw [zeroAfter] at h
    cases chosen : after.choice with
    | none => rfl
    | some old => rw [chosen] at h; cases h
  refine ⟨after,SourceGraph.serial r after source.symm frame.symm index choice,
    href,parent,none,frame,?_,?_⟩
  · simpa only [Occurrence.predecessorLocal,index,source,frame,Nat.add_sub_cancel,
      dif_neg (show ¬r.index.val+1=0 by omega),Occurrence.localMove]
  · simp only [Occurrence.localMove,source,frame,index]

/-- Reify an actual exact-next tuple into the original outgoing graph.
The child is still the complete physical placement in the raw history. -/
private theorem serial_node (c : history.NonseedOccurrence) (r : Occurrence)
    (zero : ∀ i, r.source.choiceReached i=false)
    (next : r.index.val+1 < (r.source.moves r.frame.turn).length)
    (out : Direction 3)
    (cell : nbr r.localMove.1 out =
      ((r.source.moves r.frame.turn)[r.index.val+1]'next).1)
    (node : ((history.placement c).position,(history.placement c).tile) =
      (r.frame.place ((r.source.moves r.frame.turn)[r.index.val+1]'next).1,
        ((r.source.moves r.frame.turn)[r.index.val+1]'next).2))
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile (r.frame.direction out)) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=
        (after.position,after.tile) := by
  obtain ⟨after,graph,href,parent,none,frame,pred,move⟩ :=
    serial_target r (.birth (history.rank c)) zero next
  have bond : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      after.tile
      (r.frame.direction out) := by
    change 0 < bondStrength _ _ after.localMove.2 _
    rw [move,←congrArg Prod.snd node]
    exact positive
  refine ⟨after,Tile.Construction.Head.EvenOutRegistration.successor_of_node r after graph parent
    frame pred out ?_ bond,href,parent,none,?_⟩
  · rw [move]
    exact cell
  · rw [node,Occurrence.position,Occurrence.tile,frame,move]

private theorem append_head_lookup {α : Type} (xs ys : List α) (h : α)
    (j : Nat) (head : j+1=xs.length → ys.head?=some h) (bound : j<xs.length) :
    (xs++ys)[j+1]?=(xs++[h])[j+1]? := by
  by_cases inside : j+1<xs.length
  · rw [List.getElem?_append_left inside,List.getElem?_append_left inside]
  · have last : j+1=xs.length := by omega
    rw [last,List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega),Nat.sub_self]
    simpa only [List.head?_eq_getElem?,List.getElem?_cons_zero] using head last

/-- Consume a source-local station check at its exact original global
index. The next item is read from the unchanged full source list. -/
private theorem station_serial_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (zero : ∀ i,r.source.choiceReached i=false)
    (native pre own tail : List StringMove) (offset : Position 3) (terminal : StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (shape : native=pre++own.map (translateMove offset)++tail)
    (j : Nat) (head : j+1=own.length → tail.head?=some (translateMove offset terminal))
    (index : r.index.val=pre.length+j) (bound : j<own.length)
    (B : Finset (Position 3)) (pred : Position 3)
    (initial : r.frame.place (Position.translate offset pred) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (blocked : ∀ q ∈ B,(r.frame.shift offset).place q ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (good : ∀ (anchor : PhysicalTile 3 String)
      (member : anchor ∈ (simulator code hcode hseed).tileSet),
      Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute
        (Coordinates.system (simulator code hcode hseed) r.frame.turn anchor member)
        B pred ((own++[terminal]).map (fun m =>
          (m.1,Coordinates.pull r.frame.turn (plainTile r.frame.turn m.2))))) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  let frame:=r.frame.shift offset
  let xs:=own++[terminal]
  let current:=own[j]'bound
  have nextBound : j+1<xs.length := by simp only [xs,List.length_append,List.length_singleton];omega
  let next:=xs[j+1]'nextBound
  have currentLookup : xs[j]?=some current := by
    rw [List.getElem?_append_left bound,List.getElem?_eq_getElem bound]
  have nextLookup : xs[j+1]?=some next:=List.getElem?_eq_getElem nextBound
  have currentSource:=source_segment_current r native source pre
    (own.map (translateMove offset)) tail j shape index
    (by simpa only [List.length_map] using bound)
  have currentMove : r.localMove=(Position.translate offset current.1,
      plainTile r.frame.turn current.2) := by
    simpa only [List.getElem_map,translateMove,current] using currentSource
  have nextSource : (r.source.moves r.frame.turn)[r.index.val+1]?=
      some (Position.translate offset next.1,plainTile r.frame.turn next.2) := by
    have lookup:=append_head_lookup (own.map (translateMove offset)) tail
      (translateMove offset terminal) j
      (fun last => head (by simpa only [List.length_map] using last))
      (by simpa only [List.length_map] using bound)
    have ext : own.map (translateMove offset)++[translateMove offset terminal]=
        xs.map (translateMove offset) := by
      simp only [xs,List.map_append,List.map_cons,List.map_nil]
    rw [ext,List.getElem?_map,nextLookup,Option.map_some] at lookup
    rw [index,source,framed,List.getElem?_map,shape,List.append_assoc,
      show pre.length+j+1=pre.length+(j+1) by omega,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,lookup]
    rfl
  have serialBound : r.index.val+1<(r.source.moves r.frame.turn).length :=
    (List.getElem?_eq_some_iff.mp nextSource).1
  have nextValue : ((r.source.moves r.frame.turn)[r.index.val+1]'serialBound)=
      (Position.translate offset next.1,plainTile r.frame.turn next.2) :=
    Option.some.inj ((List.getElem?_eq_getElem serialBound).symm.trans nextSource)
  obtain ⟨position,stock,positive,fresh⟩ :=
    Tile.Construction.Select.InteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  change (history.placement c).position=nbr r.position (raw.parent c).direction.opposite at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile
    (raw.parent c).direction.opposite at positive
  let anchor:=(history.placement c).tile
  have anchorMember : anchor ∈ (simulator code hcode hseed).tileSet := by
    rw [Tile.Construction.Platform.Construction.simulator_stock]
    exact stock
  have localGood:=Tile.Construction.Passes.Tdm.RouteRegistration.good_at _ B pred _
    (good anchor anchorMember) j
    (current.1,Coordinates.pull r.frame.turn (plainTile r.frame.turn current.2))
    (next.1,Coordinates.pull r.frame.turn (plainTile r.frame.turn next.2))
    (by rw [List.getElem?_map,currentLookup];rfl)
    (by rw [List.getElem?_map,nextLookup];rfl)
  have previousPaint:=previous_map (fun q => q)
    (fun t => Coordinates.pull r.frame.turn (plainTile r.frame.turn t)) pred xs j
  rw [previousPaint] at localGood
  have occupied:=segment_previous_blocked (code:=code) (hcode:=hcode) (hseed:=hseed)
    r native source pre (own.map (translateMove offset)) tail j shape index
    (by simpa only [List.length_map] using bound) (Position.translate offset pred) initial
  have previousShift:=previous_map (Position.translate offset) (fun t => t) pred own j
  change Tile.Construction.Passes.Tdm.RouteRegistration.previous (Position.translate offset pred)
    (own.map (translateMove offset)) j=
    Position.translate offset (Tile.Construction.Passes.Tdm.RouteRegistration.previous pred own j)
        at previousShift
  rw [previousShift] at occupied
  have prior : frame.place (Tile.Construction.Passes.Tdm.RouteRegistration.previous pred xs j) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
    rw [previous_append pred own [terminal] j bound.le]
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
    exact occupied
  have currentWorld : (r.position,r.tile)=
      (frame.place current.1,plainTile frame.turn current.2) := by
    change (r.frame.place r.localMove.1,r.localMove.2)=_
    rw [currentMove]
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
    rfl
  have node:=local_step_node T c hc a ha parent r registered frame anchor anchorMember B
    (Tile.Construction.Passes.Tdm.RouteRegistration.previous pred xs j)
    (current.1,plainTile frame.turn current.2) (next.1,plainTile frame.turn next.2)
    currentWorld prior blocked localGood
  obtain ⟨out,edge,receivers,other⟩ := localGood
  have nativeEdge : nbr r.localMove.1 out=
      ((r.source.moves r.frame.turn)[r.index.val+1]'serialBound).1 := by
    rw [currentMove,nextValue]
    change nbr (Position.translate offset current.1) out=Position.translate offset next.1
    rw [route_nbr_translate,edge]
  have nativeNode : ((history.placement c).position,(history.placement c).tile)=
      (r.frame.place ((r.source.moves r.frame.turn)[r.index.val+1]'serialBound).1,
        ((r.source.moves r.frame.turn)[r.index.val+1]'serialBound).2) := by
    rw [nextValue]
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place] at node
    exact node
  have nodePosition : (history.placement c).position=
      r.frame.place ((r.source.moves r.frame.turn)[r.index.val+1]'serialBound).1 :=
    congrArg Prod.fst nativeNode
  have direction : (raw.parent c).direction.opposite=r.frame.direction out := by
    apply Tile.Construction.Prefix.StationRoute.nbr_dir_inj (p:=r.position)
    change nbr r.position (raw.parent c).direction.opposite=_
    rw [←position]
    rw [nodePosition]
    change r.frame.place _=nbr (r.frame.place r.localMove.1)
        (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn out)
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,nativeEdge]
  apply serial_node c r zero serialBound out nativeEdge nativeNode
  rw [←direction]
  exact positive

/-- Every route blocker is already written: the guide cells occur in
the completed original station prefix, while the stop is inherited. -/
private theorem lift_route_blocked (r : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (key :
        Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits)=some key)
    (source : r.source=.lift1 word p key live)
    (done : (liftStations word p).length≤r.index.val)
    (q : Position 3) (member : q∈Tile.Construction.Passes.Lift.Lift1RouteJ.BR word.bits.length) :
    r.frame.place q ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.BR,List.mem_toFinset,List.mem_map] at member
  obtain ⟨point,member,rfl⟩ := member
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.blockersR,List.mem_append,List.mem_map,
      List.mem_range,
    List.mem_singleton] at member
  rcases member with ⟨column,bound,rfl⟩ | rfl
  · let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p
        v
    obtain ⟨m,hm,coordinate⟩ := pass_cell_member (Tile.Construction.Passes.Lift.Lift1J.relabel
        Tile.Construction.Passes.Lift.Lift1J.spellG) p v
      (31,8,6) (fun state bit => (Tile.Construction.Passes.Lift.Lift1RouteJ.off_facts p bit
        (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).2) word.bits
            Tile.Construction.Passes.Lift.Lft1Control.initial column bound
    have cell : m.1=Tile.Construction.Passes.Out.BtermLiftJ.P
        (Tile.Construction.Passes.Lift.Lift1RouteJ.guideC column) := by
      rw [coordinate,Position.translate_translate]
      change Position.translate (Position.translate (D.origin (word.bits.length-1-column)) v)
        (Tile.Construction.Passes.Out.BtermLiftJ.P (31,8,6))=_
      rw [lift_column_position word.bits.length (word.bits.length-1-column) column (by omega) p,
        Tile.Construction.Dispatch.Cube.columnOrigin_coords word.bits.length column bound]
      funext axis
      fin_cases axis <;>
        simp [Position.translate,Tile.Construction.Passes.Out.BtermLiftJ.P,
            Tile.Construction.Passes.Lift.Lift1RouteJ.guideC,pos] <;> ring
    apply completed_prefix_blocked r
      (liftStations word p ++ Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
        (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key word.bits.length))
            (liftStations word p) _
      (by rw [source];exact lift_source word p key live r.frame.turn nonempty) rfl done
    exact List.mem_map.mpr ⟨m,hm,cell⟩
  · apply strip_blocked r ⟨.stop,r.frame.place (pos (-1) 8 4)⟩
    unfold Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The route's first predecessor is the actual final station fork, which
is strictly before every route ordinal in the unchanged source list. -/
private theorem lift_route_parent (r : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (key :
        Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits)=some key)
    (source : r.source=.lift1 word p key live)
    (done : (liftStations word p).length≤r.index.val) :
    r.frame.place (Tile.Construction.Passes.Out.BtermLiftJ.P
        ((31,1,0)+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((word.bits.length:Int)-1))) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  have positive : 0<word.bits.length:=List.length_pos_of_ne_nil nonempty
  let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p v
  have present : ∀ (state : Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool),
      ∃ en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p bit
          (Tile.Construction.Passes.Lift.Lft1Control.written state bit),en.c=(31,1,0) := by
    intro state bit
    obtain ⟨en,last,coordinate⟩ := (Tile.Construction.Passes.Lift.Lift1J.allShapes p bit
        (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).last
    exact ⟨en,List.mem_of_getLast? last,coordinate⟩
  obtain ⟨m,hm,coordinate⟩ := pass_cell_member (Tile.Construction.Passes.Lift.Lift1J.relabel
      Tile.Construction.Passes.Lift.Lift1J.spellG) p v
    (31,1,0) present word.bits Tile.Construction.Passes.Lift.Lft1Control.initial
        (word.bits.length-1) (by omega)
  have cell : m.1=Tile.Construction.Passes.Out.BtermLiftJ.P
      ((31,1,0)+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((word.bits.length:Int)-1)) := by
    rw [coordinate,Nat.sub_self,Tile.Construction.Passes.Driver.Driver.origin_zero]
    funext axis
    fin_cases axis <;>
      simp [v,Position.translate,Tile.Construction.Passes.Out.BtermLiftJ.P,
          Tile.Construction.Passes.Lift.Lift1RouteJ.sh32] <;> ring
  apply completed_prefix_blocked r
    (liftStations word p ++ Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
      (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key word.bits.length))
          (liftStations word p) _
    (by rw [source];exact lift_source word p key live r.frame.turn nonempty) rfl done
  exact List.mem_map.mpr ⟨m,hm,cell⟩

/-- The station portion of the original LIFT1 pass advances in its same
source, with actual word-derived control and exact global ordinal. -/
private theorem lift_station_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
        (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits)=some key)
    (source : r.source=.lift1 word p key live)
    (station : r.index.val<(liftStations word p).length) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Lift.Lift1J.spellG) p v
  let route:=Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
      (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key word.bits.length)
  let native:=Tile.Construction.Passes.Lift.Lift1J.passMoves D
      Tile.Construction.Passes.Lift.Lft1Control.initial word.bits++route
  have sourceNative : r.source.moves r.frame.turn=framed r.frame.turn native := by
    rw [source]
    exact lift_source word p key live r.frame.turn nonempty
  obtain ⟨t,member,pre,j,bound,shape,index,old⟩ :=
    pass_ordinal D word.bits Tile.Construction.Passes.Lift.Lft1Control.initial r.index.val station
  obtain ⟨beforeBits,wordShape⟩ := D.mem_stations Tile.Construction.Passes.Lift.Lft1Control.initial
      word.bits t member
  let own:=(Tile.Construction.Passes.Lift.Lift1J.ents p t.2.1
      (Tile.Construction.Passes.Lift.Lft1Control.written t.1 t.2.1)).map
    (fun en => (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
                Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p t.1 t.2.1 en))
  let offset:=Position.translate (D.origin t.2.2.length) v
  let tail:=Tile.Construction.Passes.Lift.Lift1J.passMoves D (D.step t.1 t.2.1) t.2.2++route
  have placed : D.placed t.1 t.2.1 t.2.2.length=own.map (translateMove offset) :=
    lift_placed_shape p v t.1 t.2.1 t.2.2.length
  have fullShape : native=pre++own.map (translateMove offset)++tail := by
    change Tile.Construction.Passes.Lift.Lift1J.passMoves D _ _ ++route=_
    rw [shape,placed]
    simp only [tail,List.append_assoc]
  have localBound : j<own.length := by simpa only [placed,List.length_map] using bound
  have oldParent:=lift_parent_blocked (code:=code) (hcode:=hcode) (hseed:=hseed)
    r word p native sourceNative t.1 t.2.1 t.2.2.length pre tail j
    (by
      change native=pre++D.placed t.1 t.2.1 t.2.2.length++tail
      change Tile.Construction.Passes.Lift.Lift1J.passMoves D _ _ ++route=_
      rw [shape]
      simp only [tail,List.append_assoc])
    index bound old
  have initial : r.frame.place (Position.translate offset
      (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC)) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
    simpa only [offset,D,v,Position.translate,Pi.add_apply,add_assoc] using oldParent
  apply station_serial_node T c hc a ha parent r registered
    (fun i => by rw [source];rfl) native pre own tail offset
    (liftEnd p t.1 t.2.1 key (decide (t.2.2=[]))) sourceNative fullShape
    j (fun _ => lift_following_head p v t.1 t.2.1 t.2.2 key word.bits.length
      (List.length_pos_of_ne_nil nonempty) rfl) index localBound
    (Tile.Construction.Passes.Lift.Lift1J.guardSet t.2.1 (decide (t.2.2=[])))
    (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC) initial
  · intro q hq
    have h:=lift_station_guards (code:=code) (hcode:=hcode) (hseed:=hseed)
      r word (by rw [source];rfl) p beforeBits t.2.2 t.2.1 wordShape q hq
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
    simpa only [offset,D,v,Position.translate,Pi.add_apply,add_assoc] using h
  · intro anchor anchorMember
    by_cases final : t.2.2=[]
    · have stateFinal:=station_final_state D word.bits
        Tile.Construction.Passes.Lift.Lft1Control.initial t member final
      have actualFinal :
          Engine.finalState .lift1 word.bits=Tile.Construction.Passes.Lift.Lft1Control.step t.1
          t.2.1 := by
        change (bitRun (fun (s : Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool) =>
          (Tile.Construction.Passes.Lift.Lft1Control.written s b,
              Tile.Construction.Passes.Lift.Lft1Control.step s b))
          Tile.Construction.Passes.Lift.Lft1Control.initial word.bits).2=_
        rw [bitRun_final]
        exact stateFinal
      have keyFinal : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
          (Tile.Construction.Passes.Lift.Lft1Control.step t.1 t.2.1)=some key := by
        rw [←actualFinal]
        exact live
      simpa only [own,final,decide_true,liftEnd,if_true,List.map_append,
        List.map_cons,List.map_nil,List.map_map,Function.comp_def] using
        lift_final_good (simulator code hcode hseed)
            (by rw [Tile.Construction.Platform.Construction.simulator_stock])
          (by rw [Tile.Construction.Platform.Construction.simulator_glue]) r.frame.turn anchor
              anchorMember
          p t.1 t.2.1 key keyFinal
    · have notFinal : decide (t.2.2=[])=false := by simp [final]
      simpa only [own,notFinal,liftEnd,Bool.false_eq_true,if_false,List.map_append,
        List.map_cons,List.map_nil,List.map_map,Function.comp_def] using
        lift_nonfinal_good (simulator code hcode hseed) (by
            rw [Tile.Construction.Platform.Construction.simulator_stock])
          (by rw [Tile.Construction.Platform.Construction.simulator_glue]) r.frame.turn anchor
              anchorMember p t.1 t.2.1

/-- Nonterminal route indices advance in the original LIFT1 source.
Every guide and the route predecessor are already in its actual cut. -/
private theorem lift_route_serial_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
        (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits)=some key)
    (source : r.source=.lift1 word p key live)
    (done : (liftStations word p).length≤r.index.val)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  let own:=Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
      (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key word.bits.length)
  let native:=liftStations word p++own
  let j:=r.index.val-(liftStations word p).length
  have sourceNative : r.source.moves r.frame.turn=framed r.frame.turn native := by
    rw [source]
    exact lift_source word p key live r.frame.turn nonempty
  have length : (r.source.moves r.frame.turn).length=(liftStations word p).length+own.length := by
    rw [sourceNative,framed,List.length_map,List.length_append]
  have index : r.index.val=(liftStations word p).length+j := by omega
  have bound : j<own.length := by have h:=r.index.isLt;omega
  have next : j+1<own.length := by omega
  have noShift : own.map (translateMove (0 : Position 3))=own := by
    calc
      own.map (translateMove (0 : Position 3))=own.map id := by
        apply List.map_congr_left
        intro m member
        exact Prod.ext (Tile.Construction.Passes.Driver.translate_zero m.1) rfl
      _ = own := List.map_id own
  apply station_serial_node T c hc a ha parent r registered
    (fun i => by rw [source];rfl) native (liftStations word p) own [] 0
    (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),
        Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p.flip 0 (decide (key=.T)))
    sourceNative (by rw [noShift,List.append_nil]) j (fun last => by omega) index bound
    (Tile.Construction.Passes.Lift.Lift1RouteJ.BR word.bits.length)
    (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,1,
        0)+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((word.bits.length:Int)-1)))
  · simpa only [Tile.Construction.Passes.Driver.translate_zero] using
      lift_route_parent (code:=code) (hcode:=hcode) (hseed:=hseed) r word p key live source done
  · intro q hq
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place,zero_add]
    exact lift_route_blocked r word p key live source done q hq
  · intro anchor member
    simpa only [List.map_append,List.map_cons,List.map_nil] using
      lift_route_good (simulator code hcode hseed)
        (by rw [Tile.Construction.Platform.Construction.simulator_stock])
        (by rw [Tile.Construction.Platform.Construction.simulator_glue]) r.frame.turn anchor member
            p key word.bits.length
        (List.length_pos_of_ne_nil nonempty)

/-- The final emitted source move has a complete receiver outside the
source list. It remains the same actual tile of the original stock. -/
private theorem terminal_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (native pre own : List StringMove) (terminal : StringMove)
    (source : r.source.moves r.frame.turn=framed r.frame.turn native)
    (shape : native=pre++own) (done : pre.length≤r.index.val)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length)
    (B : Finset (Position 3)) (pred : Position 3)
    (initial : r.frame.place pred∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (blocked : ∀ q∈B,r.frame.place q∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (good : ∀ (anchor : PhysicalTile 3 String)
      (member : anchor∈(simulator code hcode hseed).tileSet),
      Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute
        (Coordinates.system (simulator code hcode hseed) r.frame.turn anchor member) B pred
        ((own++[terminal]).map (fun m =>
          (m.1,Coordinates.pull r.frame.turn (plainTile r.frame.turn m.2))))) :
    ((history.placement c).position,(history.placement c).tile)=
      (r.frame.place terminal.1,plainTile r.frame.turn terminal.2) := by
  let j:=r.index.val-pre.length
  have length : (r.source.moves r.frame.turn).length=pre.length+own.length := by
    rw [source,framed,List.length_map,shape,List.length_append]
  have index : r.index.val=pre.length+j := by omega
  have bound : j<own.length := by omega
  have endIndex : j+1=own.length := by omega
  let current:=own[j]'bound
  let xs:=own++[terminal]
  have currentLookup : xs[j]?=some current := by
    rw [List.getElem?_append_left bound,List.getElem?_eq_getElem bound]
  have nextLookup : xs[j+1]?=some terminal := by
    rw [endIndex,List.getElem?_append_right (by omega),Nat.sub_self,List.getElem?_cons_zero]
  have move:=source_segment_current r native source pre own [] j
    (by rw [List.append_nil];exact shape) index bound
  change r.localMove=(current.1,plainTile r.frame.turn current.2) at move
  have occupied:=segment_previous_blocked (code:=code) (hcode:=hcode) (hseed:=hseed)
    r native source pre own [] j (by rw [List.append_nil];exact shape) index bound pred initial
  have prior : r.frame.place (Tile.Construction.Passes.Tdm.RouteRegistration.previous pred xs j)∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
    rw [previous_append pred own [terminal] j bound.le]
    exact occupied
  have anchorMember : (history.placement c).tile∈(simulator code hcode hseed).tileSet := by
    rw [Tile.Construction.Platform.Construction.simulator_stock]
    exact (Tile.Construction.Select.InteriorLift.birth_contact T c hc a ha parent).2.1
  have step:=Tile.Construction.Passes.Tdm.RouteRegistration.good_at _ B pred _
    (good _ anchorMember) j
    (current.1,Coordinates.pull r.frame.turn (plainTile r.frame.turn current.2))
    (terminal.1,Coordinates.pull r.frame.turn (plainTile r.frame.turn terminal.2))
    (by rw [List.getElem?_map,currentLookup];rfl)
    (by rw [List.getElem?_map,nextLookup];rfl)
  rw [previous_map (fun q => q)
    (fun t => Coordinates.pull r.frame.turn (plainTile r.frame.turn t)) pred xs j] at step
  apply local_step_node T c hc a ha parent r registered r.frame _ anchorMember B
    (Tile.Construction.Passes.Tdm.RouteRegistration.previous pred xs j)
    (current.1,plainTile r.frame.turn current.2)
    (terminal.1,plainTile r.frame.turn terminal.2) _ prior blocked step
  change (r.frame.place r.localMove.1,r.localMove.2)=_
  rw [move]

/-- The source's last move hands its actual output word to COPY0. The
complete child LU and its frame, reference and choice are preserved. -/
private theorem lift_terminal_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
        (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits)=some key)
    (source : r.source=.lift1 word p key live)
    (done : (liftStations word p).length≤r.index.val)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  let own:=Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
      (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p key word.bits.length)
  let native:=liftStations word p++own
  let endTile:=Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p.flip 0 (decide (key=.T))
  have node : ((history.placement c).position,(history.placement c).tile)=
      (r.frame.place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8)),
          plainTile r.frame.turn endTile) := by
    apply terminal_node T c hc a ha parent r registered native (liftStations word p) own
      (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),endTile)
      (by rw [source];exact lift_source word p key live r.frame.turn nonempty) rfl done last
      (Tile.Construction.Passes.Lift.Lift1RouteJ.BR word.bits.length)
      (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,1,
          0)+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((word.bits.length:Int)-1)))
      (lift_route_parent r word p key live source done)
      (lift_route_blocked r word p key live source done)
    intro anchor member
    simpa only [List.map_append,List.map_cons,List.map_nil] using
      lift_route_good (simulator code hcode hseed)
        (by rw [Tile.Construction.Platform.Construction.simulator_stock])
        (by rw [Tile.Construction.Platform.Construction.simulator_glue]) r.frame.turn anchor member
            p key word.bits.length
        (List.length_pos_of_ne_nil nonempty)
  let nextWord:=word.write r.source.output
  have nextNonempty : nextWord.bits≠[] := by
    have length:=Tile.Construction.Passes.Delay.Generation.output_length Engine.lift1 word.bits
    intro empty
    change r.source.output=[] at empty
    rw [source] at empty
    change Engine.output .lift1 word.bits=[] at empty
    rw [empty] at length
    simp only [List.length_nil] at length
    have positive:=List.length_pos_of_ne_nil nonempty
    omega
  obtain ⟨after,afterSource,afterFrame,first,ref,parentRef,none,move⟩ :=
    copy_first r nextWord p.flip 0 (decide (key=.T)) (r.frame.shift (pos 0 17 7))
      (.birth (history.rank c)) nextNonempty
  have afterPosition : after.position=r.frame.place (pos (-1) 18 8) := by
    change after.frame.place after.localMove.1=_
    rw [afterFrame,move,Tile.Construction.Tower.PredSeams.frame_shift_place]
    apply congrArg r.frame.place
    change pos 0 17 7 + Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1)=pos (-1) 18 8
    funext axis
    fin_cases axis <;> decide
  have afterTile : after.tile=plainTile r.frame.turn endTile := by
    change after.localMove.2=_
    rw [move]
    rfl
  have pred : after.predecessorLocal=pos (-1) 1 0 := by
    rw [Occurrence.predecessorLocal,dif_pos first,afterSource]
    rfl
  have lastPosition:=lift_last r word p key live source last
  have parentPosition : r.position=after.predecessorPosition := by
    change r.frame.place r.localMove.1=after.frame.place after.predecessorLocal
    rw [lastPosition,afterFrame,pred,Tile.Construction.Tower.PredSeams.frame_shift_place]
    apply congrArg r.frame.place
    funext axis
    fin_cases axis <;> decide
  have input : after.inputFace=r.frame.direction Tile.Checker.TreeStock.zm := by
    change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
        after.predecessorLocal)=_
    rw [move,pred,afterFrame]
    rfl
  have graph : SourceGraph r after := by
    apply SourceGraph.handoff r after _ last first none
    rw [source,afterSource,afterFrame]
    dsimp only [nextWord]
    rw [source]
    cases key <;> rfl
  have childPosition : (history.placement c).position=after.position := by
    exact (congrArg Prod.fst node).trans afterPosition.symm
  have childTile : (history.placement c).tile=after.tile :=
    (congrArg Prod.snd node).trans afterTile.symm
  obtain ⟨position,stock,positive,fresh⟩ :=Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  change (history.placement c).position=nbr r.position (raw.parent c).direction.opposite at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile
    (raw.parent c).direction.opposite at positive
  have direction : (raw.parent c).direction.opposite=r.frame.direction
      Tile.Checker.TreeStock.zp := by
    apply Tile.Construction.Prefix.StationRoute.nbr_dir_inj (p:=r.position)
    rw [←position,childPosition,afterPosition]
    change r.frame.place _=nbr (r.frame.place r.localMove.1)
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn Tile.Checker.TreeStock.zp)
    rw [lastPosition,Tile.Construction.Return.KeyedReturnContact.place_nbr]
    apply congrArg r.frame.place
    funext axis
    fin_cases axis <;> decide
  have reverse : after.inputFace.opposite=r.frame.direction Tile.Checker.TreeStock.zp := by
    rw [input]
    exact (Tile.Construction.Family.OwnedFrame.turnJ_opp r.frame.turn
        Tile.Checker.TreeStock.zm).symm
  have successor : SourceSuccessor r after := by
    refine ⟨graph,parentRef,parentPosition,?_,?_⟩
    · rw [input,afterPosition]
      change nbr (r.frame.place _) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn
          Tile.Checker.TreeStock.zm)=_
      rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
      change r.frame.place _=r.frame.place r.localMove.1
      rw [lastPosition]
      apply congrArg r.frame.place
      funext axis
      fin_cases axis <;> decide
    · rw [direction,childTile,←reverse] at positive
      obtain ⟨label,parentFace,childFace⟩ :=Tile.Construction.Orientation.Projection.positive_faces
          _ _ _ positive
      exact ⟨label,by simpa only [Direction.opposite_opposite] using childFace,parentFace⟩
  exact ⟨after,successor,ref,parentRef,none,Prod.ext childPosition childTile⟩

/-- Every original LIFT1 index, including all station blocks, every
emitted keyed-route move and its literal COPY0 handoff. -/
theorem raw_lift1_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
        (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits)=some key)
    (source : r.source=.lift1 word p key live) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  by_cases station : r.index.val<(liftStations word p).length
  · exact lift_station_node T c hc a ha parent r registered word p key live source station
  · have done : (liftStations word p).length≤r.index.val := by omega
    by_cases more : r.index.val+1<(r.source.moves r.frame.turn).length
    · exact lift_route_serial_node T c hc a ha parent r registered word p key live source done more
    · have last : r.index.val+1=(r.source.moves r.frame.turn).length := by have h:=r.index.isLt;omega
      exact lift_terminal_node T c hc a ha parent r registered word p key live source done last

theorem raw_lift1_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
        (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits)=some key)
    (source : r.source=.lift1 word p key live) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,ref,parentRef,none,node⟩ :=
    raw_lift1_node T c hc a ha parent r registered word p key live source
  have binding:=(prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.outgoing after) node.symm
    (Tile.Construction.Select.SeamLifts.outgoing_none_bound after c ref none) trivial ?_ ?_ ?_
  · change after.parent=.birth (history.rank a)
    exact parentRef.trans binding.1
  · rw [registered]
    exact AuthSourceEdge.outgoing r after successor
  · intro d hd;cases hd

/-- Every station index of both original COPY passes advances in the
same source, retaining its actual bit, pass, mode and full coloured tile. -/
private theorem copy_station_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
        (mode : Bool)
    (source : r.source=.copy word p pass mode)
    (station : r.index.val<(Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
        word.bits).length) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
      pass mode)) p v
  let route:=(Tile.Construction.Passes.Lift.Lift1RouteJ.routeR word.bits.length).map
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove
    (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)))
  let native:=Tile.Construction.Passes.Lift.Lift1J.passMoves D
      Tile.Construction.Passes.Lift.CopyFamily.identityState word.bits++route
  have stationsEq : Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
      word.bits=
      Tile.Construction.Passes.Lift.Lift1J.passMoves D
          Tile.Construction.Passes.Lift.CopyFamily.identityState word.bits :=
    copy_stations_driver p pass mode word.bits 0 v (by simp only [Nat.cast_zero,zero_add];rfl)
  have sourceNative : r.source.moves r.frame.turn=framed r.frame.turn native := by
    rw [source]
    have h:=copy_source word p pass mode r.frame.turn nonempty
    rw [stationsEq] at h
    exact h
  obtain ⟨t,member,pre,j,bound,shape,index,old⟩ :=pass_ordinal D word.bits
    Tile.Construction.Passes.Lift.CopyFamily.identityState r.index.val
        (by simpa only [stationsEq] using station)
  rcases t with ⟨state,bit,suffix⟩
  have identity : state=Tile.Construction.Passes.Lift.CopyFamily.identityState :=
    copy_station_identity p pass mode v word.bits (state,bit,suffix) member
  subst state
  obtain ⟨beforeBits,wordShape⟩ :=D.mem_stations
      Tile.Construction.Passes.Lift.CopyFamily.identityState word.bits
    (Tile.Construction.Passes.Lift.CopyFamily.identityState,bit,suffix) member
  let own:=(Tile.Construction.Passes.Lift.Lift1J.ents p bit bit).map
    (fun en => (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
                Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p pass mode bit en))
  let offset:=Position.translate (D.origin suffix.length) v
  let tail:=Tile.Construction.Passes.Lift.Lift1J.passMoves D
      (D.step Tile.Construction.Passes.Lift.CopyFamily.identityState bit) suffix++route
  have step : D.step Tile.Construction.Passes.Lift.CopyFamily.identityState
      bit=Tile.Construction.Passes.Lift.CopyFamily.identityState :=
    Tile.Construction.Passes.Lift.CopyFamily.identity_step bit
  have placed : D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit suffix.length=
      own.map (translateMove offset) :=copy_placed_shape p pass mode v bit suffix.length
  have fullShape : native=pre++own.map (translateMove offset)++tail := by
    change Tile.Construction.Passes.Lift.Lift1J.passMoves D _ _ ++route=_
    rw [shape,placed]
    simp only [tail,List.append_assoc]
  have localBound : j<own.length := by simpa only [placed,List.length_map] using bound
  have oldParent:=copy_parent_blocked (code:=code) (hcode:=hcode) (hseed:=hseed)
    r word p pass mode native sourceNative bit suffix.length pre tail j
    (by
      change native=pre++D.placed Tile.Construction.Passes.Lift.CopyFamily.identityState bit
          suffix.length++tail
      change Tile.Construction.Passes.Lift.Lift1J.passMoves D _ _ ++route=_
      rw [shape]
      simp only [tail,List.append_assoc]) index bound old
  have initial : r.frame.place (Position.translate offset
      (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC))∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
    simpa only [offset,D,v,Position.translate,Pi.add_apply,add_assoc] using oldParent
  apply station_serial_node T c hc a ha parent r registered
    (fun i => by rw [source];rfl) native pre own tail offset
    (copyEnd p pass mode (decide (suffix=[]))) sourceNative fullShape j
    (fun _ => by simpa only [tail,offset,D,route,step] using
      copy_following_head p pass mode v suffix word.bits.length rfl)
    index localBound (Tile.Construction.Passes.Lift.Lift1J.guardSet bit (decide (suffix=[])))
    (Tile.Construction.Passes.Out.BtermLiftJ.P Tile.Construction.Passes.Lift.Lift1J.parentC) initial
  · intro q hq
    have h:=lift_station_guards (code:=code) (hcode:=hcode) (hseed:=hseed)
      r word (by rw [source];rfl) p beforeBits suffix bit wordShape q hq
    have origins : D.origin suffix.length=
        (Tile.Construction.Passes.Lift.Lift1J.liftDriver
            (Tile.Construction.Passes.Lift.Lift1J.relabel
            Tile.Construction.Passes.Lift.Lift1J.spellG) p v).origin suffix.length :=
      driver_origin_eq _ _ p v suffix.length
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
    change r.frame.place (Position.translate (D.origin suffix.length) v+q)∈_
    rw [origins]
    simpa only [v,Position.translate,Pi.add_apply,add_assoc] using h
  · intro anchor anchorMember
    by_cases final : suffix=[]
    · simpa only [own,final,decide_true,copyEnd,if_true,List.map_append,
        List.map_cons,List.map_nil,List.map_map,Function.comp_def] using
        copy_final_good (simulator code hcode hseed)
          (by rw [Tile.Construction.Platform.Construction.simulator_stock])
              (by rw [Tile.Construction.Platform.Construction.simulator_glue])
          r.frame.turn anchor anchorMember p pass mode bit
    · have notFinal : decide (suffix=[])=false := by simp [final]
      simpa only [own,notFinal,copyEnd,Bool.false_eq_true,if_false,List.map_append,
        List.map_cons,List.map_nil,List.map_map,Function.comp_def] using
        copy_nonfinal_good (simulator code hcode hseed)
          (by rw [Tile.Construction.Platform.Construction.simulator_stock])
              (by rw [Tile.Construction.Platform.Construction.simulator_glue])
          r.frame.turn anchor anchorMember p pass mode bit

/-- Every route blocker is already written: the guide cells occur in
the completed original station prefix, while the stop is inherited. -/
private theorem copy_route_blocked (r : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2) (mode : Bool)
    (source : r.source=.copy word p pass mode)
    (done : (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
        word.bits).length≤r.index.val)
    (q : Position 3) (member : q∈Tile.Construction.Passes.Lift.Lift1RouteJ.BR word.bits.length) :
    r.frame.place q ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.BR,List.mem_toFinset,List.mem_map] at member
  obtain ⟨point,member,rfl⟩ := member
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.blockersR,List.mem_append,List.mem_map,
      List.mem_range,
    List.mem_singleton] at member
  rcases member with ⟨column,bound,rfl⟩ | rfl
  · let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
    let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
        pass mode)) p v
    obtain ⟨m,hm,coordinate⟩ := pass_cell_member (Tile.Construction.Passes.Lift.Lift1J.relabel
        (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode)) p v
      (31,8,6) (fun state bit => (Tile.Construction.Passes.Lift.Lift1RouteJ.off_facts p bit
        (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).2) word.bits
            Tile.Construction.Passes.Lift.CopyFamily.identityState column bound
    have cell : m.1=Tile.Construction.Passes.Out.BtermLiftJ.P
        (Tile.Construction.Passes.Lift.Lift1RouteJ.guideC column) := by
      rw [coordinate,Position.translate_translate]
      change Position.translate (Position.translate (D.origin (word.bits.length-1-column)) v)
        (Tile.Construction.Passes.Out.BtermLiftJ.P (31,8,6))=_
      rw [driver_origin_eq _ (Tile.Construction.Passes.Lift.Lift1J.relabel
          Tile.Construction.Passes.Lift.Lift1J.spellG) p v]
      rw [lift_column_position word.bits.length (word.bits.length-1-column) column (by omega) p,
        Tile.Construction.Dispatch.Cube.columnOrigin_coords word.bits.length column bound]
      funext axis
      fin_cases axis <;>
        simp [Position.translate,Tile.Construction.Passes.Out.BtermLiftJ.P,
            Tile.Construction.Passes.Lift.Lift1RouteJ.guideC,pos] <;> ring
    apply completed_prefix_blocked r
      ((Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0 word.bits) ++
          (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR word.bits.length).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove
        (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
            (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode))))
            (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0 word.bits) _
      (by rw [source];exact copy_source word p pass mode r.frame.turn nonempty) rfl done
    have stationsEq:=copy_stations_driver p pass mode word.bits 0 v
      (by simp only [Nat.cast_zero,zero_add];rfl)
    exact List.mem_map.mpr ⟨m,by rw [stationsEq];exact hm,cell⟩
  · apply strip_blocked r ⟨.stop,r.frame.place (pos (-1) 8 4)⟩
    unfold Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The route's first predecessor is the actual final station fork, which
is strictly before every route ordinal in the unchanged source list. -/
private theorem copy_route_parent (r : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2) (mode : Bool)
    (source : r.source=.copy word p pass mode)
    (done : (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
        word.bits).length≤r.index.val) :
    r.frame.place (Tile.Construction.Passes.Out.BtermLiftJ.P
        ((31,1,0)+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((word.bits.length:Int)-1))) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  have positive : 0<word.bits.length:=List.length_pos_of_ne_nil nonempty
  let v:=Tile.Construction.Passes.Out.BtermLiftJ.P (32*((word.bits.length:Int)-1),0,0)
  let D:=Tile.Construction.Passes.Lift.Lift1J.liftDriver
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.spellG2
      pass mode)) p v
  have present : ∀ (state : Tile.Construction.Passes.Lift.Lft1Control.State) (bit : Bool),
      ∃ en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p bit
          (Tile.Construction.Passes.Lift.Lft1Control.written state bit),en.c=(31,1,0) := by
    intro state bit
    obtain ⟨en,last,coordinate⟩ := (Tile.Construction.Passes.Lift.Lift1J.allShapes p bit
        (Tile.Construction.Passes.Lift.Lft1Control.written state bit)).last
    exact ⟨en,List.mem_of_getLast? last,coordinate⟩
  obtain ⟨m,hm,coordinate⟩ := pass_cell_member (Tile.Construction.Passes.Lift.Lift1J.relabel
      (Tile.Construction.Passes.Lift.Lift1J.spellG2 pass mode)) p v
    (31,1,0) present word.bits Tile.Construction.Passes.Lift.CopyFamily.identityState
        (word.bits.length-1) (by omega)
  have cell : m.1=Tile.Construction.Passes.Out.BtermLiftJ.P
      ((31,1,0)+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((word.bits.length:Int)-1)) := by
    rw [coordinate,Nat.sub_self,Tile.Construction.Passes.Driver.Driver.origin_zero]
    funext axis
    fin_cases axis <;>
      simp [v,Position.translate,Tile.Construction.Passes.Out.BtermLiftJ.P,
          Tile.Construction.Passes.Lift.Lift1RouteJ.sh32] <;> ring
  apply completed_prefix_blocked r
    ((Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0 word.bits) ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR word.bits.length).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove
      (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode))))
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0 word.bits) _
    (by rw [source];exact copy_source word p pass mode r.frame.turn nonempty) rfl done
  have stationsEq:=copy_stations_driver p pass mode word.bits 0 v
    (by simp only [Nat.cast_zero,zero_add];rfl)
  exact List.mem_map.mpr ⟨m,by rw [stationsEq];exact hm,cell⟩


/-- Nonterminal route indices advance in the original COPY source.
Every guide and the route predecessor are already in its actual cut. -/
private theorem copy_route_serial_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
        (mode : Bool)
    (source : r.source=.copy word p pass mode)
    (done : (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
        word.bits).length≤r.index.val)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  let own:=(Tile.Construction.Passes.Lift.Lift1RouteJ.routeR word.bits.length).map
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove
    (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)))
  let native:=Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
      word.bits++own
  let j:=r.index.val-(Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
      word.bits).length
  have sourceNative : r.source.moves r.frame.turn=framed r.frame.turn native := by
    rw [source]
    exact copy_source word p pass mode r.frame.turn nonempty
  have length :
      (r.source.moves
      r.frame.turn).length=(Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
      word.bits).length+own.length := by
    rw [sourceNative,framed,List.length_map,List.length_append]
  have index : r.index.val=(Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
      word.bits).length+j := by omega
  have bound : j<own.length := by have h:=r.index.isLt;omega
  have next : j+1<own.length := by omega
  have noShift : own.map (translateMove (0 : Position 3))=own := by
    calc
      own.map (translateMove (0 : Position 3))=own.map id := by
        apply List.map_congr_left
        intro m member
        exact Prod.ext (Tile.Construction.Passes.Driver.translate_zero m.1) rfl
      _ = own := List.map_id own
  apply station_serial_node T c hc a ha parent r registered
    (fun i => by rw [source];rfl) native (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt
        p pass mode 0 word.bits) own [] 0
    (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),copyTerminal p pass mode)
    sourceNative (by rw [noShift,List.append_nil]) j (fun last => by omega) index bound
    (Tile.Construction.Passes.Lift.Lift1RouteJ.BR word.bits.length)
    (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,1,
        0)+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((word.bits.length:Int)-1)))
  · simpa only [Tile.Construction.Passes.Driver.translate_zero] using
      copy_route_parent (code:=code) (hcode:=hcode) (hseed:=hseed) r word p pass mode source done
  · intro q hq
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place,zero_add]
    exact copy_route_blocked r word p pass mode source done q hq
  · intro anchor member
    simpa only [List.map_append,List.map_cons,List.map_nil] using
      copy_route_good (simulator code hcode hseed)
        (by rw [Tile.Construction.Platform.Construction.simulator_stock])
        (by rw [Tile.Construction.Platform.Construction.simulator_glue]) r.frame.turn anchor member
            p pass mode word.bits.length
        (List.length_pos_of_ne_nil nonempty)


/-- The last COPY move hands its actual output to COPY1 or TRAVEL. The
complete child LU and its frame, reference and choice are preserved. -/
private theorem copy_terminal_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
        (mode : Bool)
    (source : r.source=.copy word p pass mode)
    (done : (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
        word.bits).length≤r.index.val)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have nonempty : word.bits≠[] := by simpa only [source,SourcePiece.context] using r.nonemptyWord
  let own:=(Tile.Construction.Passes.Lift.Lift1RouteJ.routeR word.bits.length).map
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove
    (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mode)))
  let native:=Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0
      word.bits++own
  let endTile:=copyTerminal p pass mode
  have node : ((history.placement c).position,(history.placement c).tile)=
      (r.frame.place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8)),
          plainTile r.frame.turn endTile) := by
    apply terminal_node T c hc a ha parent r registered native
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0 word.bits) own
      (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),endTile)
      (by rw [source];exact copy_source word p pass mode r.frame.turn nonempty) rfl done last
      (Tile.Construction.Passes.Lift.Lift1RouteJ.BR word.bits.length)
      (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,1,
          0)+Tile.Construction.Passes.Lift.Lift1RouteJ.sh32 ((word.bits.length:Int)-1)))
      (copy_route_parent r word p pass mode source done)
      (copy_route_blocked r word p pass mode source done)
    intro anchor member
    simpa only [List.map_append,List.map_cons,List.map_nil] using
      copy_route_good (simulator code hcode hseed)
        (by rw [Tile.Construction.Platform.Construction.simulator_stock])
        (by rw [Tile.Construction.Platform.Construction.simulator_glue]) r.frame.turn anchor member
            p pass mode word.bits.length
        (List.length_pos_of_ne_nil nonempty)
  let nextWord:=word.write r.source.output
  have nextNonempty : nextWord.bits≠[] := by
    have length:=Tile.Construction.Passes.Delay.Generation.output_length (Engine.copy pass)
        word.bits
    intro empty
    change r.source.output=[] at empty
    rw [source] at empty
    change Engine.output (.copy pass) word.bits=[] at empty
    rw [empty] at length
    simp only [List.length_nil] at length
    have positive:=List.length_pos_of_ne_nil nonempty
    omega
  have firstTarget : ∃ after : Occurrence, SourceGraph r after ∧
      after.frame=r.frame.shift (pos 0 17 7) ∧ after.index.val=0 ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      after.localMove=(Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1),
          plainTile r.frame.turn endTile) ∧
      after.source.producer=pos (-1) 1 0 := by
    by_cases zero : pass.val=0
    · have passZero : pass=0:=Fin.ext zero
      subst pass
      obtain ⟨after,afterSource,afterFrame,first,ref,parentRef,none,move⟩ :=
        copy_first r nextWord p.flip 1 mode (r.frame.shift (pos 0 17 7))
          (.birth (history.rank c)) nextNonempty
      have graph : SourceGraph r after := by
        apply SourceGraph.handoff r after _ last first none
        rw [source,afterSource,afterFrame]
        dsimp only [nextWord]
        rw [source]
        rfl
      refine ⟨after,graph,afterFrame,first,ref,parentRef,none,?_,?_⟩
      · simpa only [afterFrame,NativeFrame.shift,endTile,copyTerminal,Fin.val_zero,ite_true] using
          move
      · rw [afterSource];rfl
    · have passOne : pass=1:=Fin.ext (by omega)
      subst pass
      obtain ⟨after,context,afterFrame,first,ref,parentRef,none,move,producer⟩ :=
        travel_first r nextWord p.flip (if mode then .T else .D)
          (r.frame.shift (pos 0 17 7)) (.birth (history.rank c)) nextNonempty
      have graph : SourceGraph r after := by
        apply SourceGraph.handoff r after _ last first none
        rw [source,context,afterFrame]
        dsimp only [nextWord]
        rw [source]
        rfl
      refine ⟨after,graph,afterFrame,first,ref,parentRef,none,?_,producer⟩
      have point : pos (-1) 1 1=Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1) := by
        funext axis
        fin_cases axis <;> rfl
      rw [point] at move
      simpa only [afterFrame,NativeFrame.shift,endTile,copyTerminal,Fin.val_one,
        if_neg (by decide : ¬(1:Nat)=0)] using move
  obtain ⟨after,graph,afterFrame,first,ref,parentRef,none,move,producer⟩ :=firstTarget
  have afterPosition : after.position=r.frame.place (pos (-1) 18 8) := by
    change after.frame.place after.localMove.1=_
    rw [afterFrame,move,Tile.Construction.Tower.PredSeams.frame_shift_place]
    apply congrArg r.frame.place
    change pos 0 17 7 + Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1)=pos (-1) 18 8
    funext axis
    fin_cases axis <;> decide
  have afterTile : after.tile=plainTile r.frame.turn endTile := by
    change after.localMove.2=_
    rw [move]
  have pred : after.predecessorLocal=pos (-1) 1 0 := by
    rw [Occurrence.predecessorLocal,dif_pos first,producer]
  have lastPosition:=copy_last r word p pass mode source last
  have parentPosition : r.position=after.predecessorPosition := by
    change r.frame.place r.localMove.1=after.frame.place after.predecessorLocal
    rw [lastPosition,afterFrame,pred,Tile.Construction.Tower.PredSeams.frame_shift_place]
    apply congrArg r.frame.place
    funext axis
    fin_cases axis <;> decide
  have input : after.inputFace=r.frame.direction Tile.Checker.TreeStock.zm := by
    change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
        after.predecessorLocal)=_
    rw [move,pred,afterFrame]
    rfl
  have childPosition : (history.placement c).position=after.position := by
    exact (congrArg Prod.fst node).trans afterPosition.symm
  have childTile : (history.placement c).tile=after.tile :=
    (congrArg Prod.snd node).trans afterTile.symm
  obtain ⟨position,stock,positive,fresh⟩ :=Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  change (history.placement c).position=nbr r.position (raw.parent c).direction.opposite at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile
    (raw.parent c).direction.opposite at positive
  have direction : (raw.parent c).direction.opposite=r.frame.direction
      Tile.Checker.TreeStock.zp := by
    apply Tile.Construction.Prefix.StationRoute.nbr_dir_inj (p:=r.position)
    rw [←position,childPosition,afterPosition]
    change r.frame.place _=nbr (r.frame.place r.localMove.1)
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn Tile.Checker.TreeStock.zp)
    rw [lastPosition,Tile.Construction.Return.KeyedReturnContact.place_nbr]
    apply congrArg r.frame.place
    funext axis
    fin_cases axis <;> decide
  have reverse : after.inputFace.opposite=r.frame.direction Tile.Checker.TreeStock.zp := by
    rw [input]
    exact (Tile.Construction.Family.OwnedFrame.turnJ_opp r.frame.turn
        Tile.Checker.TreeStock.zm).symm
  have successor : SourceSuccessor r after := by
    refine ⟨graph,parentRef,parentPosition,?_,?_⟩
    · rw [input,afterPosition]
      change nbr (r.frame.place _) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn
          Tile.Checker.TreeStock.zm)=_
      rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
      change r.frame.place _=r.frame.place r.localMove.1
      rw [lastPosition]
      apply congrArg r.frame.place
      funext axis
      fin_cases axis <;> decide
    · rw [direction,childTile,←reverse] at positive
      obtain ⟨label,parentFace,childFace⟩ :=Tile.Construction.Orientation.Projection.positive_faces
          _ _ _ positive
      exact ⟨label,by simpa only [Direction.opposite_opposite] using childFace,parentFace⟩
  exact ⟨after,successor,ref,parentRef,none,Prod.ext childPosition childTile⟩


/-- Every original COPY index, including all station blocks, every
emitted keyed-route move and its literal COPY1/TRAVEL handoff. -/
theorem raw_copy_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
        (mode : Bool)
    (source : r.source=.copy word p pass mode) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  by_cases station : r.index.val<(Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass
      mode 0 word.bits).length
  · exact copy_station_node T c hc a ha parent r registered word p pass mode source station
  · have done : (Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p pass mode 0 word.bits).length≤r.index.val := by omega
    by_cases more : r.index.val+1<(r.source.moves r.frame.turn).length
    · exact copy_route_serial_node T c hc a ha parent r registered word p pass mode source done more
    · have last : r.index.val+1=(r.source.moves r.frame.turn).length := by have h:=r.index.isLt;omega
      exact copy_terminal_node T c hc a ha parent r registered word p pass mode source done last

theorem raw_copy_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (pass : Fin 2)
        (mode : Bool)
    (source : r.source=.copy word p pass mode) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,ref,parentRef,none,node⟩ :=
    raw_copy_node T c hc a ha parent r registered word p pass mode source
  have binding:=(prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.outgoing after) node.symm
    (Tile.Construction.Select.SeamLifts.outgoing_none_bound after c ref none) trivial ?_ ?_ ?_
  · change after.parent=.birth (history.rank a)
    exact parentRef.trans binding.1
  · rw [registered]
    exact AuthSourceEdge.outgoing r after successor
  · intro d hd;cases hd


#check @raw_copy_node
#print axioms raw_copy_node
#check @raw_copy_admitted
#print axioms raw_copy_admitted
#check @copy_terminal_node
#print axioms copy_terminal_node
#check @copy_route_serial_node
#print axioms copy_route_serial_node
#check @copy_route_blocked
#print axioms copy_route_blocked
#check @copy_route_parent
#print axioms copy_route_parent
#check @copy_station_node
#print axioms copy_station_node
#check @copy_parent_blocked
#print axioms copy_parent_blocked
#check @copy_following_head
#print axioms copy_following_head
#check @copy_parent_member
#print axioms copy_parent_member
#check @copy_stations_driver
#print axioms copy_stations_driver
#check @copy_station_identity
#print axioms copy_station_identity
#check @copy_placed_shape
#print axioms copy_placed_shape
#check @raw_lift1_node
#print axioms raw_lift1_node
#check @raw_lift1_admitted
#print axioms raw_lift1_admitted
#check @lift_route_serial_node
#print axioms lift_route_serial_node
#check @lift_route_blocked
#print axioms lift_route_blocked
#check @lift_route_parent
#print axioms lift_route_parent
#check @pass_cell_member
#print axioms pass_cell_member
#check @lift_station_node
#print axioms lift_station_node
#check @station_serial_node
#print axioms station_serial_node
#check @lift_following_head
#print axioms lift_following_head
#check @lift_placed_shape
#print axioms lift_placed_shape
#check @source_segment_current
#print axioms source_segment_current
#check @local_step_node
#print axioms local_step_node
#check @lift_column_position
#print axioms lift_column_position
#check @lift_station_guards
#print axioms lift_station_guards
#check @segment_previous_blocked
#print axioms segment_previous_blocked
#check @lift_parent_blocked
#print axioms lift_parent_blocked
#check @lift_parent_member
#print axioms lift_parent_member
#check @initial_parent_position
#print axioms initial_parent_position
#check @parent_strip_blocked
#print axioms parent_strip_blocked
#check @station_final_state
#print axioms station_final_state
#check @guards_blocked
#print axioms guards_blocked
#check @good_node
#print axioms good_node
#check @RouteGeometry.source_shape
#print axioms RouteGeometry.source_shape
#check @lift_route_good
#print axioms lift_route_good
#check @copy_route_good
#print axioms copy_route_good
#check @lift_final_good
#print axioms lift_final_good
#check @copy_final_good
#print axioms copy_final_good
#check @lift_lu_fibre
#print axioms lift_lu_fibre
#check @copy_lu_fibre
#print axioms copy_lu_fibre
#check @lift_nonfinal_good
#print axioms lift_nonfinal_good
#check @copy_nonfinal_good
#print axioms copy_nonfinal_good
#check @StationGeometry.receiver
#print axioms StationGeometry.receiver
#check @StationGeometry.lift_good
#print axioms StationGeometry.lift_good
#check @StationGeometry.copy_good
#print axioms StationGeometry.copy_good
#check @Coordinates.incoming
#print axioms Coordinates.incoming
#check @Coordinates.step_to_world
#print axioms Coordinates.step_to_world
#check @copy_first
#print axioms copy_first
#check @travel_first
#print axioms travel_first
#check @lift_source
#print axioms lift_source
#check @copy_source
#print axioms copy_source
#check @pass_ordinal
#print axioms pass_ordinal
#check @prefix_blocked
#print axioms prefix_blocked
#check @segment_prefix_blocked
#print axioms segment_prefix_blocked
#check @lift_last
#print axioms lift_last
#check @copy_last
#print axioms copy_last
#check @serial_node
#print axioms serial_node

end Tile.Construction.Passes.Lift.LftCopyRegistration
