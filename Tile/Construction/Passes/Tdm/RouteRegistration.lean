/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Tdm.RouteDir
import Tile.Construction.Passes.Lift.LftCopyGrammar
import Tile.Construction.Passes.Out.OutgoingSource
import Tile.Construction.Passes.Tdm.StripWriters
import Tile.Construction.Passes.Tdm.TdnParents
import Tile.Construction.Select.ReturnRegistration
import Tile.Construction.Orientation.SelectInput
import Tile.Construction.Passes.Tdm.StationRegistration
import Tile.Construction.Passes.Delay.TailRegistration
import Tile.Construction.Passes.Delay.StemClash

/-! Source-context recovery for original TDM route receivers. The recursive
no-launch domain excludes both the genuine final DELAY launch and a shear
of a launch. It will be produced from actual emitted receiving support;
no whole-stock ownership conclusion is inferred from the parser alone. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Tdm.RouteRegistration
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (yp ym)
open Tile.Construction.Passes.Tdm.Core (Pass Mode)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Tdm.RouteRef (spellTM)
open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)
open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow rsplit_comma)

/-- Recover every source parameter from two original nonlaunch base labels.
The existing phi proof exposes the untouched two-character mode suffix. -/
theorem base_context (j j' : Pass) (mu mu' : Mode) (p p' : Bool)
    (l l' : LR) (hl : NotShear l) (hl' : NotShear l')
    (hn : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l)
        (hn' : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l')
    (equal : (spellTM j mu p l).toList=(spellTM j' mu' p' l').toList) :
    j=j' ∧ mu=mu' ∧ p=p' ∧ l=l' := by
  have nl : l ≠ .launch := by intro h; subst l; exact hn
  have nl' : l' ≠ .launch := by intro h; subst l'; exact hn'
  have mapped := congrArg (List.map phi) equal
  rw [Tile.Construction.Passes.Tdm.RouteDir.phi_spellTM j mu p l hl (fun h => (nl h).elim),
    Tile.Construction.Passes.Tdm.RouteDir.phi_spellTM j' mu' p' l' hl' (fun h => (nl' h).elim)]
        at mapped
  obtain ⟨base,mode⟩ := List.append_inj' mapped
    ((Tile.Construction.Passes.Tdm.LabelDir.modeStr_len mu).trans
        (Tile.Construction.Passes.Tdm.LabelDir.modeStr_len mu').symm)
  obtain ⟨pass,parity,label⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.spellT_inj_base
    (castP j) (castP j') p p' l l' hl hl' base
  have passEq : j=j' := by
    apply Fin.ext
    exact congrArg (fun k : Tile.Construction.Passes.Tdn.Core.Pass => k.val) pass
  have modeEq : mu=mu' := by
    cases mu <;> cases mu' <;> first | rfl | (simp [modeStr] at mode)
  exact ⟨passEq,modeEq,parity,label⟩

/-- Source contexts remain recoverable through the original single shear.
Recursive no-launch is required on both sides, not just top-level inequality. -/
theorem context (j j' : Pass) (mu mu' : Mode) (p p' : Bool)
    (l l' : LR) (hl : Shallow l) (hl' : Shallow l')
    (hn : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l)
        (hn' : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l')
    (equal : spellTM j mu p l=spellTM j' mu' p' l') :
    j=j' ∧ mu=mu' ∧ p=p' ∧ l=l' := by
  have eqList := congrArg String.toList equal
  have heads := Tile.Construction.Passes.Tdm.RouteDir.codeTM_eq hl hl' eqList
  rcases l with
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨a,i⟩ | _ <;>
  rcases l' with
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨b,k⟩ | _
  all_goals first
    | exact absurd hl id
    | exact absurd hl' id
    | exact hn.elim
    | exact hn'.elim
    | (dsimp only [Tile.Construction.Passes.Delay.SpellFaithful2.codeT] at heads; omega)
    | exact base_context j j' mu mu' p p' _ _ trivial trivial hn hn' eqList
    | (
        rw [Tile.Construction.Passes.Tdm.RouteDir.shearTM_toList,
            Tile.Construction.Passes.Tdm.RouteDir.shearTM_toList] at eqList
        have inner := (List.append_cancel_left_eq _ _ _).mp eqList
        obtain ⟨body,rfl⟩ := rsplit_comma i k inner
        obtain ⟨rfl,rfl,rfl,rfl⟩ := base_context j j' mu mu' p p' a b hl hl' hn hn' body
        exact ⟨rfl,rfl,rfl,rfl⟩)

/-- Actual emitted blocks, excluding the prospective next-pass LU. -/
def actualE : List Tile.Construction.Passes.Tdn.RouteJ.EntR :=
  Tile.Construction.Passes.Tdn.RouteJ.eT ++ Tile.Construction.Passes.Tdn.RouteJ.eLo true ++
      Tile.Construction.Passes.Tdn.RouteJ.eLo false ++
    Tile.Construction.Passes.Tdn.RouteJ.eW ++ Tile.Construction.Passes.Tdn.RouteJ.eH

namespace ActualInput
open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR setFaceR)
open Tile.Construction.Passes.Tdn.RouteJ (shiftedT crossedGlueT bridgeTileT bridgeMovesT
    beforeBridgeT
  afterBridgeT shearGoT shearMovesT)
open Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain
    (GoodLabel TileGood YNoLaunch AllGood RawGood
  allGood_cons allGood_append rawGood_cons setFace_good)

/-- The negative shear changes bridge directions, not its label invariant. -/
private theorem bridge_good (g : LR) (up : Bool) (k : Fin 7) (hg : g ≠ .launch) :
    TileGood (bridgeTileT g up k) := by
  intro e l h
  simp only [bridgeTileT] at h
  split_ifs at h <;> cases h <;> exact hg

private theorem bridges_good (a b : MoveR) (g : LR) (up : Bool) (hg : g ≠ .launch) :
    AllGood (bridgeMovesT a b g up) := by
  intro m hm
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
  exact bridge_good g up k hg

private theorem before_good (a : MoveR) (g : LR) (up : Bool)
    (ha : TileGood a.2) (hg : g ≠ .launch) :
    TileGood (beforeBridgeT a g up).2 :=
  setFace_good _ _ _ ha (by rintro l ⟨⟩; exact hg)

private theorem after_good (a : MoveR) (g : LR) (up : Bool)
    (ha : TileGood a.2) (hg : g ≠ .launch) :
    TileGood (afterBridgeT a g up).2 :=
  setFace_good _ _ _ (setFace_good _ _ _ ha (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hg)

private theorem go_good (oldPrev shiftedPrev : MoveR) (xs : List MoveR)
    (hraw : YNoLaunch oldPrev.2) (hprev : TileGood shiftedPrev.2)
    (hxs : RawGood xs) : AllGood (shearGoT oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGoT,AllGood] using hprev
  | cons cur rest ih =>
    rw [rawGood_cons] at hxs
    have hnext : TileGood (shiftedT cur).2 := hxs.1.2
    have hup : crossedGlueT oldPrev true ≠ .launch :=
      Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.crossed_ne_launch oldPrev hraw true
    have hdown : crossedGlueT oldPrev false ≠ .launch :=
      Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.crossed_ne_launch oldPrev hraw false
    simp only [shearGoT]
    split
    · rw [allGood_append,allGood_cons]
      exact ⟨⟨before_good _ _ _ hprev hup,bridges_good _ _ _ _ hup⟩,
        ih _ _ hxs.1.1 (after_good _ _ _ hnext hup) hxs.2⟩
    · split
      · rw [allGood_append,allGood_cons]
        exact ⟨⟨before_good _ _ _ hprev hdown,bridges_good _ _ _ _ hdown⟩,
          ih _ _ hxs.1.1 (after_good _ _ _ hnext hdown) hxs.2⟩
      · rw [allGood_cons]
        exact ⟨hprev,ih _ _ hxs.1.1 hnext hxs.2⟩

private theorem moves_good (xs : List MoveR) (hxs : RawGood xs) :
    AllGood (shearMovesT xs) := by
  cases xs with
  | nil => simp [shearMovesT,AllGood]
  | cons first rest =>
    rw [rawGood_cons] at hxs
    exact go_good _ _ _ hxs.1.1 hxs.1.2 hxs.2

private theorem annotated_tile (pr : Tile.Construction.Passes.Out.BtermLiftJ.Pt) (xs : List MoveR)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) (hen : en ∈
        Tile.Construction.Passes.Tdn.RouteJ.annotateR pr xs) :
    ∃ m ∈ xs, en.t=m.2 := by
  induction xs generalizing pr with
  | nil => cases hen
  | cons m rest ih =>
    simp only [Tile.Construction.Passes.Tdn.RouteJ.annotateR,List.mem_cons] at hen
    rcases hen with rfl | hen
    · exact ⟨m,List.mem_cons_self,rfl⟩
    · obtain ⟨n,hn,equal⟩ := ih _ hen
      exact ⟨n,List.mem_cons_of_mem _ hn,equal⟩

/-- Original raw-block certificates and structural shear induction exclude
sheared launch on every emitted route tile face, without a new decision table. -/
theorem tile_good (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) (hen : en ∈ actualE) :
    TileGood en.t := by
  simp only [actualE,List.mem_append] at hen
  rcases hen with (((hen | hen) | hen) | hen) | hen
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.rawT_good m hm
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ (Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.rawLo_good true) m
        hm
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ (Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.rawLo_good false) m
        hm
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact (Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.rawW_good m hm).2
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.rawH_good m hm
end ActualInput

/-- Both recursive parser-domain restrictions come from the actual receiver,
including bridges; the reference stock's extra LU is not emitted. -/
theorem actual_receiving_domain (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ actualE) :
    Shallow (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) ∧
      Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch
          (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) := by
  have all : en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE :=
      List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen
  have shallow := Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en all
  refine ⟨shallow,Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.noLaunch_of_shallow _
      shallow ?_ ?_⟩
  · have labels := Tile.Construction.Passes.Tdn.RouteJ.nodup_all
    have decomposition : Tile.Construction.Passes.Tdn.RouteJ.allE=actualE ++
        [Tile.Construction.Passes.Tdn.RouteJ.luE] := rfl
    have lu : Tile.Construction.Passes.Tdn.RouteJ.inLabR
        Tile.Construction.Passes.Tdn.RouteJ.luE=LR.launch := rfl
    rw [decomposition,List.map_append,List.map_cons,List.map_nil,lu] at labels
    exact (List.nodup_append.mp labels).2.2 _ (List.mem_map_of_mem hen) _ (by simp)
  · intro n equal
    have good := ActualInput.tile_good en hen en.ind _
      (Tile.Construction.Passes.Tdn.RouteJ.inFaceR en (Tile.Construction.Passes.Tdn.RouteJ.faces_all
          en all).1)
    rw [equal] at good
    exact good rfl

/-- The source constructor calls precisely the already checked TDM spelling. -/
theorem source_spell (j : Pass) (mu p : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mu p=spellTM j mu p := by
  funext l
  induction l with
  | shear l k ih =>
    simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell,spellTM,ih]
  | _ => rfl

/-- Full emitted route tiles retain their original source entry. The
prospective LU in the reference route is absent from this statement. -/
theorem body_entry {L : Type} [DecidableEq L]
    (M : PhysicalTile 3 LR → PhysicalTile 3 L) (n : Nat)
    (move : PhysicalMove 3 L) (member : move ∈ Tile.Construction.Passes.Tdn.RouteJ.routeBody M n) :
    ∃ en ∈ actualE,move.2=M en.t := by
  have tail : ∀ x ∈ Tile.Construction.Passes.Tdn.RouteJ.eT,x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have lo : ∀ b,∀ x ∈ Tile.Construction.Passes.Tdn.RouteJ.eLo b,x ∈ actualE := by
    intro b x hx
    cases b <;> simp only [actualE,List.mem_append]
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
  have west : ∀ x ∈ Tile.Construction.Passes.Tdn.RouteJ.eW,x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]; exact Or.inl (Or.inr hx)
  have head : ∀ x ∈ Tile.Construction.Passes.Tdn.RouteJ.eH,x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]; exact Or.inr hx
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeBody,Tile.Construction.Passes.Tdn.RouteJ.segG,
      List.mem_append,
    List.mem_map,List.mem_flatMap] at member
  rcases member with ⟨en,hen,rfl⟩ | ⟨i,hi,⟨en,hen,rfl⟩⟩ | ⟨en,hen,rfl⟩
  · exact ⟨en,tail en hen,rfl⟩
  · refine ⟨en,?_,rfl⟩
    rcases hen with lower | we
    · exact lo _ en lower
    · exact west en we
  · exact ⟨en,head en hen,rfl⟩

/-- Rendering changes tile payloads only; segment order and all positions
are the original symbolic routeBody, including arbitrary station count. -/
theorem body_map {L K : Type} [DecidableEq L] [DecidableEq K]
    (M : PhysicalTile 3 LR → PhysicalTile 3 L)
    (F : PhysicalTile 3 L → PhysicalTile 3 K) (n : Nat) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody M n).map (fun m => (m.1,F m.2))=
      Tile.Construction.Passes.Tdn.RouteJ.routeBody (fun t => F (M t)) n := by
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeBody,Tile.Construction.Passes.Tdn.RouteJ.segG,
      List.map_append,
    List.map_flatMap,List.map_map]
  rfl

theorem source_moves (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (j : Pass)
    (mu p : Bool)
    (f : Fin 4) :
    (Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.tdmRoute word j mu p).moves f=
      Tile.Construction.Passes.Tdn.RouteJ.routeBody
        (fun t =>
            Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Lift.Lift1J.relabel
            (spellTM j mu p) t))
        word.bits.length := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.moves,
      Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,
    source_spell]
  exact body_map _ _ _

open Tile.Construction.Passes.Out.OutgoingSource

private theorem route_choice_none (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p) : r.choice=none := by
  have chosen := r.choice_eq
  have zero : r.source.choiceReached r.index.val=false := by
    generalize r.index.val=k
    rw [source]
    rfl
  rw [zero] at chosen
  cases eq : r.choice with
  | none => rfl
  | some v => rw [eq] at chosen; cases chosen

/-- The actual route endpoint is the original head gate, not the LU
appended by the reference route. This equality keeps the entire tile. -/
theorem source_gate (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.localMove=(Tile.Checker.TreeStock.pos (-1) 18 (-7),
      Tile.Construction.Frames.Frozen.tile r.frame.turn
        (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile j mu p
          (.base (.head Tile.Construction.Native.KeyData.gateIdx)))) := by
  obtain ⟨en,headLast,cell,tile⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  have endpoint : (r.source.moves r.frame.turn).getLast?=some
      (Tile.Checker.TreeStock.pos (-1) 18 (-7),
        Tile.Construction.Frames.Frozen.tile r.frame.turn
          (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile j mu p
            (.base (.head Tile.Construction.Native.KeyData.gateIdx)))) := by
    rw [source,source_moves]
    simp only [Tile.Construction.Passes.Tdn.RouteJ.routeBody,List.getLast?_append,List.getLast?_map,
        headLast,
      Option.map_some,Option.orElse_some]
    apply congrArg some
    simp only [Tile.Construction.Passes.Tdn.RouteJ.mvS,cell,tile,
        Tile.Construction.Passes.Tdn.RouteJ.sh32,Int.mul_zero]
    apply Prod.ext
    · rfl
    · rw [Tile.Construction.Passes.Tdm.RouteRef.roleTileL_spellM]
  rw [List.getLast?_eq_getElem?,show (r.source.moves r.frame.turn).length-1=r.index.val by omega,
    List.getElem?_eq_getElem r.index.isLt] at endpoint
  exact Option.some.inj endpoint

/-- The existing reference route supplies geometry and masks only; its
receiver law is not used as a claim about the installed whole inventory. -/
theorem reference_good (n : Nat) (positive : 1≤n) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute Tile.Construction.Passes.Tdn.RouteJ.routeSys
        (Tile.Construction.Passes.Tdn.RouteJ.BR n)
      (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,1,0)+Tile.Construction.Passes.Tdn.RouteJ.sh32
          ((n : Int)-1)))
      (Tile.Construction.Passes.Tdn.RouteJ.routeM (Tile.Construction.Passes.Lift.Lift1J.relabel
          (Tile.Construction.Passes.Tdn.RouteJ.tagR 0 false)) n) := by
  apply Tile.Construction.Passes.Tdn.RouteJ.good_routeM
  · intro en hen next hnext different face
    exact Tile.Construction.Passes.Tdn.RouteJ.recvR_next 0 false en next hnext face
  · intro en hen e different blank
    exact Tile.Construction.Passes.Tdn.RouteJ.recvR_blank _ _
        (by simp only [Tile.Construction.Passes.Lift.Lift1J.relabel,blank,Option.map_none])
  · exact positive

/-- Original previous cell at a natural ordinal, without dependent Fin
transport or a promise that a future route tile is already occupied. -/
def previous {L : Type} (pred : Position 3) (xs : List (PhysicalMove 3 L)) : Nat → Position 3
  | 0 => pred
  | k+1 => ((xs[k]?).map Prod.fst).getD pred

/-- Extract the actual next step of an existing checked route at any
ordinal. This is structural list recursion, with no length enumeration. -/
theorem good_at {L : Type} [DecidableEq L] (S : Tile.ATAM.System 3 L)
    (B : Finset (Position 3)) (pred : Position 3) (xs : List (PhysicalMove 3 L))
    (good : Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute S B pred xs)
    (i : Nat) (a b : PhysicalMove 3 L)
    (current : xs[i]?=some a) (next : xs[i+1]?=some b) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodStep S B (previous pred xs i) a b := by
  induction xs generalizing pred i with
  | nil => simp at current
  | cons first rest ih =>
    cases rest with
    | nil =>
      have bound := (List.getElem?_eq_some_iff.mp next).1
      simp only [List.length_cons,List.length_nil] at bound
      omega
    | cons second rest =>
      change Tile.Construction.Passes.Out.BtermLiftJ.GoodStep S B pred first second ∧
        Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute S B first.1 (second::rest) at good
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at current
        simp only [Nat.zero_add,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.some.injEq] at next
        subst a; subst b
        exact good.1
      | succ i =>
        have same : previous pred (first::second::rest) (i+1)=
            previous first.1 (second::rest) i := by
          cases i with
          | zero => rfl
          | succ k =>
            have bound : k < (second::rest).length := by
              have h := (List.getElem?_eq_some_iff.mp current).1
              simp only [List.length_cons] at h ⊢
              omega
            simp only [previous,List.getElem?_cons_succ,List.getElem?_eq_getElem bound,
              Option.map_some,Option.getD_some]
        rw [same]
        exact ih first.1 good.2 i current next

open Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Out.OutgoingPassWriters
open Tile.Construction.Passes.Out.OutgoingStationChain

/-- The literal original guide ordinal already used by the checked DELAY
source has the same point in the shared original FAN guide path. -/
private theorem station_guide_position (word : WordVersion) (j : Pass) (mu p : Bool)
    (column : Fin word.bits.length) (f : Fin 4) :
    ∃ i : Fin ((SourcePiece.tdmStation word j mu p column).moves f).length,
      (((SourcePiece.tdmStation word j mu p column).moves f).get i).1=
        Position.translate (columnOrigin word.bits.length column.val)
          (Tile.Checker.TreeStock.pos 31 8 6) := by
  let i : Fin 63 := ⟨40,by decide⟩
  have point : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i=(31,8,6) := by
      decide +kernel
  let tile := GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel (j,mu,p))
    (Tile.Construction.Passes.Tdm.GuideFamily.baseTile i)
  have native : (Tile.Checker.TreeStock.pos 31 8 6,tile) ∈
      Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p
          (word.bits[column.val]'column.isLt) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.tdmStation
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨i,List.mem_finRange _,?_⟩
    rw [point]
    rfl
  have member : (Position.translate (columnOrigin word.bits.length column.val)
      (Tile.Checker.TreeStock.pos 31 8 6),plainTile f tile) ∈
        (SourcePiece.tdmStation word j mu p column).moves f := by
    apply List.mem_map.mpr
    refine ⟨_,List.mem_map.mpr ⟨_,native,rfl⟩,rfl⟩
  obtain ⟨index,eq⟩ := List.mem_iff_get.mp member
  exact ⟨index,congrArg Prod.fst eq⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Route entry is genuinely after all original station columns, at their
actual earlier Tower ranks; no completed-pass premise is supplied by a caller. -/
theorem station_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (mu p : Bool)
    (source : r.source=.tdmRoute word j mu p)
    (column : Fin word.bits.length)
    (index : Fin ((SourcePiece.tdmStation word j mu p column).moves r.frame.turn).length) :
    ∃ (b : history.NonseedOccurrence) (hb : history.rank b<history.rank a)
      (w : Occurrence), (T.1 b (lt_trans hb ha)).source=.outgoing w ∧
      w.source=.tdmStation word j mu p column ∧ w.frame=r.frame ∧ w.index.val=index.val := by
  exact route_station_writer T
    (Tile.Construction.Passes.Tdm.StripWriters.tdmFamily (code:=code) (hcode:=hcode) (hseed:=hseed)
        word j mu p)
    a ha r registered (by rw [source]; trivial)
    (fun r' same entry => by simp only [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.IsEntry,
                                same,source] at entry)
    (fun before join => by
      rw [source] at join
      cases join with
      | tdmReset _ _ _ _ c final => exact ⟨c,final,rfl⟩)
    column index

/-- An actual route birth cannot occupy an original guide cap: its full
source station writer is strictly earlier in the same actual Tower. -/
theorem guide_not_birth {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (mu p : Bool)
    (source : r.source=.tdmRoute word j mu p) (column : Fin word.bits.length)
    (position : r.frame.place (Position.translate (columnOrigin word.bits.length column.val)
      (Tile.Checker.TreeStock.pos 31 8 6))=(history.placement c).position) : False := by
  obtain ⟨index,eq⟩ := station_guide_position word j mu p column r.frame.turn
  obtain ⟨b,hb,w,hw,ws,wf,wi⟩ := station_writer T a ha r registered word j mu p source column index
  have placed := Tile.Construction.Passes.Out.OutgoingPassWriters.writer_position w
      (.tdmStation word j mu p column)
    r.frame index ws wf wi
  rw [eq] at placed
  have node := (T.1 b (lt_trans hb ha)).node_eq
  rw [hw] at node
  have earlier : (history.placement b).position=w.position := (congrArg Prod.fst node).symm
  exact Tile.Construction.Select.ReturnRegistration.not_earlier_cell c b (by omega)
    (earlier.trans (placed.trans position))

/-- Adjacent original bonds and source position uniqueness propagate the
assigned input from the source head. No inventory receiver law is assumed. -/
theorem chain_inputs (R : String → Direction 3 → Prop)
    (functional : Tile.Construction.Family.FOrientCore.Functional R)
    (xs : List Tile.Construction.Passes.Lift.PaintChain.SMove) (pred : Position 3)
    (unique : (pred::xs.map Prod.fst).Nodup)
        (chain : Tile.Construction.Passes.Lift.PaintChain.BondChain xs)
    (support : ∀ m ∈ xs,∃ d,Tile.Construction.Family.FOrientCore.OrientedBy R m.2 d)
    (base : ∀ m,xs.head?=some m → ∀ d,Tile.Construction.Family.FOrientCore.OrientedBy R m.2 d →
        nbr m.1 d=pred)
    (i : Nat) (a : Tile.Construction.Passes.Lift.PaintChain.SMove) (current : xs[i]?=some a)
    (d : Direction 3) (orientation : Tile.Construction.Family.FOrientCore.OrientedBy R a.2 d) :
    nbr a.1 d=previous pred xs i := by
  induction xs generalizing pred i with
  | nil => simp at current
  | cons first rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at current
      subst a
      exact base first rfl d orientation
    | succ i =>
      cases rest with
      | nil => simp at current
      | cons second rest =>
        obtain ⟨input,oriented⟩ := support first (List.mem_cons_self)
        obtain ⟨out,edge,positive⟩ := chain.1
        have off : out ≠ input := by
          intro same
          have backward : second.1=pred := edge.symm.trans (same ▸ base first rfl input oriented)
          apply (List.nodup_cons.mp unique).1
          exact List.mem_map.mpr ⟨second,by simp,backward⟩
        obtain ⟨label,face,face',restPositive⟩ :=
          (GluePhysics.bond_pos_iff Tile.Construction.Platform.TileNumbering.glue _ _).mp positive
        have nextBase : ∀ m,(second::rest).head?=some m → ∀ e,
            Tile.Construction.Family.FOrientCore.OrientedBy R m.2 e → nbr m.1 e=first.1 := by
          intro m hm e he
          simp only [List.head?_cons,Option.some.injEq] at hm
          subst m
          have backward := Tile.Construction.Family.FOrientCore.pair functional oriented he out
              label face face' off
          rw [←edge,←backward]
          exact nbr_nbr_opposite _ _
        have same : previous pred (first::second::rest) (i+1)=
            previous first.1 (second::rest) i := by
          cases i with
          | zero => rfl
          | succ k =>
            have bound : k < (second::rest).length := by
              have h := (List.getElem?_eq_some_iff.mp current).1
              simp only [List.length_cons] at h ⊢
              omega
            simp only [previous,List.getElem?_cons_succ,List.getElem?_eq_getElem bound,
              Option.map_some,Option.getD_some]
        rw [same]
        exact ih first.1 (List.nodup_cons.mp unique).2 chain.2
          (fun m hm => support m (List.mem_cons_of_mem _ hm)) nextBase i current

/-- The original producer is outside the entire checked route, including
its appended reference LU; restriction to the emitted body retains it. -/
theorem body_unique (j : Pass) (mu p : Bool) (n : Nat) (positive : 1≤n) :
    (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Tdn.RouteJ.predR n)::
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellTM j mu p)) n).map
          Prod.fst).Nodup := by
  let M : PhysicalTile 3 LR → PhysicalTile 3 String := GlueLift.liftTile (spellTM j mu p)
  have unique : ((Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map Prod.fst).Nodup := by
    rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_fst]
    exact (Tile.Construction.Passes.Tdn.RouteJ.cellsR_nodup n positive).map
        Tile.Construction.Passes.Out.BtermLiftJ.P_injective
  have off : Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.predR n) ∉
      (Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map Prod.fst := by
    rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_fst]
    intro member
    obtain ⟨c,hc,equal⟩ := List.mem_map.mp member
    exact ((Tile.Construction.Passes.Tdn.RouteJ.cellsR_off n positive c hc).2)
      (Tile.Construction.Passes.Out.BtermLiftJ.P_injective equal)
  have all : (Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.predR n)::
      (Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map Prod.fst).Nodup :=
          List.nodup_cons.mpr ⟨off,unique⟩
  rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_split,List.map_append] at all
  change ((Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Tdn.RouteJ.predR n)::
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody M n).map Prod.fst)++_).Nodup at all
  exact (List.nodup_append.mp all).1

/-- Every original route input, including ordinal zero, points to its
actual source predecessor. The reset head is the induction base; original
positive bonds and non-repeating positions exclude reverse propagation. -/
theorem body_inputs (j : Pass) (mu p : Bool) (n : Nat) (positive : 1≤n)
    (i : Nat) (move : Tile.Construction.Passes.Lift.PaintChain.SMove)
    (current : (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellTM j mu p))
        n)[i]?=some move)
    (d : Direction 3) (orientation : Tile.Construction.Family.FOrientCore.OrientedBy
      Tile.Construction.Passes.Tdm.RouteRef.RecvTMR move.2 d) :
    nbr move.1 d=previous (Tile.Construction.Passes.Out.BtermLiftJ.P
        (Tile.Construction.Passes.Tdn.RouteJ.predR n))
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellTM j mu p)) n) i := by
  apply chain_inputs Tile.Construction.Passes.Tdm.RouteRef.RecvTMR
      Tile.Construction.Passes.Tdm.RouteDir.recvTMR_functional
    _ _ (body_unique j mu p n positive) _ _ _ i move current d orientation
  · rw [←source_spell]
    exact Tile.Construction.Passes.Tdm.TdnParents.tdm_route_chain j mu p n positive
  · intro m hm
    obtain ⟨en,hen,tile⟩ := body_entry _ _ m hm
    refine ⟨en.ind,?_⟩
    rw [tile]
    exact Tile.Construction.Passes.Tdm.RouteRef.route_oriented j mu p en
        (List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen)
  · intro m head input oriented
    rw [Tile.Construction.Passes.Tdm.TdnParents.routeBody_head] at head
    have eq := Option.some.inj head
    subst m
    have face : GlueLift.liftTile (spellTM j mu p) (Tile.Construction.Passes.Tdn.RouteJ.headE
        Tile.Construction.Passes.Tdn.RouteJ.eT).t
        ym=some (spellTM j mu p .resetStart) := rfl
    have known : Tile.Construction.Passes.Tdm.RouteRef.RecvTMR (spellTM j mu p .resetStart) ym := by
      refine ⟨j,mu,p,Tile.Construction.Passes.Tdn.RouteJ.headE
          Tile.Construction.Passes.Tdn.RouteJ.eT,
        Tile.Construction.Passes.Tdn.RouteJ.headE_mem
            Tile.Construction.Passes.Tdn.RouteJ.sub_allE.1,rfl,rfl⟩
    have inputEq : input=ym := by
      by_contra different
      have other := oriented.2 ym _ face (Ne.symm different)
      exact Direction.opposite_ne_self ym
        (Tile.Construction.Passes.Tdm.RouteDir.recvTMR_functional _ _ _ other known)
    rw [inputEq,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P,
        Tile.Construction.Passes.Out.BtermLiftJ.mv_add]
    rfl

private theorem previous_nonzero {L : Type} (pred : Position 3)
    (xs : List (PhysicalMove 3 L)) (k : Nat) (nonzero : k ≠ 0) (bound : k-1<xs.length) :
    previous pred xs k=(xs[k-1]'bound).1 := by
  cases k with
  | zero => exact (nonzero rfl).elim
  | succ k =>
    have hk : k<xs.length := by omega
    simp only [previous,Nat.add_sub_cancel,List.getElem?_eq_getElem hk,
      Option.map_some,Option.getD_some]

/-- Original route occurrences recover their complete native entry and
assigned input from their own source list, including ordinal zero. -/
theorem occurrence_entry (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p) :
    ∃ en ∈ actualE,r.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn
        (Tile.Construction.Passes.Tdm.RouteRef.rTileM j mu p en) ∧
      r.inputFace=r.frame.direction en.ind ∧
      nbr r.position (r.frame.direction en.ind)=r.predecessorPosition := by
  let xs := Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellTM j mu p))
      word.bits.length
  have positive : 1≤word.bits.length := by
    have h := r.nonemptyWord
    rw [source] at h
    exact List.length_pos_of_ne_nil h
  have moves : r.source.moves r.frame.turn=xs.map
      (fun m => (m.1,Tile.Construction.Frames.Frozen.tile r.frame.turn m.2)) := by
    rw [source]
    simp only [SourcePiece.moves,plainTile_eq,source_spell]
    rfl
  have length : (r.source.moves r.frame.turn).length=xs.length := by rw [moves,List.length_map]
  have bound : r.index.val<xs.length := lt_of_lt_of_eq r.index.isLt length
  let m := xs[r.index.val]'bound
  have lookup (k : Nat) (hk : k<(r.source.moves r.frame.turn).length) :
      (r.source.moves r.frame.turn)[k]'hk=
        ((xs[k]'(lt_of_lt_of_eq hk length)).1,
          Tile.Construction.Frames.Frozen.tile r.frame.turn (xs[k]'(lt_of_lt_of_eq hk
              length)).2) := by
    have same := congrArg (fun ys : List StringMove => ys[k]?) moves
    simp only [List.getElem?_map,List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (lt_of_lt_of_eq hk length),Option.map_some,Option.some.injEq] at same
    exact same
  have move : r.localMove=(m.1,Tile.Construction.Frames.Frozen.tile r.frame.turn m.2) := lookup _ _
  obtain ⟨en,hen,tile⟩ := body_entry (GlueLift.liftTile (spellTM j mu p)) word.bits.length m
    (List.getElem_mem bound)
  have pred : r.predecessorLocal=previous (Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.predR word.bits.length))
      xs r.index.val := by
    unfold Occurrence.predecessorLocal
    split
    next zero =>
      rw [zero]
      rw [source,SourcePiece.producer]
      simp only [previous]
      rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega)]
      have cast : ((word.bits.length-1 : Nat) : Int)=(word.bits.length : Int)-1 := by omega
      funext axis
      fin_cases axis <;>
        simp [Tile.Construction.Passes.Tdn.RouteJ.predR,Tile.Construction.Passes.Tdn.RouteJ.sh32,
            Tile.Construction.Passes.Out.BtermLiftJ.P,
          Position.translate_apply,Tile.Checker.TreeStock.pos,cast] <;> ring
    next nonzero =>
      rw [lookup (r.index.val-1) (by omega)]
      rw [previous_nonzero _ _ _ nonzero (by omega)]
  have oriented : Tile.Construction.Family.FOrientCore.OrientedBy
      Tile.Construction.Passes.Tdm.RouteRef.RecvTMR m.2 en.ind := by
    rw [tile]
    exact Tile.Construction.Passes.Tdm.RouteRef.route_oriented j mu p en
        (List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen)
  have aligned : nbr r.localMove.1 en.ind=r.predecessorLocal := by
    rw [move,pred]
    exact body_inputs j mu p word.bits.length positive r.index.val m
      (List.getElem?_eq_getElem bound) en.ind oriented
  refine ⟨en,hen,?_,?_,?_⟩
  · change r.localMove.2=_
    rw [move,tile]
    rfl
  · change r.frame.direction (Tile.Construction.Select.Select.routeDirection r.localMove.1
      r.predecessorLocal)=_
    rw [Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ aligned]
  · change nbr (r.frame.place r.localMove.1) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn
      en.ind)=
      r.frame.place r.predecessorLocal
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,aligned]

/-- On a non-input source face, an empty reference fibre really means
blank: the original face grammar supplies a reference receiver otherwise. -/
theorem reference_blank (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (member : en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE)
    (d : Direction 3) (off : d ≠ en.ind)
    (empty : incomingTiles Tile.Construction.Passes.Tdn.RouteJ.routeSys
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.RouteJ.tagR 0
          false) en.t) d=∅) : en.t d=none := by
  rcases (Tile.Construction.Passes.Tdn.RouteJ.faces_all en member).2 d with
      blank | input | ⟨next,hn,dir,face⟩
  · exact blank
  · exact (off input).elim
  · have nonempty := Tile.Construction.Passes.Tdn.RouteJ.recvR_next 0 false en next hn (by
      rw [←dir]; exact face)
    rw [←dir] at nonempty
    rw [empty] at nonempty
    exact (Finset.empty_ne_singleton _ nonempty).elim

/-- The existing checked reference step yields the actual source's face
mask once its input is aligned. This transports geometry only, and makes
no receiver-law assertion about the installed whole-star inventory. -/
theorem reference_step_mask (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (member : en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE)
    (point pred : Position 3) (next : PhysicalMove 3 Tile.Construction.Passes.Tdn.RouteJ.GR)
    (B : Finset (Position 3))
    (input : nbr point en.ind=pred)
    (step : Tile.Construction.Passes.Out.BtermLiftJ.GoodStep
        Tile.Construction.Passes.Tdn.RouteJ.routeSys B pred
      (point,Tile.Construction.Passes.Lift.Lift1J.relabel
          (Tile.Construction.Passes.Tdn.RouteJ.tagR 0 false) en.t) next) :
    ∃ out,nbr point out=next.1 ∧ ∀ d,d ≠ out →
      nbr point d=pred ∨ nbr point d ∈ B ∨ en.t d=none := by
  obtain ⟨out,edge,receiver,mask⟩ := step
  refine ⟨out,edge,?_⟩
  intro d different
  by_cases same : d=en.ind
  · exact Or.inl (same ▸ input)
  · rcases mask d different with prior | blocked | empty
    · exact Or.inl prior
    · exact Or.inr (Or.inl blocked)
    · exact Or.inr (Or.inr (reference_blank en member d same empty))

private def view {L : Type} (M : PhysicalTile 3 LR → PhysicalTile 3 L)
    (m : PhysicalMove 3 LR) : PhysicalMove 3 L := (m.1,M m.2)

private theorem body_view {L : Type} [DecidableEq L]
    (M : PhysicalTile 3 LR → PhysicalTile 3 L) (n : Nat) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody id n).map
        (view M)=Tile.Construction.Passes.Tdn.RouteJ.routeBody M n :=
  body_map id M n

private theorem previous_view {L : Type} (M : PhysicalTile 3 LR → PhysicalTile 3 L)
    (pred : Position 3) (xs : List (PhysicalMove 3 LR)) (i : Nat) :
    previous pred (xs.map (view M)) i=previous pred xs i := by
  cases i with
  | zero => rfl
  | succ k => simp only [previous,List.getElem?_map,Option.map_map]; rfl

private theorem previous_append {L : Type} (pred : Position 3)
    (xs ys : List (PhysicalMove 3 L)) (i : Nat) (bound : i≤xs.length) :
    previous pred (xs++ys) i=previous pred xs i := by
  cases i with
  | zero => rfl
  | succ k =>
    simp only [previous]
    rw [List.getElem?_append_left (by omega)]

/-- The actual indexed nonterminal route step has the source's original
predecessor/guide/stop/blank mask. Both its next position and mask come
from the checked symbolic route, independent of any whole-stock inverse. -/
theorem body_step_mask (j : Pass) (mu p : Bool) (n : Nat) (positive : 1≤n)
    (i : Nat) (old next : PhysicalMove 3 LR)
    (current : (Tile.Construction.Passes.Tdn.RouteJ.routeBody id n)[i]?=some old)
    (successor : (Tile.Construction.Passes.Tdn.RouteJ.routeBody id n)[i+1]?=some next) :
    ∃ out,nbr old.1 out=next.1 ∧ ∀ d,d ≠ out →
      nbr old.1 d=previous (Tile.Construction.Passes.Out.BtermLiftJ.P
          (Tile.Construction.Passes.Tdn.RouteJ.predR n))
        (Tile.Construction.Passes.Tdn.RouteJ.routeBody id n) i ∨
      nbr old.1 d ∈ Tile.Construction.Passes.Tdn.RouteJ.BR n ∨ old.2 d=none := by
  let tag := Tile.Construction.Passes.Lift.Lift1J.relabel
      (Tile.Construction.Passes.Tdn.RouteJ.tagR 0 false)
  let spell : PhysicalTile 3 LR → PhysicalTile 3 String := GlueLift.liftTile (spellTM j mu p)
  let pred := Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.predR n)
  have oldBound := (List.getElem?_eq_some_iff.mp current).1
  have nextBound := (List.getElem?_eq_some_iff.mp successor).1
  have refCurrent : (Tile.Construction.Passes.Tdn.RouteJ.routeM tag n)[i]?=some (view tag old) := by
    rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_split,←body_view]
    rw [List.getElem?_append_left (by simpa only [List.length_map] using oldBound)]
    simp only [List.getElem?_map,current,Option.map_some]
  have refNext : (Tile.Construction.Passes.Tdn.RouteJ.routeM tag n)[i+1]?=some (view tag next) := by
    rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_split,←body_view]
    rw [List.getElem?_append_left (by simpa only [List.length_map] using nextBound)]
    simp only [List.getElem?_map,successor,Option.map_some]
  have checked := good_at Tile.Construction.Passes.Tdn.RouteJ.routeSys
      (Tile.Construction.Passes.Tdn.RouteJ.BR n) pred
    (Tile.Construction.Passes.Tdn.RouteJ.routeM tag n) (reference_good n positive) i _ _ refCurrent
        refNext
  have refLength : i≤(Tile.Construction.Passes.Tdn.RouteJ.routeBody tag n).length := by
    rw [←body_view,List.length_map]
    omega
  rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_split,previous_append _ _ _ _ refLength,
    ←body_view,previous_view] at checked
  obtain ⟨en,hen,tile⟩ := body_entry id n old (List.mem_of_getElem? current)
  have spelled : (Tile.Construction.Passes.Tdn.RouteJ.routeBody spell n)[i]?=some
      (view spell old) := by
    rw [←body_view]
    simp only [List.getElem?_map,current,Option.map_some]
  have orient : Tile.Construction.Family.FOrientCore.OrientedBy
      Tile.Construction.Passes.Tdm.RouteRef.RecvTMR
      (view spell old).2 en.ind := by
    change Tile.Construction.Family.FOrientCore.OrientedBy _ (spell old.2) en.ind
    rw [tile]
    exact Tile.Construction.Passes.Tdm.RouteRef.route_oriented j mu p en
        (List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen)
  have aligned := body_inputs j mu p n positive i (view spell old) spelled en.ind orient
  rw [←body_view,previous_view] at aligned
  change nbr old.1 en.ind=previous pred (Tile.Construction.Passes.Tdn.RouteJ.routeBody id n) i
      at aligned
  change Tile.Construction.Passes.Out.BtermLiftJ.GoodStep _ _ _ (old.1,tag old.2) (view tag next)
      at checked
  rw [tile] at checked
  obtain ⟨out,edge,mask⟩ := reference_step_mask en (List.mem_append_left
      [Tile.Construction.Passes.Tdn.RouteJ.luE] hen)
    old.1 _ (view tag next) _ aligned checked
  refine ⟨out,edge,?_⟩
  intro d off
  rcases mask d off with input | blocked | blank
  · exact Or.inl input
  · exact Or.inr (Or.inl blocked)
  · exact Or.inr (Or.inr (by rw [tile]; exact blank))

private theorem station_parent_spell (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mu p
        b=Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b := by
  funext l
  induction l with
  | shear l k ih =>
    simp only [Tile.Construction.Passes.Tdm.StationParents.tdmSpell,
        Tile.Construction.Passes.Tdm.StationRef.spellM,ih]
  | _ => rfl

private theorem station_head (j : Pass) (mu p b : Bool) :
    ∃ en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b,
      (Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b).head?=some
        (Tile.Checker.TreeStock.pos (-1) 1 1,Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p
            b en) ∧
      en.ind=Tile.Checker.TreeStock.zm ∧
      Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en Tile.Checker.TreeStock.zm=
        some (Tile.Construction.Passes.Tdm.North.lo j mu p 3) := by
  obtain ⟨en,head,cell,tile⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).head
  refine ⟨en,List.mem_of_head? head,?_,?_,?_⟩
  · rw [Tile.Construction.Passes.Tdm.StationParents.actual_tdmStation_eq,station_parent_spell,
      ←Tile.Construction.Passes.Tdn.StructJ.entsN_map]
    simp only [List.map_map,List.head?_map]
    rw [head]
    simp only [Option.map_some,Function.comp_apply,Tile.Construction.Passes.Lift.Lift1J.relabelMove,
        cell]
    rfl
  · cases native : Tile.Construction.Passes.Tdn.StructJ.stationN p b with
    | nil => simp [Tile.Construction.Passes.Tdn.StructJ.entsN,native,
                Tile.Construction.Passes.Lift.Lift1J.annotate] at head
    | cons m rest =>
      simp only [Tile.Construction.Passes.Tdn.StructJ.entsN,native,
          Tile.Construction.Passes.Lift.Lift1J.annotate,List.head?_cons,
        Option.some.injEq] at head
      subst en
      change Tile.Construction.Passes.Lift.Lift1J.dirTo (Tile.Construction.Passes.Lift.Lift1J.P3
          m.1) Tile.Construction.Passes.Lift.Lift1J.parentC=Tile.Checker.TreeStock.zm
      change Tile.Construction.Passes.Lift.Lift1J.P3 m.1=(-1,1,1) at cell
      rw [cell]
      rfl
  · simp only [Tile.Construction.Passes.Tdm.StationRef.strTileM,tile]
    rfl

attribute [local irreducible] SourcePiece.moves

/-- Construct the genuine first station occurrence from its original
word and full source tile, with the requested identity and arbitrary frame. -/
theorem first_tdm_target (word : WordVersion) (j : Pass) (mu p : Bool)
    (f : NativeFrame) (ref parent : EntryRef) (positive : 0<word.bits.length) :
    ∃ (after : Occurrence) (en : Tile.Construction.Passes.Lift.Lift1J.Ent),
      after.source=.tdmStation word j mu p ⟨0,positive⟩ ∧
      en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p (word.bits[0]'positive) ∧
      after.ref=ref ∧ after.parent=parent ∧ after.choice=none ∧ after.index.val=0 ∧
      after.frame=f ∧ after.localMove=(Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Frames.Frozen.tile f.turn
            (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p (word.bits[0]'positive) en)) ∧
      after.predecessorLocal=Tile.Checker.TreeStock.pos (-1) 1 0 ∧
          en.ind=Tile.Checker.TreeStock.zm ∧
      Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p (word.bits[0]'positive) en
          Tile.Checker.TreeStock.zm=
        some (Tile.Construction.Passes.Tdm.North.lo j mu p 3) := by
  let column : Fin word.bits.length := ⟨0,positive⟩
  let piece := SourcePiece.tdmStation word j mu p column
  obtain ⟨en,member,native,input,face⟩ := station_head j mu p (word.bits[0]'positive)
  have origin : columnOrigin word.bits.length 0=Tile.Checker.TreeStock.pos 0 0 0 :=
    Tile.Construction.Passes.Fup.Links.columnOrigin_eq positive
  have head : (piece.moves f.turn).head?=some
      (Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Frames.Frozen.tile f.turn
            (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p (word.bits[0]'positive)
            en)) := by
    simp only [piece,SourcePiece.moves,shiftMoves,List.head?_map,List.map_map]
    rw [show (word.bits[column.val]'column.isLt)=(word.bits[0]'positive) from rfl,native]
    simp only [Option.map_some,Function.comp_apply,column,origin,plainTile_eq]
    apply congrArg some
    apply Prod.ext
    · funext axis;fin_cases axis <;> rfl
    · rfl
  have length : 0<(piece.moves f.turn).length := by
    cases eq : piece.moves f.turn with
    | nil => rw [eq] at head; cases head
    | cons first rest => simp
  let after : Occurrence := ⟨ref,parent,piece,f,True.intro,
    List.ne_nil_of_length_pos positive,⟨0,length⟩,none,rfl⟩
  have move : after.localMove=(Tile.Checker.TreeStock.pos (-1) 1 1,
      Tile.Construction.Frames.Frozen.tile f.turn (Tile.Construction.Passes.Tdm.StationRef.strTileM
          j mu p (word.bits[0]'positive) en)) := by
    change (piece.moves f.turn)[0]'length=_
    rw [List.head?_eq_getElem?] at head
    exact Option.some.inj ((List.getElem?_eq_getElem length).symm.trans head)
  refine ⟨after,en,rfl,member,rfl,rfl,rfl,rfl,rfl,move,?_,input,face⟩
  change piece.producer=_
  change Position.translate (columnOrigin word.bits.length 0)
      (Tile.Checker.TreeStock.pos (-1) 1 0)=_
  rw [origin]
  funext axis;fin_cases axis <;> rfl

/-- Exactly the original fixed head gate's two faces. The source label
parameters remain outside this literal source-geometry equality. -/
private theorem gate_local :
    Tile.Construction.Passes.Tdn.RouteJ.roleTileL (.base
        (.head Tile.Construction.Native.KeyData.gateIdx))=
      (fun d => if d=Tile.Checker.TreeStock.zm then some (LR.headEdge 49)
        else if d=Tile.Checker.TreeStock.zp then some LR.launch else none) := by
  funext e
  rcases e with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;> decide +kernel

/-- At the actual terminal source occurrence, the assigned face is zm.
The launch on zp stays a producing port; no launch receiver is discarded. -/
theorem gate_input (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.inputFace=Tile.Checker.TreeStock.zm ∧
      nbr r.position Tile.Checker.TreeStock.zm=r.predecessorPosition := by
  obtain ⟨en,hen,tile,input,neighbor⟩ := occurrence_entry word j mu p r source
  have gate := congrArg Prod.snd (source_gate word j mu p r source last)
  have native := Tile.Construction.Frames.Frozen.tile_injective r.frame.turn (tile.symm.trans gate)
  rw [←Tile.Construction.Passes.Tdm.RouteRef.roleTileL_spellM] at native
  have face : (Tile.Construction.Passes.Tdn.RouteJ.roleTileL
      (.base (.head Tile.Construction.Native.KeyData.gateIdx)) en.ind).map
      (spellTM j mu p)=some (spellTM j mu p (Tile.Construction.Passes.Tdn.RouteJ.inLabR en)) := by
    change Tile.Construction.Passes.Lift.Lift1J.relabel (spellTM j mu p)
      (Tile.Construction.Passes.Tdn.RouteJ.roleTileL (.base
          (.head Tile.Construction.Native.KeyData.gateIdx))) en.ind=_
    rw [←native]
    change (en.t en.ind).map (spellTM j mu p)=_
    rw [Tile.Construction.Passes.Tdn.RouteJ.inFaceR en
        (Tile.Construction.Passes.Tdn.RouteJ.faces_all en
      (List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen)).1]
    rfl
  have direction : en.ind=Tile.Checker.TreeStock.zm := by
    rw [gate_local] at face
    dsimp only at face
    split_ifs at face with back forward
    · exact back
    · simp only [Option.map_some,Option.some.injEq] at face
      have label := Tile.Construction.Passes.Tdm.RouteDir.spellTM_inj j j mu mu p p LR.launch
        (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) (by trivial)
            (actual_receiving_domain en hen).1 face
      have nonlaunch := (actual_receiving_domain en hen).2
      rw [←label] at nonlaunch
      exact nonlaunch.elim
    · cases face
  have fixed : r.frame.direction Tile.Checker.TreeStock.zm=Tile.Checker.TreeStock.zm := by
    change Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn Tile.Checker.TreeStock.zm=_
    generalize r.frame.turn=f
    fin_cases f <;> rfl
  rw [direction,fixed] at input neighbor
  exact ⟨input,neighbor⟩

private theorem frame_zm_symm (f : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow f.val)).symm
        Tile.Checker.TreeStock.zm=Tile.Checker.TreeStock.zm := by
  fin_cases f <;> rfl
private theorem frame_zp_symm (f : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow f.val)).symm
        Tile.Checker.TreeStock.zp=Tile.Checker.TreeStock.zp := by
  fin_cases f <;> rfl

private theorem gate_rendered (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn
        (Tile.Construction.Passes.Lift.Lift1J.relabel (spellTM j mu p)
      (Tile.Construction.Passes.Tdn.RouteJ.roleTileL (.base
          (.head Tile.Construction.Native.KeyData.gateIdx)))) := by
  change r.localMove.2=_
  rw [source_gate word j mu p r source last,Tile.Construction.Passes.Tdm.RouteRef.roleTileL_spellM]

private theorem gate_directions (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length)
    (e : Direction 3) (label : String) (face : r.tile e=some label) :
    e=Tile.Checker.TreeStock.zm ∨ e=Tile.Checker.TreeStock.zp := by
  by_cases back : e=Tile.Checker.TreeStock.zm
  · exact Or.inl back
  by_cases forward : e=Tile.Checker.TreeStock.zp
  · exact Or.inr forward
  have notBack : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow r.frame.turn.val)).symm e ≠
      Tile.Checker.TreeStock.zm := by
    intro eq
    exact back ((Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow r.frame.turn.val)).symm.injective
      (eq.trans (frame_zm_symm r.frame.turn).symm))
  have notForward : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow r.frame.turn.val)).symm e ≠
      Tile.Checker.TreeStock.zp := by
    intro eq
    exact forward ((Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow r.frame.turn.val)).symm.injective
      (eq.trans (frame_zp_symm r.frame.turn).symm))
  rw [gate_rendered word j mu p r source last] at face
  simp only [Tile.Construction.Frames.Frozen.tile_apply,
      Tile.Construction.Passes.Lift.Lift1J.relabel,gate_local,notBack,notForward,
    if_false,Option.map_none] at face
  cases face

private theorem gate_output (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.tile Tile.Checker.TreeStock.zp=some (Tile.Construction.Frames.Frozen.label r.frame.turn
      (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j mu p)) := by
  rw [gate_rendered word j mu p r source last,Tile.Construction.Frames.Frozen.tile_apply,
      frame_zp_symm]
  change ((Tile.Construction.Passes.Tdn.RouteJ.roleTileL
      (.base (.head Tile.Construction.Native.KeyData.gateIdx)) Tile.Checker.TreeStock.zp).map
    (spellTM j mu p)).map (Tile.Construction.Frames.Frozen.label r.frame.turn)=_
  rw [gate_local]
  rfl

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- The checked full station inverse is reused on the original first
source entry, retaining its actual read bit and full tile. -/
private theorem first_station_receiver (j : Pass) (mu p b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (member : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
        (input : en.ind=Tile.Checker.TreeStock.zm)
    (entry : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en Tile.Checker.TreeStock.zm=
      some (Tile.Construction.Passes.Tdm.North.lo j mu p 3))
    (f : Fin 4) (u : PhysicalTile 3 String)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u Tile.Checker.TreeStock.zm=some
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdm.North.lo j mu p 3))) :
    u=Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu
        p b en) := by
  have atInput : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en en.ind=
      some (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en)) := by
    change (en.t en.ind).map (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b)=_
    rw [Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).ent en member).1]
    rfl
  have oldInput : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en en.ind=
      some (Tile.Construction.Passes.Tdm.North.lo j mu p 3) := by rw [input];exact entry
  have query : Tile.Construction.Passes.Tdm.LabelDir.spellGM j mu
      (Tile.Construction.Passes.Tdn.StructJ.tag 0 p b (Tile.Construction.Passes.Lift.Lift1J.inLab
          en))=Tile.Construction.Passes.Tdm.North.lo j mu p 3 := by
    rw [Tile.Construction.Passes.Tdm.LabelDir.spellGM_tag]
    exact Option.some.inj (atInput.symm.trans oldInput)
  have direction : Tile.Construction.Travel.TrvStationOrient.rot f
      en.ind=Tile.Checker.TreeStock.zm := by
    rw [input]
    fin_cases f <;> rfl
  apply Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.star_station u stock j mu p
      b en member f
  rw [direction,query]
  exact face

/-- Complete original terminal TDM.0/1 registration, constructing the
handed word, flipped parity, next pass, frame and full first source tile. -/
theorem raw_tdm_terminal_next_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (mu p : Bool) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) (early : j.val<2) :
    ∃ after : Occurrence,SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
      _ positive
  have forward : e=Tile.Checker.TreeStock.zp := by
    rcases gate_directions word j mu p r source last e label parentFace with back | top
    · exfalso
      apply fresh
      rw [position,back,(gate_input word j mu p r source last).2]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
          (AuthSource.outgoing r : AuthSource code hcode hseed)
    · exact top
  let nextWord := word.write (SourcePiece.tdmRoute word j mu p).output
  have bits : nextWord.bits=word.bits := by
    simp only [nextWord,WordVersion.write,SourcePiece.output,
        Tile.Construction.Passes.Delay.Generation.tdm_output]
  have nonempty : 0<nextWord.bits.length := by
    rw [bits]
    have own := r.nonemptyWord
    rw [source] at own
    exact List.length_pos_of_ne_nil own
  let nextPass : Pass := ⟨j.val+1,by omega⟩
  let frame := r.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))
  obtain ⟨after,en,piece,member,ref,parentEq,none,first,afterFrame,move,pred,input,entry⟩ :=
    first_tdm_target nextWord nextPass mu (!p) frame (.birth (history.rank c)) r.ref nonempty
  have output := gate_output word j mu p r source last
  rw [forward] at parentFace childFace
  have actualChildFace := childFace
  have labelEq := Option.some.inj (parentFace.symm.trans output)
  rw [labelEq] at childFace
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch,dif_pos early] at childFace
  have childTile : (history.placement c).tile=after.tile := by
    change (history.placement c).tile=after.localMove.2
    rw [move]
    apply first_station_receiver nextPass mu (!p) (nextWord.bits[0]'nonempty) en member input entry
        r.frame.turn _ stock
    exact childFace
  have hand : r.source.handoff r.frame=some (.outgoing after.source.context after.frame) := by
    rw [source,SourcePiece.handoff,dif_pos early,piece,afterFrame]
    rfl
  have oldPosition : r.position=r.frame.place (Tile.Checker.TreeStock.pos (-1) 18 (-7)) := by
    change r.frame.place r.localMove.1=_
    rw [source_gate word j mu p r source last]
  have edge : nbr r.position Tile.Checker.TreeStock.zp=after.position := by
    change nbr r.position Tile.Checker.TreeStock.zp=after.frame.place after.localMove.1
    rw [oldPosition,afterFrame,move]
    have fixed : Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn
        Tile.Checker.TreeStock.zp=Tile.Checker.TreeStock.zp := by
      generalize r.frame.turn=f
      fin_cases f <;> rfl
    rw [←fixed,Tile.Construction.Return.KeyedReturnContact.place_nbr]
    change r.frame.place (nbr (Tile.Checker.TreeStock.pos (-1) 18 (-7)) Tile.Checker.TreeStock.zp)=
      (r.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))).place
          (Tile.Checker.TreeStock.pos (-1) 1 1)
    rw [Tile.Construction.Tower.PredCell.shift_place]
    apply congrArg r.frame.place
    funext axis;fin_cases axis <;> rfl
  have predecessor : after.predecessorPosition=r.position := by
    change after.frame.place after.predecessorLocal=r.position
    rw [afterFrame,pred,oldPosition]
    change (r.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))).place
      (Tile.Checker.TreeStock.pos (-1) 1 0)=_
    rw [Tile.Construction.Tower.PredCell.shift_place]
    apply congrArg r.frame.place
    funext axis;fin_cases axis <;> rfl
  have afterInput : after.inputFace=Tile.Checker.TreeStock.zm := by
    change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
        after.predecessorLocal)=_
    rw [move,pred]
    have native : Tile.Construction.Select.Select.routeDirection
        (Tile.Checker.TreeStock.pos (-1) 1 1)
        (Tile.Checker.TreeStock.pos (-1) 1 0)=Tile.Checker.TreeStock.zm := by decide +kernel
    rw [native,afterFrame]
    change Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn Tile.Checker.TreeStock.zm=_
    generalize r.frame.turn=f
    fin_cases f <;> rfl
  have actual : nbr r.position e=after.position := by rw [forward];exact edge
  refine ⟨after,⟨SourceGraph.handoff r after hand last first none,parentEq,predecessor.symm,?_,?_⟩,
    ref,parentEq,none,Prod.ext (position.trans actual) childTile⟩
  · rw [afterInput,←edge]
    exact nbr_nbr_opposite _ _
  · refine ⟨label,?_,?_⟩
    · rw [afterInput,←childTile]
      exact actualChildFace
    · rw [afterInput]
      exact parentFace


/-- Generation zero retains the full handed word and its original entry
frame; neither is reconstructed from its bits. -/
private theorem delay_zero_data (run : DelayRun) (zero : run.generation=0) :
    run.word=run.original ∧ run.frame=run.entryFrame ∧
      run.parity=run.entryParity ∧ run.initial=Tile.Construction.Passes.Delay.Control.initial := by
  refine ⟨?_,Tile.Construction.Passes.Out.OutgoingEnvelope.run_frame_zero run zero,?_,?_⟩
  · simp only [DelayRun.word,zero,Nat.add_zero,Tile.Construction.Passes.Delay.Word.stageRow]
  · simp only [DelayRun.parity,zero,Nat.zero_mod,ite_true]
  · simp only [DelayRun.initial,zero,Tile.Construction.Passes.Delay.Word.passStart,ite_true]

theorem first_delay_target (run : DelayRun) (zero : run.generation=0)
    (ref parent : EntryRef) (positive : 0<run.word.bits.length) :
    ∃ after : Occurrence,
      after.source=.delayStation run ⟨0,positive⟩ ∧
      after.ref=ref ∧ after.parent=parent ∧ after.choice=none ∧ after.index.val=0 ∧
      after.frame=run.entryFrame ∧
      after.localMove=(Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile run.entryFrame.turn
          (Tile.Construction.Passes.Delay.Driver.luTile run.mode run.entryParity
              Tile.Construction.Passes.Delay.Control.initial)) ∧
      after.predecessorLocal=Tile.Checker.TreeStock.pos (-1) 1 0 := by
  have data := delay_zero_data run zero
  let column : Fin run.word.bits.length := ⟨0,positive⟩
  let piece := SourcePiece.delayStation run column
  have origin : columnOrigin run.word.bits.length 0=Tile.Checker.TreeStock.pos 0 0 0 :=
    Tile.Construction.Passes.Fup.Links.columnOrigin_eq positive
  have control : Engine.stateAt (.delay run.initial) run.word.bits 0=run.initial := rfl
  have head : (piece.moves run.frame.turn).head?=some
      (Tile.Checker.TreeStock.pos (-1) 1 1,
        Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile run.entryFrame.turn
          (Tile.Construction.Passes.Delay.Driver.luTile run.mode run.entryParity
              Tile.Construction.Passes.Delay.Control.initial)) := by
    simp only [piece,SourcePiece.moves]
    change ((Tile.Construction.Passes.Delay.Station.stationPiece run.mode run.parity
      (Engine.stateAt (.delay run.initial) run.word.bits 0) (run.word.bits[0]'positive)).map
      (fun m=>(Position.translate (columnOrigin run.word.bits.length 0) m.1,
        delayTile run.frame.turn m.2))).head?=_
    rw [List.head?_map]
    apply Eq.trans (congrArg (Option.map (fun m =>
      (Position.translate (columnOrigin run.word.bits.length 0) m.1,
        delayTile run.frame.turn m.2)))
      (Tile.Construction.Arm.Parents.delay_station_head run.mode run.parity
        (Engine.stateAt (.delay run.initial) run.word.bits 0) (run.word.bits[0]'positive)))
    rw [origin,control,data.2.2.1,data.2.2.2,data.2.1]
    simp only [Option.map_some,Prod.fst,Prod.snd]
    apply congrArg some
    apply Prod.ext
    · funext axis;fin_cases axis <;> rfl
    · rfl
  have length : 0<(piece.moves run.frame.turn).length := by
    cases eq : piece.moves run.frame.turn with
    | nil => rw [eq] at head;cases head
    | cons first rest => simp
  let after : Occurrence := ⟨ref,parent,piece,run.frame,rfl,
    List.ne_nil_of_length_pos positive,⟨0,length⟩,none,rfl⟩
  have move : after.localMove=(Tile.Checker.TreeStock.pos (-1) 1 1,
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile run.entryFrame.turn
        (Tile.Construction.Passes.Delay.Driver.luTile run.mode run.entryParity
            Tile.Construction.Passes.Delay.Control.initial)) := by
    change (piece.moves run.frame.turn)[0]'length=_
    rw [List.head?_eq_getElem?] at head
    exact Option.some.inj ((List.getElem?_eq_getElem length).symm.trans head)
  refine ⟨after,rfl,rfl,rfl,rfl,rfl,data.2.1,move,?_⟩
  change Position.translate (columnOrigin run.word.bits.length 0)
      (Tile.Checker.TreeStock.pos (-1) 1 0)=_
  rw [origin]
  funext axis;fin_cases axis <;> rfl

private theorem boundary_lo3_frame (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (state : Tile.Construction.Passes.Delay.Control.DState) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.north mu (.lo p state 3))
        f=
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
          (.lo p state 3)) := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.FrameAction.standard_rotLabel,
    Tile.Construction.Family.F0DelayTagged.taggedSpell]
  change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+f)=_
  rw [zero_add]
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ f

/-- The actual final TDM pass enters the first DELAY station, with the
handed full word and generation-zero control produced internally. -/
theorem raw_tdm_terminal_delay_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (mu p : Bool) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) (final : ¬j.val<2) :
    ∃ after : Occurrence,SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
      _ positive
  have forward : e=Tile.Checker.TreeStock.zp := by
    rcases gate_directions word j mu p r source last e label parentFace with back | top
    · exfalso
      apply fresh
      rw [position,back,(gate_input word j mu p r source last).2]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
          (AuthSource.outgoing r : AuthSource code hcode hseed)
    · exact top
  let nextWord := word.write (SourcePiece.tdmRoute word j mu p).output
  let frame := r.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))
  let run : DelayRun := ⟨nextWord,frame,Tile.Construction.Passes.Tdm.RouteFamily.delayMode mu,
    Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p),0⟩
  have data := delay_zero_data run rfl
  have bits : run.word.bits=word.bits := by
    rw [data.1]
    simp only [run,nextWord,WordVersion.write,SourcePiece.output,
        Tile.Construction.Passes.Delay.Generation.tdm_output]
  have nonempty : 0<run.word.bits.length := by
    rw [bits]
    have own := r.nonemptyWord
    rw [source] at own
    exact List.length_pos_of_ne_nil own
  obtain ⟨after,piece,ref,parentEq,none,first,afterFrame,move,pred⟩ :=
    first_delay_target run rfl (.birth (history.rank c)) r.ref nonempty
  have output := gate_output word j mu p r source last
  rw [forward] at parentFace childFace
  have actualChildFace := childFace
  have labelEq := Option.some.inj (parentFace.symm.trans output)
  rw [labelEq] at childFace
  have childTile : (history.placement c).tile=after.tile := by
    change (history.placement c).tile=after.localMove.2
    rw [move]
    have member := Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock,childFace⟩
    change (history.placement c).tile ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      Tile.Checker.TreeStock.zm (some (Tile.Construction.Frames.Frozen.label r.frame.turn
        (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j mu p))) at member
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch,dif_neg final] at member
    rw [←boundary_lo3_frame] at member
    change (history.placement c).tile ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      Tile.Checker.TreeStock.zm
          (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.north run.mode (.lo run.entryParity Tile.Construction.Passes.Delay.Control.initial 3))
            r.frame.turn)) at member
    rw [Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre] at member
    exact Finset.mem_singleton.mp member
  have hand : r.source.handoff r.frame=some (.outgoing after.source.context after.frame) := by
    rw [source,SourcePiece.handoff,dif_neg final,piece,afterFrame]
    rfl
  have oldPosition : r.position=r.frame.place (Tile.Checker.TreeStock.pos (-1) 18 (-7)) := by
    change r.frame.place r.localMove.1=_
    rw [source_gate word j mu p r source last]
  have edge : nbr r.position Tile.Checker.TreeStock.zp=after.position := by
    change nbr r.position Tile.Checker.TreeStock.zp=after.frame.place after.localMove.1
    rw [oldPosition,afterFrame,move]
    have fixed : Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn
        Tile.Checker.TreeStock.zp=Tile.Checker.TreeStock.zp := by
      generalize r.frame.turn=f
      fin_cases f <;> rfl
    rw [←fixed,Tile.Construction.Return.KeyedReturnContact.place_nbr]
    change r.frame.place (nbr (Tile.Checker.TreeStock.pos (-1) 18 (-7)) Tile.Checker.TreeStock.zp)=
      (r.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))).place
          (Tile.Checker.TreeStock.pos (-1) 1 1)
    rw [Tile.Construction.Tower.PredCell.shift_place]
    apply congrArg r.frame.place
    funext axis;fin_cases axis <;> rfl
  have predecessor : after.predecessorPosition=r.position := by
    change after.frame.place after.predecessorLocal=r.position
    rw [afterFrame,pred,oldPosition]
    change (r.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))).place
      (Tile.Checker.TreeStock.pos (-1) 1 0)=_
    rw [Tile.Construction.Tower.PredCell.shift_place]
    apply congrArg r.frame.place
    funext axis;fin_cases axis <;> rfl
  have afterInput : after.inputFace=Tile.Checker.TreeStock.zm := by
    change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
        after.predecessorLocal)=_
    rw [move,pred]
    have native : Tile.Construction.Select.Select.routeDirection
        (Tile.Checker.TreeStock.pos (-1) 1 1)
        (Tile.Checker.TreeStock.pos (-1) 1 0)=Tile.Checker.TreeStock.zm := by decide +kernel
    rw [native,afterFrame]
    change Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn Tile.Checker.TreeStock.zm=_
    generalize r.frame.turn=f
    fin_cases f <;> rfl
  have actual : nbr r.position e=after.position := by rw [forward];exact edge
  refine ⟨after,⟨SourceGraph.handoff r after hand last first none,parentEq,predecessor.symm,?_,?_⟩,
    ref,parentEq,none,Prod.ext (position.trans actual) childTile⟩
  · rw [afterInput,←edge]
    exact nbr_nbr_opposite _ _
  · refine ⟨label,?_,?_⟩
    · rw [afterInput,←childTile]
      exact actualChildFace
    · rw [afterInput]
      exact parentFace


open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

/-- The inherited stop is actual source occupancy, independent of the
reference route used only for its geometric masks. -/
private theorem route_stop_mem_Blk (r : Occurrence) :
    r.frame.place (Tile.Checker.TreeStock.pos (-1) 8 4) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have stageEq : stage (AuthSource.outgoing r : AuthSource code hcode hseed)=
      some (.outgoing r.source.context r.frame) := rfl
  rw [stageEq]
  change _ ∈ (needs hcode hseed (.outgoing r.source.context r.frame)).map Need.position
  unfold needs
  exact List.mem_map.mpr ⟨⟨.stop,r.frame.place (Tile.Checker.TreeStock.pos (-1) 8 4)⟩,
    by simp [strip],rfl⟩

/-- Every original reference blocker is occupied by an actual earlier
station writer or the inherited stop. The reference inventory itself is
never used to infer an installed receiver. -/
theorem blocker_not_birth {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (mu p : Bool) (source : r.source=.tdmRoute word j mu p)
    (fresh : (history.placement c).position∉(AuthSource.outgoing r :
        AuthSource code hcode hseed).Blk)
    (q : Position 3) (blocked : q∈Tile.Construction.Passes.Tdn.RouteJ.BR word.bits.length)
    (position : r.frame.place q=(history.placement c).position) : False := by
  simp only [Tile.Construction.Passes.Tdn.RouteJ.BR,List.mem_toFinset,List.mem_map] at blocked
  obtain ⟨point,member,rfl⟩ := blocked
  simp only [Tile.Construction.Passes.Tdn.RouteJ.blockersR,List.mem_append,List.mem_map,
      List.mem_range,
    List.mem_singleton] at member
  rcases member with ⟨column,bound,rfl⟩ | stop
  · have coordinate : Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.guideC column)=
        Position.translate (columnOrigin word.bits.length column)
            (Tile.Checker.TreeStock.pos 31 8 6) := by
      rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq bound]
      funext axis;fin_cases axis <;>
        simp [Tile.Construction.Passes.Out.BtermLiftJ.P,Tile.Construction.Passes.Tdn.RouteJ.guideC,
            Position.translate_apply,Tile.Checker.TreeStock.pos]
    rw [coordinate] at position
    exact guide_not_birth T c hc a ha r registered word j mu p source ⟨column,bound⟩ position
  · rw [stop] at position
    exact fresh (position ▸ route_stop_mem_Blk (code:=code) (hcode:=hcode) (hseed:=hseed) r)

/-- Rendered source steps retain the symbolic native route mask. The
predecessor includes the actual reset producer even at ordinal zero. -/
theorem occurrence_step_mask (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ out,nbr r.localMove.1 out=((r.source.moves r.frame.turn)[r.index.val+1]'more).1 ∧
      ∀ d,d≠out → nbr r.localMove.1 d=r.predecessorLocal ∨
        nbr r.localMove.1 d∈Tile.Construction.Passes.Tdn.RouteJ.BR word.bits.length ∨
        r.tile (r.frame.direction d)=none := by
  let xs := Tile.Construction.Passes.Tdn.RouteJ.routeBody id word.bits.length
  let spell : PhysicalTile 3 LR → PhysicalTile 3 String := GlueLift.liftTile (spellTM j mu p)
  let render : PhysicalMove 3 LR → StringMove := fun m =>
    (m.1,Tile.Construction.Frames.Frozen.tile r.frame.turn (spell m.2))
  have moves : r.source.moves r.frame.turn=xs.map render := by
    rw [source,source_moves,←body_view]
    rfl
  have length : (r.source.moves r.frame.turn).length=xs.length := by rw [moves,List.length_map]
  have lookup (k : Nat) (hk : k<(r.source.moves r.frame.turn).length) :
      (r.source.moves r.frame.turn)[k]'hk=render (xs[k]'(lt_of_lt_of_eq hk length)) := by
    have same := congrArg (fun ys : List StringMove => ys[k]?) moves
    simp only [List.getElem?_map,List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (lt_of_lt_of_eq hk length),Option.map_some,Option.some.injEq] at same
    exact same
  let old := xs[r.index.val]'(lt_of_lt_of_eq r.index.isLt length)
  let next := xs[r.index.val+1]'(lt_of_lt_of_eq more length)
  have move : r.localMove=render old := lookup _ _
  have nextMove : (r.source.moves r.frame.turn)[r.index.val+1]'more=render next := lookup _ _
  have positive : 1≤word.bits.length := by
    have h := r.nonemptyWord
    rw [source] at h
    exact List.length_pos_of_ne_nil h
  have pred : r.predecessorLocal=previous (Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.predR word.bits.length))
      xs r.index.val := by
    unfold Occurrence.predecessorLocal
    split
    next zero =>
      rw [zero,source,SourcePiece.producer]
      simp only [previous]
      rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega)]
      have cast : ((word.bits.length-1 : Nat) : Int)=(word.bits.length : Int)-1 := by omega
      funext axis;fin_cases axis <;>
        simp [Tile.Construction.Passes.Tdn.RouteJ.predR,Tile.Construction.Passes.Tdn.RouteJ.sh32,
            Tile.Construction.Passes.Out.BtermLiftJ.P,
          Position.translate_apply,Tile.Checker.TreeStock.pos,cast] <;> ring
    next nonzero =>
      rw [lookup (r.index.val-1) (by omega)]
      rw [previous_nonzero _ _ _ nonzero (by omega)]
  obtain ⟨out,edge,mask⟩ := body_step_mask j mu p word.bits.length positive r.index.val old next
    (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
  refine ⟨out,?_,?_⟩
  · rw [move,nextMove]
    exact edge
  · intro d off
    rcases mask d off with prior | blocked | blank
    · exact Or.inl (by rw [move,pred];exact prior)
    · exact Or.inr (Or.inl (by rw [move];exact blocked))
    · apply Or.inr;apply Or.inr
      change r.localMove.2 (r.frame.direction d)=none
      rw [move]
      change Tile.Construction.Frames.Frozen.tile r.frame.turn (spell old.2)
        ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
            r.frame.turn.val)) d)=none
      simp only [Tile.Construction.Frames.Frozen.tile_apply,Equiv.symm_apply_apply]
      change ((old.2 d).map (spellTM j mu p)).map (Tile.Construction.Frames.Frozen.label
          r.frame.turn)=none
      rw [blank]
      rfl


/-- Original earlier station writers and the inherited strip force a raw
nonterminal child to the actual next source position. Full receiver
identification is a separate whole-stock obligation. -/
theorem raw_serial_position {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (mu p : Bool) (source : r.source=.tdmRoute word j mu p)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    (history.placement c).position=
      r.frame.place ((r.source.moves r.frame.turn)[r.index.val+1]'more).1 := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
      _ positive
  let d := (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow r.frame.turn.val)).symm e
  have physical : r.frame.direction d=e := by
    change (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow r.frame.turn.val)) d=e
    exact Equiv.apply_symm_apply _ e
  have placed : nbr r.position e=r.frame.place (nbr r.localMove.1 d) := by
    rw [←physical]
    change nbr (r.frame.place r.localMove.1) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn
        d)=_
    exact Tile.Construction.Return.KeyedReturnContact.place_nbr r.frame _ d
  obtain ⟨out,edge,mask⟩ := occurrence_step_mask word j mu p r source more
  have forward : d=out := by
    by_contra different
    rcases mask d different with prior | blocked | blank
    · apply fresh
      rw [position,placed,prior]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
          (AuthSource.outgoing r : AuthSource code hcode hseed)
    · exact blocker_not_birth T c hc a (hc ▸ha) r registered word j mu p source fresh
        (nbr r.localMove.1 d) blocked (position.trans placed).symm
    · rw [physical] at blank
      rw [blank] at parentFace
      cases parentFace
  rw [position,placed,forward,edge]


/-- The original next ordinal supplies a complete static source successor
and its actual native receiving entry. This keeps the emitted full tile,
word, frame, source reference and choice before any inventory inverse. -/
theorem serial_successor (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p) (ref : EntryRef)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ (after : Occurrence) (en : Tile.Construction.Passes.Tdn.RouteJ.EntR),
      SourceSuccessor r after ∧ after.source=r.source ∧ after.ref=ref ∧
      after.parent=r.ref ∧ after.choice=none ∧ after.frame=r.frame ∧
      after.localMove=(r.source.moves r.frame.turn)[r.index.val+1]'more ∧
      en∈actualE ∧ after.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn
          (Tile.Construction.Passes.Tdm.RouteRef.rTileM j mu p en) ∧
      after.inputFace=r.frame.direction en.ind := by
  let after : Occurrence := ⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,
    ⟨r.index.val+1,more⟩,none,by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  have graph : SourceGraph r after := by
    apply SourceGraph.serial r after rfl rfl rfl
    unfold ChoiceStep
    rw [route_choice_none word j mu p r source]
    exact Or.inl rfl
  have pred : after.predecessorLocal=r.localMove.1 := by
    change (if h : r.index.val+1=0 then r.source.producer else
        ((r.source.moves r.frame.turn)[r.index.val+1-1]'(by omega)).1)=_
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    rfl
  have predecessor : after.predecessorPosition=r.position := by
    change r.frame.place after.predecessorLocal=r.frame.place r.localMove.1
    rw [pred]
  have afterSource : after.source=.tdmRoute word j mu p := source
  obtain ⟨en,member,tile,input,adjacent⟩ := occurrence_entry word j mu p after afterSource
  have adjacent' : nbr after.position after.inputFace=r.position := by
    rw [input]
    exact adjacent.trans predecessor
  have positive : 1≤word.bits.length := by
    have h := r.nonemptyWord
    rw [source] at h
    exact List.length_pos_of_ne_nil h
  have serial : Tile.Construction.Intake.DeliveryLinks.Serial
      (Tile.Construction.Intake.DeliveryMoves.placed r.frame (r.source.moves r.frame.turn)) := by
    rw [source]
    exact Tile.Construction.Arm.Parents.tdmRoute_serial word j mu p r.frame positive
  have linked := serial r.index.val (by simpa only [Tile.Construction.Intake.DeliveryMoves.placed,
                                          List.length_map] using more)
  simp only [Tile.Construction.Intake.DeliveryMoves.placed,List.getElem_map] at linked
  change Tile.Construction.Intake.DeliveryLinks.SLink (r.position,r.tile)
      (after.position,after.tile) at linked
  obtain ⟨d,edge,bond⟩ := linked
  have nativeEdge : nbr after.position d=r.position := by
    exact edge
  have direction : d=after.inputFace :=
    Tile.Construction.Prefix.StationRoute.nbr_dir_inj (nativeEdge.trans adjacent'.symm)
  rw [direction] at bond
  obtain ⟨label,childFace,parentFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
      _ bond
  refine ⟨after,en,⟨graph,rfl,predecessor.symm,adjacent',label,childFace,parentFace⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,member,tile,input⟩


/-- The raw birth supplies exactly the original emitted successor's
receiving query. All source and Tower restrictions are derived here;
only the whole-stock full-tile inverse remains to be consumed. -/
theorem raw_serial_receiver {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (mu p : Bool) (source : r.source=.tdmRoute word j mu p)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ (after : Occurrence) (en : Tile.Construction.Passes.Tdn.RouteJ.EntR),
      SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      (history.placement c).position=after.position ∧ en∈actualE ∧
      after.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn
          (Tile.Construction.Passes.Tdm.RouteRef.rTileM j mu p en) ∧
      (history.placement
          c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      (history.placement c).tile (r.frame.direction en.ind)=some
        (Tile.Construction.Frames.Frozen.label r.frame.turn
            (spellTM j mu p (Tile.Construction.Passes.Tdn.RouteJ.inLabR en))) := by
  obtain ⟨after,en,successor,same,ref,parentEq,none,frame,move,member,tile,input⟩ :=
    serial_successor word j mu p r source (.birth (history.rank c)) more
  have placed : (history.placement c).position=after.position := by
    have h := raw_serial_position T c hc a ha parent r registered word j mu p source more
    change (history.placement c).position=after.frame.place after.localMove.1
    rw [frame,move]
    exact h
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
      _ positive
  have back : nbr r.position after.inputFace.opposite=after.position := by
    rw [←successor.adjacent]
    exact nbr_nbr_opposite _ _
  have direction : e=after.inputFace.opposite :=
    Tile.Construction.Prefix.StationRoute.nbr_dir_inj (position.symm.trans (placed.trans back.symm))
  have nativeFace : after.tile after.inputFace=some
      (Tile.Construction.Frames.Frozen.label r.frame.turn
          (spellTM j mu p (Tile.Construction.Passes.Tdn.RouteJ.inLabR en))) := by
    rw [tile,input]
    change Tile.Construction.Frames.Frozen.tile r.frame.turn
        (Tile.Construction.Passes.Tdm.RouteRef.rTileM j mu p en)
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          r.frame.turn.val)) en.ind)=_
    simp only [Tile.Construction.Frames.Frozen.tile_apply,Equiv.symm_apply_apply]
    change ((en.t en.ind).map (spellTM j mu p)).map (Tile.Construction.Frames.Frozen.label
        r.frame.turn)=_
    rw [Tile.Construction.Passes.Tdn.RouteJ.inFaceR en
        (Tile.Construction.Passes.Tdn.RouteJ.faces_all en
      (List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] member)).1]
    rfl
  obtain ⟨glue,afterFace,beforeFace⟩ := successor.port
  have glueEq := Option.some.inj (afterFace.symm.trans nativeFace)
  rw [glueEq] at beforeFace
  rw [direction] at parentFace childFace
  have labelEq := Option.some.inj (parentFace.symm.trans beforeFace)
  rw [labelEq,Direction.opposite_opposite,input] at childFace
  exact ⟨after,en,successor,ref,parentEq,none,placed,member,tile,stock,childFace⟩

end Tile.Construction.Passes.Tdm.RouteRegistration
#check @Tile.Construction.Passes.Tdm.RouteRegistration.context
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.base_context
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.context

#check @Tile.Construction.Passes.Tdm.RouteRegistration.actual_receiving_domain
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.actual_receiving_domain

#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.source_moves

#check @Tile.Construction.Passes.Tdm.RouteRegistration.source_gate
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.source_gate

#check @Tile.Construction.Passes.Tdm.RouteRegistration.reference_good
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.reference_good
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.good_at

#check @Tile.Construction.Passes.Tdm.RouteRegistration.guide_not_birth
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.station_writer
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.guide_not_birth

#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.chain_inputs

#check @Tile.Construction.Passes.Tdm.RouteRegistration.body_inputs
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.body_unique
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.body_inputs

#check @Tile.Construction.Passes.Tdm.RouteRegistration.occurrence_entry
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.occurrence_entry

#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.reference_blank
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.reference_step_mask

#check @Tile.Construction.Passes.Tdm.RouteRegistration.body_step_mask
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.body_step_mask

#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.first_tdm_target

#check @Tile.Construction.Passes.Tdm.RouteRegistration.gate_input
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.gate_input

#check @Tile.Construction.Passes.Tdm.RouteRegistration.raw_tdm_terminal_next_node
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.raw_tdm_terminal_next_node

#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.delay_zero_data
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.first_delay_target
#check @Tile.Construction.Passes.Tdm.RouteRegistration.raw_tdm_terminal_delay_node
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.raw_tdm_terminal_delay_node

#check @Tile.Construction.Passes.Tdm.RouteRegistration.blocker_not_birth
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.blocker_not_birth
#check @Tile.Construction.Passes.Tdm.RouteRegistration.occurrence_step_mask
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.occurrence_step_mask

#check @Tile.Construction.Passes.Tdm.RouteRegistration.raw_serial_position
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.raw_serial_position

#check @Tile.Construction.Passes.Tdm.RouteRegistration.serial_successor
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.serial_successor

#check @Tile.Construction.Passes.Tdm.RouteRegistration.raw_serial_receiver
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.raw_serial_receiver

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Lift.Lift1J (Pt)
open Tile.Construction.Passes.Lift.Lift1RouteJ
  (LR serialTileR tailForkTileR westTileR middleForkTileR setFaceR)
open Tile.Construction.Passes.Tdn.RouteJ
  (EntR eT eLo eW eH allE inLabR roleTileL roleTileU baseTileL
   bridgeRoleL crossedL tailTileL lowerTileL headTileL clearAndSetL tile2R)
open Tile.Construction.Passes.Tdm.RouteFamily (Role)
open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)
open Tile.Construction.Passes.Out.OutgoingSource
  (WordVersion SourcePiece StringMove Occurrence plainTile plainTile_eq)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock


theorem actual_all (en : EntR) (hen : en ∈ actualE) : en∈allE :=
  List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen

theorem actual_not_launch (en : EntR) (hen : en ∈ actualE) : inLabR en≠LR.launch := by
  intro equal
  have domain := (actual_receiving_domain en hen).2
  rw [equal] at domain
  exact domain.elim

theorem actual_no_shear_launch (en : EntR) (hen : en ∈ actualE) (k : Nat) :
    inLabR en≠LR.shear LR.launch k := by
  intro equal
  have domain := (actual_receiving_domain en hen).2
  rw [equal] at domain
  exact domain.elim

theorem actual_shallow (en : EntR) (hen : en ∈ actualE) :
    Tile.Construction.Passes.Lift.SpellFaithful.Shallow (inLabR en) :=
  (actual_receiving_domain en hen).1

theorem role_actual (r : ShearedRole) :
    ∃ en ∈ actualE, en.t = roleTileL r :=
  Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.role_actual r

theorem route_actual (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) :
    ∃ j mu p en, en ∈ actualE ∧
      t = Tile.Construction.Passes.Tdm.RouteRef.rTileM j mu p en :=
  Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.route_actual t ht

/-- Reverse direction of the checked five block/role equalities.
The original entry and all its tile fields are retained. -/
theorem actual_role (en : EntR) (hen : en ∈ actualE) :
    ∃ r : ShearedRole, en.t = roleTileL r := by
  obtain ⟨hT, hLo, hW, hH⟩ := Tile.Construction.Passes.Tdn.RouteJ.blocks_roles
  have key (E : List EntR) (L : List ShearedRole)
      (tiles : E.map EntR.t = L.map roleTileL)
      (member : en ∈ E) :
      ∃ r : ShearedRole, en.t = roleTileL r := by
    have mapped : en.t ∈ L.map roleTileL := by
      rw [← tiles]
      exact List.mem_map_of_mem member
    obtain ⟨r, _, equal⟩ := List.mem_map.mp mapped
    exact ⟨r, equal.symm⟩
  change en ∈ eT ++ eLo true ++ eLo false ++ eW ++ eH at hen
  simp only [List.mem_append] at hen
  rcases hen with (((ht | hlt) | hlf) | hw) | hh
  · exact key _ _ hT ht
  · exact key _ _ (hLo true) hlt
  · exact key _ _ (hLo false) hlf
  · exact key _ _ hW hw
  · exact key _ _ hH hh

/-- The exact original role generator owns the entire source entry tile. -/
theorem route_family_owned (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) :
    Tile.Construction.Passes.Tdm.RouteRef.rTileM jm mu p en ∈
      Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock := by
  obtain ⟨r, source⟩ := actual_role en hen
  rw [Tile.Construction.Passes.Tdm.RouteRef.rTileM, source,
    Tile.Construction.Passes.Tdm.RouteRef.roleTileL_spellM]
  exact Tile.Construction.Family.Family.gen_mem_stock
    Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily ((jm, mu, p), r)

theorem route_owned (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) :
    Tile.Construction.Passes.Tdm.RouteRef.rTileM jm mu p en ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock :=
  Tile.Construction.Passes.Tdm.PassFamily.route_mem_component
    (route_family_owned jm mu p en hen)

/-- Produce an old-stock witness from the original source role before
using any receiving inverse. -/
theorem route_old (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM jm mu p
        en) ∈
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock :=
  Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.component_old _
    (route_owned jm mu p en hen) f

/-- The same original source tile supplies the exact old query face,
including its physical frame suffix. -/
theorem route_input (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM jm mu p en)
        (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdm.RouteRef.spellTM jm mu p (inLabR en))) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply]
  simp only [Tile.Construction.Travel.TrvStationOrient.rot, Equiv.symm_apply_apply,
    Tile.Construction.Passes.Tdm.RouteRef.rTileM, Tile.Construction.Passes.Lift.Lift1J.relabel,
    Tile.Construction.Passes.Tdn.RouteJ.inFaceR en
      (Tile.Construction.Passes.Tdn.RouteJ.faces_all en (actual_all en hen)).1,
    Option.map_some]


end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)
open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)
open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)
open Tile.Construction.Family.OwnedCore (StemIn HeadIn Sep)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

private theorem route_base_has_M (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (l : LR) (hl : NotShear l) (notLaunch : l ≠ .launch) :
    'M' ∈ (spellTM jm mu p l).toList := by
  cases l with
  | shear a k => exact (hl : False).elim
  | missing => exact (hl : False).elim
  | launch => exact (notLaunch rfl).elim
  | _ =>
      have hm : 'M' ∈ ("TDM" : String).toList := by decide
      dsimp only [spellTM, Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
        Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
        Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
        Tile.Construction.Passes.Tdm.Core.modeSpell]
      simp only [String.toList_append, List.mem_append]
      tauto

theorem route_has_M (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (l : LR) (hl : Shallow l) (notLaunch : l ≠ .launch)
    (notShearLaunch : ∀ k, l ≠ .shear .launch k) :
    'M' ∈ (spellTM jm mu p l).toList := by
  cases l with
  | shear a k =>
      have noBaseLaunch : a ≠ .launch := by
        intro equal
        apply notShearLaunch k
        rw [equal]
      have hm := route_base_has_M jm mu p a hl noBaseLaunch
      dsimp only [spellTM, Tile.Construction.Family.F0Tdm.shearSpelling]
      simp only [String.toList_append, List.mem_append]
      tauto
  | _ => exact route_base_has_M jm mu p _ hl notLaunch

theorem actual_route_has_M (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) :
    'M' ∈ (spellTM jm mu p (inLabR en)).toList :=
  route_has_M jm mu p (inLabR en)
    (Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en (actual_all en hen))
    (actual_not_launch en hen) (actual_no_shear_launch en hen)

private def nonresetRouteHeads : List String :=
  ["c43-r1-edge[", "c43-r1-reset-tail-fork[", "c43-r1-reset-lower[",
   "c43-r1-reset-west-in[", "c43-r1-reset-arrive[", "c43-r1-reset-upper[",
   "c43-r1-shear[tdm,"]
private def dlyResetHead : String := "c43-r1-reset-start["

macro "tdm_route_nonreset_stem" : tactic =>
  `(tactic| repeat (first | exact StemIn.lit (by decide) | apply StemIn.append))

private theorem route_nonreset_stem (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (l : LR) (hl : Shallow l) (notReset : l ≠ .resetStart)
    (notLaunch : l ≠ .launch) :
    StemIn nonresetRouteHeads (spellTM jm mu p l) := by
  cases l with
  | resetStart => exact (notReset rfl).elim
  | launch => exact (notLaunch rfl).elim
  | missing => exact (hl : False).elim
  | _ =>
      dsimp only [spellTM, Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
        Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
        Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
        Tile.Construction.Passes.Tdm.Core.modeSpell, Tile.Construction.Family.F0Tdm.shearSpelling]
      try simp only [← String.append_assoc, String.reduceAppend]
      tdm_route_nonreset_stem

private theorem nonresetRoute_sep :
    ∀ h ∈ nonresetRouteHeads, Sep h [dlyResetHead] := by decide

private theorem dly_reset_head (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (token : Tile.Construction.Passes.Delay.Core.ResetToken) :
    ∃ rest, Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell mu p token =
      dlyResetHead ++ rest := by
  have regroup (a b c d e : String) :
      dlyResetHead ++ a ++ b ++ c ++ d ++ e =
        dlyResetHead ++ (a ++ b ++ c ++ d ++ e) := by
    simp only [String.append_assoc]
  exact ⟨_, regroup (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p) ","
    (Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token) "]~"
    (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu)⟩

private theorem dly_reset_base_ne (dmu : Tile.Construction.Passes.Delay.Control.Mode)
    (dp : Tile.Construction.Passes.Delay.Control.Parity)
        (token : Tile.Construction.Passes.Delay.Core.ResetToken)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) (l : LR)
    (hl : Shallow l) (notLaunch : l ≠ .launch) :
    Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell dmu dp token ≠
      spellTM jm mu p l := by
  by_cases isReset : l = .resetStart
  · subst l
    exact Tile.Construction.Passes.Delay.FieldGrammar.resetStart_ne_tdm dmu dp token jm mu p
  · intro equal
    obtain ⟨rest,head⟩ := dly_reset_head dmu dp token
    have incoming : HeadIn [dlyResetHead] (spellTM jm mu p l) := by
      rw [← equal,head]
      exact HeadIn.of_stemIn
        ((StemIn.lit (by simp : dlyResetHead ∈ [dlyResetHead])).append rest)
    exact Tile.Construction.Family.OwnedCore.not_headIn_of_stemIn nonresetRoute_sep
      (route_nonreset_stem jm mu p l hl isReset notLaunch) incoming

private theorem dly_reset_safe (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (token : Tile.Construction.Passes.Delay.Core.ResetToken) :
    Tile.Construction.Travel.TrvComponentOrient.FrameSafe
      (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell mu p token) := by
  dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
  rw [String.append_assoc]
  apply Tile.Construction.Travel.TrvComponentOrient.fs_append
  · cases mu <;> decide
  · cases mu <;> decide

private theorem dly_framed_reset_ne (dmu : Tile.Construction.Passes.Delay.Control.Mode)
    (dp : Tile.Construction.Passes.Delay.Control.Parity)
        (token : Tile.Construction.Passes.Delay.Core.ResetToken)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) (l : LR)
    (hl : Shallow l) (notLaunch : l ≠ .launch) (j f : Fin 4) :
    Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell dmu dp token) ≠
      Tile.Construction.Frames.Frozen.label f (spellTM jm mu p l) := by
  intro equal
  have frames := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (dly_reset_safe dmu dp token)
    (Tile.Construction.Passes.Tdm.ComponentOrient.route_fs jm mu p l hl) equal
  exact dly_reset_base_ne dmu dp token jm mu p l hl notLaunch frames.2

private theorem noM_append {a b : String}
    (ha : 'M' ∉ a.toList) (hb : 'M' ∉ b.toList) :
    'M' ∉ (a ++ b).toList := by
  simpa only [String.toList_append,List.mem_append,not_or] using And.intro ha hb

private theorem noM_decimal (n : Nat) : 'M' ∉ (toString n).toList := by
  intro h
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'M' (by simpa using h)
  exact (by decide : ('M' : Char).isDigit ≠ true) hd

private theorem render_noM (s : String) (j : Fin 4) (h : 'M' ∉ s.toList) :
    'M' ∉ (Tile.Construction.Family.F0DelayTagged.render (s,j)).toList := by
  dsimp only [Tile.Construction.Family.F0DelayTagged.render]
  split
  · exact h
  · exact noM_append (noM_append h (by decide)) (noM_decimal j.val)

private theorem boundary_ordinary_noM (g : Tile.Construction.Passes.Delay.Core.Label)
    (notReset : ∀ mu p token, g ≠ .resetStart mu p token) (j : Fin 4) :
    'M' ∉ (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j).toList := by
  have base : 'M' ∉ (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1.toList := by
    cases g with
    | gate dmu dp =>
        change 'M' ∉ (Tile.Construction.Family.F0DelayTagged.gateBase dmu dp).toList
        cases dmu <;> cases dp <;> decide
    | resetStart dmu dp token => exact (notReset dmu dp token rfl).elim
    | _ => exact Tile.Construction.Passes.Tdm.StationRegistration.DelayFields.ordinary_noM _
            notReset
  change 'M' ∉ (Tile.Construction.Family.F0DelayTagged.render
    ((Tile.Construction.Family.F0DelayTagged.taggedSpell g).1,
      (Tile.Construction.Family.F0DelayTagged.taggedSpell g).2+j)).toList
  exact render_noM _ _ base

private theorem route_input_unframed (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) :
    rTileM jm mu p en en.ind = some (spellTM jm mu p (inLabR en)) := by
  change (en.t en.ind).map (spellTM jm mu p) = _
  rw [Tile.Construction.Passes.Tdn.RouteJ.inFaceR en
      (Tile.Construction.Passes.Tdn.RouteJ.faces_all en (actual_all en hen)).1,
    Option.map_some]

theorem dly_boundary_route_ne (g : Tile.Construction.Passes.Delay.Core.Label)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (j f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
      Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en)) := by
  have ordinary (g : Tile.Construction.Passes.Delay.Core.Label)
      (notReset : ∀ dmu dp token, g ≠ .resetStart dmu dp token) :
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
        Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en)) := by
    have left := boundary_ordinary_noM g notReset j
    have right : 'M' ∈
        (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en))).toList := by
      rw [Tile.Construction.Frames.Frozen.label,String.toList_append]
      exact List.mem_append_left _ (actual_route_has_M jm mu p en hen)
    intro equal
    apply left
    rw [equal]
    exact right
  cases g with
  | route dmu dp key port =>
      simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
        Tile.Construction.Passes.Delay.TailRegistration.tdm_route_apart
          (rTileM jm mu p en) (route_family_owned jm mu p en hen)
          en.ind (spellTM jm mu p (inLabR en))
          (route_input_unframed jm mu p en hen)
          (.route dmu dp key port) (by trivial) j f
  | west w =>
      simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
        Tile.Construction.Passes.Delay.TailRegistration.tdm_route_apart
          (rTileM jm mu p en) (route_family_owned jm mu p en hen)
          en.ind (spellTM jm mu p (inLabR en))
          (route_input_unframed jm mu p en hen)
          (.west w) (by trivial) j f
  | resetStart dmu dp token =>
      have render :
          Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
              (.resetStart dmu dp token) j =
            Tile.Construction.Frames.Frozen.label j
              (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell dmu dp token) := by
        dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
          Tile.Construction.Family.F0DelayTagged.taggedSpell,
              Tile.Construction.Family.FrameAction.standard_rotLabel,
          Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk]
        rw [zero_add]
        dsimp only [Tile.Construction.Family.F0DelayTagged.render,
            Tile.Construction.Frames.Frozen.label,
          Tile.Construction.Frames.Frozen.suffix,Tile.Construction.Passes.Delay.Spelling.spell]
        split_ifs <;> simp only [String.append_empty,String.append_assoc]
      rw [render]
      exact dly_framed_reset_ne dmu dp token jm mu p (inLabR en)
        (Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en (actual_all en hen))
        (actual_not_launch en hen) j f
  | _ => exact ordinary _ (by intro dmu dp token equal; cases equal)

theorem dly_component_route_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f : Fin 4) :
    t (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) ≠
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en))) := by
  obtain ⟨u,hu,rfl⟩ := (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp
      owned
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
  intro equal
  obtain ⟨g,hg,hlabel⟩ := Option.map_eq_some_iff.mp equal
  exact dly_boundary_route_ne g jm mu p en hen j f hlabel

theorem new_route_ne (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.newTile a j i
        (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) ≠
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en))) := by
  intro face
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i _ _
      face with
    reset | ⟨n,fresh⟩ | ⟨d,l,_,_,boundary⟩
  · exact dly_boundary_route_ne _ jm mu p en hen j f reset.2.2.symm
  · exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face
      (Tile.Construction.Passes.Delay.DepositRepairStock.fields a n) j
      (Tile.Construction.Frames.Frozen.tile f (rTileM jm mu p en))
      (route_old jm mu p en hen f)
      (Tile.Construction.Travel.TrvStationOrient.rot f en.ind)
      (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en)))
      (route_input jm mu p en hen f) fresh.symm
  · exact dly_boundary_route_ne l jm mu p en hen j f boundary.symm

theorem N_route_ne (t : PhysicalTile 3 String)
    (owned : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.N)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f : Fin 4) :
    t (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) ≠
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en))) := by
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff t).mp owned
  exact new_route_ne a j i jm mu p en hen f

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (Ent inLab inFace_some)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Tdn.StructJ (tag entsN allShapesN)
open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)
open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)
open Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver
  (input_from_query received_face)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

/-- Recover every original context field before identifying the full entry tile. -/
theorem route_same (jm jm' : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu mu' p p' : Bool) (en en' : EntR)
    (hen : en ∈ actualE) (hen' : en' ∈ actualE)
    (labels : spellTM jm mu p (inLabR en) =
      spellTM jm' mu' p' (inLabR en')) :
    rTileM jm mu p en = rTileM jm' mu' p' en' := by
  obtain ⟨pass, mode, parity, label⟩ :=
    context jm jm' mu mu' p p' (inLabR en) (inLabR en')
      (actual_receiving_domain en hen).1 (actual_receiving_domain en' hen').1
      (actual_receiving_domain en hen).2 (actual_receiving_domain en' hen').2 labels
  have entry : en = en' := Tile.Construction.Passes.Tdn.RouteOrient.inLabR_inj
    (actual_all en hen) (actual_all en' hen') label
  cases pass
  cases mode
  cases parity
  cases entry
  rfl

/-- Full inverse inside the original TDM component, including reset. -/
theorem component_route (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' t (Tile.Construction.Travel.TrvStationOrient.rot
        f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en)))) :
    Tile.Construction.Frames.Frozen.tile f' t = Tile.Construction.Frames.Frozen.tile f
        (rTileM jm mu p en) := by
  have source : Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm
      (spellTM jm mu p (inLabR en)) en.ind :=
    Or.inr ⟨jm, mu, p, en, actual_all en hen, rfl, rfl⟩
  have alternatives :
      (∃ j nu q beta e, e ∈ entsN q beta ∧
        t = Tile.Construction.Passes.Tdm.StationRef.strTileM j nu q beta e) ∨
      (∃ j nu q e, e ∈ actualE ∧ t = rTileM j nu q e) := by
    rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at ht
    simp only [Finset.mem_union] at ht
    rcases ht with ((hs | hg) | hf) | hr
    · exact Or.inl (Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t (Or.inl hs))
    · exact Or.inl (Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t
        (Or.inr (Or.inl hg)))
    · exact Or.inl (Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t
        (Or.inr (Or.inr hf)))
    · exact Or.inr (route_actual t hr)
  rcases alternatives with
      ⟨j, nu, q, beta, e, he, rfl⟩ | ⟨j, nu, q, e, he, rfl⟩
  · obtain ⟨_, _, actual⟩ := input_from_query
      Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_functional
      Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe
      (Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
        (Tile.Construction.Passes.Tdm.LabelDir.station_oriented j nu q beta e he))
      _ _ source f f' face
    change (e.t e.ind).map (Tile.Construction.Passes.Tdm.StationRef.spellM j nu q beta) =
        _ at actual
    rw [inFace_some ((allShapesN q beta).ent e he).1,
      Option.map_some, Option.some.injEq] at actual
    rw [← Tile.Construction.Passes.Tdm.LabelDir.spellGM_tag j nu 0 q beta (inLab e)] at actual
    exact (Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.route_not_station_input
      j jm nu mu q beta p e he en hen actual).elim
  · obtain ⟨frames, _, actual⟩ := input_from_query
      Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_functional
      Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe
      (Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inr h)
        (Tile.Construction.Passes.Tdm.RouteRef.route_oriented j nu q e (actual_all e he)))
      _ _ source f f' face
    subst f'
    change (e.t e.ind).map (spellTM j nu q) = _ at actual
    rw [Tile.Construction.Passes.Tdn.RouteJ.inFaceR e (Tile.Construction.Passes.Tdn.RouteJ.faces_all
        e (actual_all e he)).1,
      Option.map_some, Option.some.injEq] at actual
    exact congrArg (Tile.Construction.Frames.Frozen.tile f)
      (route_same j jm nu mu q p e en he hen actual)

/-- Preserve genuine TRV outputs; first force the assigned clean input. -/
theorem trv_route_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f f' : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f' t (Tile.Construction.Travel.TrvStationOrient.rot f
        en.ind) ≠
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en))) := by
  intro face
  obtain ⟨i, oriented, clean⟩ :=
    Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.trv_input_clean t ht
  have source : Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm
      (spellTM jm mu p (inLabR en)) en.ind :=
    Or.inr ⟨jm, mu, p, en, actual_all en hen, rfl, rfl⟩
  have forced := input_from_query
    Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.recvMP_functional
    Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.recvMP_safe
    (Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inr h) oriented)
    _ _ (Or.inl source) f f' face
  exact clean _ forced.2.2 (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde source)

/-- Recover original receiving-label and frame witnesses before no-tilde. -/
theorem tdn_route_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f f' : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f' t (Tile.Construction.Travel.TrvStationOrient.rot f
        en.ind) ≠
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en))) := by
  intro face
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a, ha, labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i, oriented, _⟩ := Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t ht
  obtain ⟨d, receiving⟩ := received_face oriented _ a ha
  have source : Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm
      (spellTM jm mu p (inLabR en)) en.ind :=
    Or.inr ⟨jm, mu, p, en, actual_all en hen, rfl, rfl⟩
  obtain ⟨_, equal⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe a d receiving)
    (Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe _ _ source) labels
  subst a
  exact Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde receiving
    (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde source)

/-- Recover the actual LIFT/COPY receiving-label witness before M exclusion. -/
theorem lft_route_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f f' : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f' t (Tile.Construction.Travel.TrvStationOrient.rot f
        en.ind) ≠
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en))) := by
  intro face
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a, ha, labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i, oriented, _⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented t ht
  obtain ⟨d, receiving⟩ := received_face oriented _ a ha
  obtain ⟨_, equal⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe a d receiving)
    (Tile.Construction.Passes.Tdm.ComponentOrient.route_fs jm mu p (inLabR en)
      (Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en (actual_all en hen))) labels
  subst a
  have hM : 'M' ∉ (spellTM jm mu p (inLabR en)).toList :=
    Tile.Construction.Passes.Tdm.CrossOrient.LftClean.receiving 'M' (Or.inl rfl) receiving
  exact hM (actual_route_has_M jm mu p en hen)

/-- Reset is exactly the first original route entry. -/
theorem reset_entry_eq (en : EntR) (hen : en ∈ actualE)
    (reset : inLabR en = .resetStart) :
    en = Tile.Construction.Passes.Tdn.RouteJ.headE Tile.Construction.Passes.Tdn.RouteJ.eT := by
  apply Tile.Construction.Passes.Tdn.RouteOrient.inLabR_inj (actual_all en hen)
    (Tile.Construction.Passes.Tdn.RouteJ.headE_mem Tile.Construction.Passes.Tdn.RouteJ.sub_allE.1)
  exact reset.trans
    (show inLabR (Tile.Construction.Passes.Tdn.RouteJ.headE
        Tile.Construction.Passes.Tdn.RouteJ.eT) = LR.resetStart from rfl).symm

/-- Internal reset branch; the unconditional endpoint derives this case split. -/
theorem star_route_reset (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (reset : inLabR en = .resetStart)
    (f : Fin 4)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en)))) :
    u = Tile.Construction.Frames.Frozen.tile f (rTileM jm mu p en) := by
  have entry := reset_entry_eq en hen reset
  subst en
  change u (Tile.Construction.Travel.TrvStationOrient.rot f ym) =
    some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p .resetStart)) at face
  rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.route_reset_spell] at face
  exact Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.star_reset
    u hu jm mu p f face

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)
open Tile.Construction.Passes.Tdm.RouteRef (spellTM)
open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)
open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB
open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp
open Tile.Construction.Family.ProbeTailOwnForeign (drp_grammar q6d_grammar)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

/-- These are constructor heads of the original ordinary route spelling.
They do not range over entries, states, words, passes, or stock rows. -/
def route_ordinary_heads : List String :=
  ["c43-r1-edge[tail,",
   "c43-r1-reset-tail-fork[",
   "c43-r1-reset-lower[",
   "c43-r1-edge[lower,",
   "c43-r1-reset-west-in[",
   "c43-r1-edge[west,",
   "c43-r1-reset-arrive[",
   "c43-r1-reset-upper[",
   "c43-r1-edge[head,"]

private theorem route_mode_form (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (l : LR) (ordinary : NotShear l) (notLaunch : l ≠ .launch) :
    ∃ base, spellTM jm mu p l = base ++ (if mu then "~T" else "~D") := by
  cases l <;> (try exact ordinary.elim) <;> (try exact (notLaunch rfl).elim)
  all_goals
    dsimp only [spellTM,
      Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
          Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
      Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
      Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
          Tile.Construction.Passes.Tdm.RouteFamily.westIn,
      Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
          Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
      Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
          Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
      Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
          Tile.Construction.Passes.Tdm.RouteFamily.keyed,
      Tile.Construction.Passes.Tdm.Core.modeSpell]
    exact ⟨_, rfl⟩

macro "tdm_route_ordinary_stem" : tactic =>
  `(tactic| repeat (first
    | exact StemIn.lit (by decide)
    | apply StemIn.append))

private theorem route_ordinary_stem (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) :
    StemIn route_ordinary_heads (spellTM jm mu p l) := by
  cases l <;> (try exact ordinary.elim) <;>
    (try exact (notReset rfl).elim) <;> (try exact (notLaunch rfl).elim)
  all_goals
    dsimp only [spellTM,
      Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
          Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
      Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
      Tile.Construction.Passes.Tdm.RouteFamily.westIn,
          Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
      Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
          Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
      Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
          Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
      Tile.Construction.Passes.Tdm.RouteFamily.keyed, Tile.Construction.Passes.Tdm.Core.modeSpell]
    simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
    simp only [← String.append_assoc, String.reduceAppend]
    tdm_route_ordinary_stem

private theorem route_ordinary_head (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    HeadIn route_ordinary_heads (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p l)) :=
  (HeadIn.of_stemIn (route_ordinary_stem jm mu p l ordinary notReset notLaunch)).append _

private theorem ordinary_stem_ne {P : List String} {a : String}
    (sep : ∀ h ∈ P, Sep h route_ordinary_heads) (source : StemIn P a)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) (l : LR)
    (ordinary : NotShear l) (notReset : l ≠ .resetStart)
    (notLaunch : l ≠ .launch) (j f : Fin 4) :
    Tile.Construction.Frames.Frozen.label j a ≠ Tile.Construction.Frames.Frozen.label f
        (spellTM jm mu p l) := by
  intro same
  have incoming := route_ordinary_head jm mu p l ordinary notReset notLaunch f
  rw [← same] at incoming
  exact not_headIn_of_stemIn sep (source.append (Tile.Construction.Frames.Frozen.suffix j)) incoming

/-- Original mode suffixes are compared after both actual physical frames.
No delimiter-free or frame-safe base is postulated. -/
private theorem ordinary_closed_ne {a : String} (closed :
    Tile.Construction.Prefix.EvenSourceLabels.Closed a)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) (l : LR)
    (ordinary : NotShear l) (notLaunch : l ≠ .launch) (j f : Fin 4) :
    Tile.Construction.Frames.Frozen.label j a ≠ Tile.Construction.Frames.Frozen.label f
        (spellTM jm mu p l) := by
  intro same
  obtain ⟨base, mode⟩ := route_mode_form jm mu p l ordinary notLaunch
  rw [mode] at same
  have different := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed base mu closed
      f j
  apply different
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      same.symm

private theorem ordinary_side_ne (a : String) (side : Fin 4)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) (l : LR)
    (ordinary : NotShear l) (notLaunch : l ≠ .launch) (j f : Fin 4) :
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Labels.SourceSpell.side a side) ≠
      Tile.Construction.Frames.Frozen.label f (spellTM jm mu p l) := by
  intro same
  obtain ⟨base, mode⟩ := route_mode_form jm mu p l ordinary notLaunch
  rw [mode] at same
  have different := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side base a mu f j
      side
  apply different
  simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using
      same.symm

private theorem route_side0_eq (a : String) :
    a ++ "#side0" = Tile.Construction.Labels.SourceSpell.side a (0 : Fin 4) := by
  unfold Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
  exact congrArg (fun suffix : String => a ++ suffix) (by decide)

/-- The original non-F catalogue grammars suffice except for the two
source folds whose reset/route heads genuinely overlap. -/
theorem regular_route_free (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ j, fam ≠ .f j)
    (notEven : ∀ j, fam ≠ .q6e j)
    (notZ : ∀ j, fam ≠ .z10b j) :
    Free (HeadIn route_ordinary_heads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam) := by
  cases fam with
  | f j => exact (nonF j rfl).elim
  | q6e j => exact (notEven j rfl).elim
  | z10b j => exact (notZ j rfl).elim
  | bgate j => exact free_of_stemGrammar (bgate_grammar j) (by stem_sep)
  | bgateSide side j => exact free_of_stemGrammar (bgateSide_grammar side j) (by stem_sep)
  | cbp side => exact free_of_stemGrammar (cbp_grammar side) (by stem_sep)
  | cdprime j => exact free_of_stemGrammar (cdprime_grammar j) (by stem_sep)
  | drp j => exact free_of_stemGrammar (drp_grammar j) (by stem_sep)
  | fan side => exact free_of_stemGrammar (fan_grammar side) (by stem_sep)
  | fup side => exact free_of_stemGrammar (fup_grammar side) (by stem_sep)
  | leg j => exact free_of_stemGrammar (leg_grammar j) (by stem_sep)
  | originGate j => exact free_of_stemGrammar (originGate_grammar j) (by stem_sep)
  | originProbeRace j => exact free_of_stemGrammar (originProbeRace_grammar j) (by stem_sep)
  | originRetCd j => exact free_of_stemGrammar (originRetCd_grammar j) (by stem_sep)
  | originSeal j => exact free_of_stemGrammar (originSeal_grammar j) (by stem_sep)
  | q6d j => exact free_of_stemGrammar (q6d_grammar j) (by stem_sep)
  | q6eStitch j => exact free_of_stemGrammar (q6eStitch_grammar j) (by stem_sep)
  | race55 j => exact free_of_stemGrammar (race55_grammar j) (by stem_sep)
  | ret j => exact free_of_stemGrammar (ret_grammar j) (by stem_sep)
  | retSide side j => exact free_of_stemGrammar (retSide_grammar side j) (by stem_sep)
  | seed => exact free_of_stemGrammar seed_grammar (by stem_sep)

private theorem q6e_ordinary_ne (j : Fin 4)
    (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).Index)
    (e : Direction 3) (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (l : LR) (ordinary : NotShear l) (notLaunch : l ≠ .launch) (f : Fin 4) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i e ≠
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p l)) := by
  intro equal
  obtain ⟨t, owned, d, a, face, render⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_face j i
      e _ equal
  rcases Tile.Construction.Prefix.EvenSourceLabels.base_closed t owned d a face with
      closed | ⟨b, rfl⟩
  · exact ordinary_closed_ne closed jm mu p l ordinary notLaunch j f render.symm
  · rw [route_side0_eq] at render
    exact ordinary_side_ne b 0 jm mu p l ordinary notLaunch j f render.symm

open Tile.Construction.Prefix.EvenSourceLabels in
private theorem route_q6_closed (g : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Tile.Construction.Prefix.EvenSourceLabels.Closed (Tile.Construction.Prefix.Spelling.labelSpell
        g) := by
  cases g with
  | north port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.northPortSpell, Tile.Construction.Prefix.Spelling.northBase]
    all_goals exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _ (by closed_lit)
  | guide p s port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.guidePortSpell]
    all_goals exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _ (by closed_lit)
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    first | closed_lit | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                            (by closed_lit)

open Tile.Construction.Prefix.EvenSourceLabels in
private theorem route_seal_closed (port : Tile.Construction.Prefix.SealLN.Port) :
    Tile.Construction.Prefix.EvenSourceLabels.Closed (Tile.Construction.Prefix.SealLN.spell
        port) := by
  cases port with
  | launch => exact (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped _).2
  | _ =>
    dsimp only [Tile.Construction.Prefix.SealLN.spell, Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]
    first | closed_lit | exact Tile.Construction.Prefix.EvenSourceLabels.Closed.of_append _
                            (by closed_lit)

/-- The six original source summands are kept. In particular the PROBE
reset heads are not claimed to be prefix-separated from route heads. -/
private theorem z10_core_ordinary_ne
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock)
    (e : Direction 3) (a : String) (face : t e = some a)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) (l : LR)
    (ordinary : NotShear l) (notReset : l ≠ .resetStart)
    (notLaunch : l ≠ .launch) (j f : Fin 4) :
    Tile.Construction.Frames.Frozen.label j a ≠ Tile.Construction.Frames.Frozen.label f
        (spellTM jm mu p l) := by
  rw [Tile.Construction.FrameZero.Core.coreFamily] at ht
  simp only [Tile.Construction.Family.Family.stock_union, Finset.mem_union] at ht
  rcases ht with ht | ht | ht | ht | ht | ht
  · obtain ⟨s, b, q, source, hs, rfl⟩ :=
      (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff t).mp ht
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp face
    exact ordinary_closed_ne (route_q6_closed g)
      jm mu p l ordinary notLaunch j f
  · obtain ⟨role, rfl, _⟩ := (Tile.Construction.Prefix.WorkingReset.mem_fibre_iff e a t).mp
      (Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht, face⟩)
    exact ordinary_stem_ne (P := Tile.Construction.Prefix.EvenStationForeign.coreE) (by decide)
      (Tile.Construction.Prefix.EvenStationForeign.wr_stem role e a face)
      jm mu p l ordinary notReset notLaunch j f
  · change t ∈ Tile.Construction.Prefix.Return.recipe.family.stock at ht
    rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at ht
    obtain ⟨role, rfl⟩ := (Tile.Construction.Prefix.Return.mem_stock_iff t).mp ht
    change (Tile.Construction.Prefix.Return.typedFaces role e).map
        Tile.Construction.Prefix.Return.spell =
      some a at face
    obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
    exact ordinary_stem_ne (P := Tile.Construction.Prefix.EvenStationForeign.coreE) (by decide)
      (Tile.Construction.Prefix.EvenStationForeign.return_stem port)
      jm mu p l ordinary notReset notLaunch j f
  · obtain ⟨role, rfl⟩ := (Tile.Construction.Prefix.SealLN.mem_stock_iff t).mp ht
    change (Tile.Construction.Prefix.SealLN.typedFaces role e).map
        Tile.Construction.Prefix.SealLN.spell =
      some a at face
    obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
    exact ordinary_closed_ne (route_seal_closed port)
      jm mu p l ordinary notLaunch j f
  · rcases Tile.Construction.Prefix.EvenSourceLabels.probeStation_shape t ht e a face with
      shaped | ⟨base, _, rfl⟩
    · exact ordinary_closed_ne shaped.2 jm mu p l ordinary notLaunch j f
    · rw [route_side0_eq]
      exact ordinary_side_ne base 0 jm mu p l ordinary notLaunch j f
  · exact ordinary_closed_ne (Tile.Construction.Prefix.EvenSourceLabels.reset_shaped t ht e a
      face).2
      jm mu p l ordinary notLaunch j f

private theorem z10_ordinary_ne (j : Fin 4)
    (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock)
    (e : Direction 3) (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (l : LR) (ordinary : NotShear l) (notReset : l ≠ .resetStart)
    (notLaunch : l ≠ .launch) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p l)) := by
  intro equal
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
  obtain ⟨a, source, render⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j
      i e _ equal
  rcases source with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ordinary_stem_ne (P := Tile.Construction.Prefix.EvenStationForeign.SDe) (by stem_sep)
      (Tile.Construction.Prefix.EvenStationForeign.seed_stem _
        (Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.FrameZero.Seed.family i) _
            a hi)
      jm mu p l ordinary notReset notLaunch j f render
  · exact ordinary_stem_ne (P := Tile.Construction.Prefix.EvenStationForeign.SDe) (by stem_sep)
      (Tile.Construction.Prefix.EvenStationForeign.drop_stem _
        (Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.FrameZero.Drop.family i) _
            a hi)
      jm mu p l ordinary notReset notLaunch j f render
  · exact z10_core_ordinary_ne _
      (Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.FrameZero.Core.coreFamily i)
          _ a hi
      jm mu p l ordinary notReset notLaunch j f render

private theorem nonF_ordinary_ne (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ j, fam ≠ .f j) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family fam).stock)
    (e : Direction 3) (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (l : LR) (ordinary : NotShear l) (notReset : l ≠ .resetStart)
    (notLaunch : l ≠ .launch) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p l)) := by
  intro equal
  by_cases even : ∃ j, fam = .q6e j
  · obtain ⟨j, rfl⟩ := even
    obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
    exact q6e_ordinary_ne j i e jm mu p l ordinary notLaunch f equal
  by_cases z : ∃ j, fam = .z10b j
  · obtain ⟨j, rfl⟩ := z
    exact z10_ordinary_ne j t owned e jm mu p l ordinary notReset notLaunch f equal
  exact regular_route_free fam nonF
    (by intro j same; exact even ⟨j, same⟩)
    (by intro j same; exact z ⟨j, same⟩)
    t owned e _ equal (route_ordinary_head jm mu p l ordinary notReset notLaunch f)

/-- This is the actual source shear wrapper; its inner LR remains arbitrary. -/
private theorem route_shear_head (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (l : LR) (k : Nat) (f : Fin 4) :
    HeadIn ["c43-r1-shear[tdm,"]
      (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (.shear l k))) := by
  apply HeadIn.append
  apply HeadIn.of_stemIn
  change StemIn ["c43-r1-shear[tdm,"]
    (Tile.Construction.Family.F0Tdm.shearSpelling (spellTM jm mu p l) k)
  dsimp only [Tile.Construction.Family.F0Tdm.shearSpelling]
  repeat (first | apply StemIn.append | exact StemIn.lit (by simp))

private theorem route_shear_station_head (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (l : LR) (k : Nat) (f : Fin 4) :
    HeadIn Tile.Construction.Passes.Tdm.StationRegistration.StationNamespace.heads
      (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (.shear l k))) :=
  headIn_mono (route_shear_head jm mu p l k f) (by
    intro h hh
    have : h = "c43-r1-shear[tdm," := List.mem_singleton.mp hh
    subst h
    decide)

private theorem q6e_shear_ne (j : Fin 4)
    (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).Index)
    (e : Direction 3) (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (l : LR) (k : Nat) (f : Fin 4) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i e ≠
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (.shear l k))) := by
  intro equal
  obtain ⟨head, member, tail, shape⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_stem j i e
      _ equal
  have all : ∀ h ∈ Tile.Construction.Prefix.EvenSourceLabels.stemsC,
      Sep (String.ofList h) ["c43-r1-shear[tdm,"] := by decide
  exact not_headIn_of_sep (all head member)
    (by rw [← shape]; exact route_shear_head jm mu p l k f)

private theorem nonF_shear_ne (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ j, fam ≠ .f j) (t : PhysicalTile 3 String)
    (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family fam).stock)
    (e : Direction 3) (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (l : LR) (k : Nat) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (.shear l k))) := by
  intro equal
  by_cases even : ∃ j, fam = .q6e j
  · obtain ⟨j, rfl⟩ := even
    obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp owned
    exact q6e_shear_ne j i e jm mu p l k f equal
  by_cases z : ∃ j, fam = .z10b j
  · obtain ⟨j, rfl⟩ := z
    exact Tile.Construction.Passes.Tdm.StationRegistration.StationNamespace.Z10B.installed j
      t owned e _ equal (route_shear_station_head jm mu p l k f)
  exact Tile.Construction.Passes.Tdm.StationRegistration.StationNamespace.regular_free fam nonF
    (by intro j same; exact even ⟨j, same⟩)
    (by intro j same; exact z ⟨j, same⟩)
    t owned e _ equal (route_shear_station_head jm mu p l k f)

/-- Source exclusion at the actual incoming face of an emitted route entry.
The final whole-stock theorem handles reset by the accepted reset inverse. -/
theorem nonF_route_ne (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ j, fam ≠ .f j) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family fam).stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE)
    (notReset : inLabR en ≠ .resetStart) (f : Fin 4) :
    t (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) ≠
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en))) := by
  by_cases ordinary : NotShear (inLabR en)
  · exact nonF_ordinary_ne fam nonF t ht _ jm mu p (inLabR en)
      ordinary notReset (actual_not_launch en hen) f
  cases label : inLabR en with
  | shear l k =>
    simpa only [label] using nonF_shear_ne fam nonF t ht
      (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) jm mu p l k f
  | missing =>
    have impossible : False := by
      simpa only [label, Shallow] using actual_shallow en hen
    exact impossible.elim
  | _ => exact (ordinary (by simp only [label, NotShear])).elim

private theorem seam_shear_label_ne (side : Fin 4) (q : Bool)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (l : LR) (k : Nat) (f : Fin 4) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (.shear l k)) := by
  intro same
  obtain ⟨head, member, hprefix⟩ := Tile.Construction.FrameZero.ProbeTailOwnClass.seam_headIn side q
  have source := stemIn_of_prefix member hprefix
  have incoming := route_shear_head jm mu p l k f
  rw [← same] at incoming
  exact not_headIn_of_stemIn
    (by decide : ∀ h ∈ Tile.Construction.FrameZero.ProbeTailOwnClass.HP5,
        Sep h ["c43-r1-shear[tdm,"])
    source incoming

/-- The P5 output is already physically framed at frame 2 and side j+2.
Every other face remains the exact original framed Z10B fork face. -/
theorem seam_route_ne (j : Fin 4) (q : Bool)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE)
    (notReset : inLabR en ≠ .resetStart) (f : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork j q
        (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) ≠
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en))) := by
  intro face
  by_cases output : Tile.Construction.Travel.TrvStationOrient.rot f en.ind =
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
  · rw [output, Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at face
    have same := Option.some.inj face
    by_cases ordinary : NotShear (inLabR en)
    · change Tile.Construction.Frames.Frozen.label 2
        (Tile.Construction.Labels.SourceSpell.side (Tile.Construction.Race.Race55Source.baseSpell
            (.resetTerminal q)) (j + 2)) =
          Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en)) at same
      exact ordinary_side_ne (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal q))
          (j + 2)
        jm mu p (inLabR en) ordinary (actual_not_launch en hen) 2 f same
    cases label : inLabR en with
    | shear l k =>
      apply seam_shear_label_ne (j + 2) q jm mu p l k f
      simpa only [label] using same
    | missing =>
      have impossible : False := by
        simpa only [label, Shallow] using actual_shallow en hen
      exact impossible
    | _ => exact ordinary (by simp only [label, NotShear])
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j q _ output] at face
    have old : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q ∈
        (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock := by
      change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q ∈
        (Tile.Construction.Frames.Frozen.family j
            Tile.Construction.FrameZero.Z10BStructural.base).stock
      exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base j q
    exact nonF_route_ne (.z10b j) (by intro k h; cases h)
      (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j q) old jm mu p en hen
          notReset f face

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)
open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

/-- Invert the original five F components at the actual receiving face. -/
private theorem f_route_component (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.F0.family j).stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f : Fin 4)
    (face : t (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en)))) :
    ∃ u ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock,
      t = Tile.Construction.Frames.Frozen.tile j u := by
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact (trv_route_apart u hu jm mu p en hen f j face).elim
  · exact (dly_component_route_ne j t ht jm mu p en hen f face).elim
  · change t ∈ (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact (lft_route_apart u hu jm mu p en hen f j face).elim
  · change t ∈ (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨u, hu, rfl⟩
  · change t ∈ (((Tile.Construction.Family.F0Tdn.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact (tdn_route_apart u hu jm mu p en hen f j face).elim

private theorem u0_route_component (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE)
    (notReset : inLabR en ≠ .resetStart) (f : Fin 4)
    (face : t (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en)))) :
    ∃ j u, u ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock ∧
      t = Tile.Construction.Frames.Frozen.tile j u := by
  obtain ⟨fam, owned⟩ :=
    (Tile.Construction.Family.Inventory.mem_stock (I :=
        Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mp ht
  rcases Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_or_F fam with nonF | ⟨j, rfl⟩
  · exact (nonF_route_ne fam
      (by intro j equal; cases equal; exact nonF)
      t owned jm mu p en hen notReset f face).elim
  · obtain ⟨u, hu, equal⟩ := f_route_component j t owned jm mu p en hen f face
    exact ⟨j, u, hu, equal⟩

private theorem u5_route_component (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE)
    (notReset : inLabR en ≠ .resetStart) (f : Fin 4)
    (face : t (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en)))) :
    ∃ j u, u ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock ∧
      t = Tile.Construction.Frames.Frozen.tile j u := by
  rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff t).mp ht with
      ⟨old, _⟩ | ⟨j, q, _, rfl⟩
  · exact u0_route_component t old jm mu p en hen notReset f face
  · exact (seam_route_ne j q jm mu p en hen notReset f face).elim

/-- Ownership is derived from the complete repaired stock.
The fresh-label branch obtains its old face from the original route factory. -/
private theorem star_route_component (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE)
    (notReset : inLabR en ≠ .resetStart) (f : Fin 4)
    (face : t (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en)))) :
    ∃ j u, u ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock ∧
      t = Tile.Construction.Frames.Frozen.tile j u := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff t).mp ht with
      ⟨prior, _⟩ | new
  · exact u5_route_component t prior jm mu p en hen notReset f face
  · exact (N_route_ne t new jm mu p en hen f face).elim

/-- Whole-inventory inverse for an actual original route receiving entry.
Every field of the actual same tile is recovered. -/
theorem star_route (en : EntR) (hen : en ∈ actualE)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) (f : Fin 4)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellTM jm mu p (inLabR en)))) :
    u = Tile.Construction.Frames.Frozen.tile f (rTileM jm mu p en) := by
  by_cases reset : inLabR en = .resetStart
  · exact star_route_reset u hu jm mu p en hen reset f face
  · obtain ⟨j, t, ht, rfl⟩ :=
      star_route_component u hu jm mu p en hen reset f face
    exact component_route t ht jm mu p en hen f j face

end Tile.Construction.Passes.Tdm.RouteRegistration

#check @Tile.Construction.Passes.Tdm.RouteRegistration.star_route
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.route_same
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.component_route
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.star_route

namespace Tile.Construction.Passes.Tdm.RouteRegistration
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Passes.Tdm.Core (Pass)
open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.History
open Tile.Construction.Prefix.Source Tile.Construction.Tower.BirthChain
open Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Select.SeamLifts
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every original TDM route ordinal, including all three terminal
handoffs, preserves its original registered source and full child tile. -/
theorem raw_tdm_route_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (mu p : Bool) (source : r.source=.tdmRoute word j mu p) :
    ∃ after : Occurrence,SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  by_cases more : r.index.val+1<(r.source.moves r.frame.turn).length
  · obtain ⟨after,en,successor,ref,parentEq,none,position,member,tile,stock,face⟩ :=
      raw_serial_receiver T c hc a ha parent r registered word j mu p source more
    have full := star_route en member j mu p r.frame.turn (history.placement c).tile stock face
    exact ⟨after,successor,ref,parentEq,none,Prod.ext position (full.trans tile.symm)⟩
  · have last : r.index.val+1=(r.source.moves r.frame.turn).length := by
      have bound := r.index.isLt
      omega
    by_cases early : j.val<2
    · exact raw_tdm_terminal_next_node T c hc a ha parent r registered word j mu p source last early
    · exact raw_tdm_terminal_delay_node T c hc a ha parent r registered word j mu p source last
        early

/-- Complete original TDM route parent registration. Only the original
raw skeleton, strict earlier Tower parent and actual source are inputs. -/
theorem raw_tdm_route_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (mu p : Bool) (source : r.source=.tdmRoute word j mu p) :
    Admitted raw c (Tile.Construction.Tower.BirthStep.prevOf T c hc) := by
  obtain ⟨after,successor,ref,parentEq,none,node⟩ :=
    raw_tdm_route_node T c hc a ha parent r registered word j mu p source
  have binding := (Tile.Construction.Tower.BirthStep.prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (Tile.Construction.Tower.BirthStep.prevOf T c hc) parent
      (.outgoing after) node.symm
    (Tile.Construction.Select.SeamLifts.outgoing_none_bound after c ref none) trivial ?_ ?_ ?_
  · change after.parent=.birth (history.rank a)
    exact parentEq.trans binding.1
  · rw [registered]
    exact AuthSourceEdge.outgoing r after successor
  · intro d hd
    cases hd

end Tile.Construction.Passes.Tdm.RouteRegistration

#check @Tile.Construction.Passes.Tdm.RouteRegistration.raw_tdm_route_node
#check @Tile.Construction.Passes.Tdm.RouteRegistration.raw_tdm_route_admitted
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.raw_tdm_route_node
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.raw_tdm_route_admitted

#check @Tile.Construction.Passes.Tdm.RouteRegistration.route_ordinary_heads

#check @Tile.Construction.Passes.Tdm.RouteRegistration.regular_route_free
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.regular_route_free

#check @Tile.Construction.Passes.Tdm.RouteRegistration.first_tdm_target
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.first_tdm_target

#check @Tile.Construction.Passes.Tdm.RouteRegistration.first_delay_target
#print axioms Tile.Construction.Passes.Tdm.RouteRegistration.first_delay_target
