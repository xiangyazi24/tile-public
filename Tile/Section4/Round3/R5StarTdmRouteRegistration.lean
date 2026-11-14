/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdmRouteDir
import Tile.Section4.Round3.R5StarLftCopyGrammar
import Tile.Section4.Round3.R5StarOutgoingSource
import Tile.Section4.Round3.R5StarTdmStripWriters
import Tile.Section4.Round3.R5StarTdmTdnParents
import Tile.Section4.Round3.R5StarSelectReturnRegistration
import Tile.Section4.Round3.R5StarOrientationSelectInput
import Tile.Section4.Round3.R5StarTdmStationRegistration
import Tile.Section4.Round3.R5StarDelayTailRegistration

/-! Source-context recovery for original TDM route receivers. The recursive
no-launch domain excludes both the genuine final DELAY launch and a shear
of a launch. It will be produced from actual emitted receiving support;
no whole-stock ownership conclusion is inferred from the parser alone. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarTdmRouteRegistration
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (yp ym)
open Tile.Section4.U4
open TdmStructuralCore (Pass Mode)
open R5Lift1RouteJ (LR)
open R5StarTdmRouteRef (spellTM)
open R5StarTdmSpellInj (phi castP modeStr)
open R5SpellFaithful (NotShear Shallow rsplit_comma)

/-- Recover every source parameter from two original nonlaunch base labels.
The existing phi proof exposes the untouched two-character mode suffix. -/
theorem base_context (j j' : Pass) (mu mu' : Mode) (p p' : Bool)
    (l l' : LR) (hl : NotShear l) (hl' : NotShear l')
    (hn : R5StarLftCopyGrammar.SourceWord.NoLaunch l) (hn' : R5StarLftCopyGrammar.SourceWord.NoLaunch l')
    (equal : (spellTM j mu p l).toList=(spellTM j' mu' p' l').toList) :
    j=j' ∧ mu=mu' ∧ p=p' ∧ l=l' := by
  have nl : l ≠ .launch := by intro h; subst l; exact hn
  have nl' : l' ≠ .launch := by intro h; subst l'; exact hn'
  have mapped := congrArg (List.map phi) equal
  rw [R5StarTdmRouteDir.phi_spellTM j mu p l hl (fun h => (nl h).elim),
    R5StarTdmRouteDir.phi_spellTM j' mu' p' l' hl' (fun h => (nl' h).elim)] at mapped
  obtain ⟨base,mode⟩ := List.append_inj' mapped
    ((R5StarTdmLabelDir.modeStr_len mu).trans (R5StarTdmLabelDir.modeStr_len mu').symm)
  obtain ⟨pass,parity,label⟩ := R5SpellFaithful2.spellT_inj_base
    (castP j) (castP j') p p' l l' hl hl' base
  have passEq : j=j' := by
    apply Fin.ext
    exact congrArg (fun k : TdnStructuralCore.Pass => k.val) pass
  have modeEq : mu=mu' := by
    cases mu <;> cases mu' <;> first | rfl | (simp [modeStr] at mode)
  exact ⟨passEq,modeEq,parity,label⟩

/-- Source contexts remain recoverable through the original single shear.
Recursive no-launch is required on both sides, not just top-level inequality. -/
theorem context (j j' : Pass) (mu mu' : Mode) (p p' : Bool)
    (l l' : LR) (hl : Shallow l) (hl' : Shallow l')
    (hn : R5StarLftCopyGrammar.SourceWord.NoLaunch l) (hn' : R5StarLftCopyGrammar.SourceWord.NoLaunch l')
    (equal : spellTM j mu p l=spellTM j' mu' p' l') :
    j=j' ∧ mu=mu' ∧ p=p' ∧ l=l' := by
  have eqList := congrArg String.toList equal
  have heads := R5StarTdmRouteDir.codeTM_eq hl hl' eqList
  rcases l with
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨a,i⟩ | _ <;>
  rcases l' with
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨b,k⟩ | _
  all_goals first
    | exact absurd hl id
    | exact absurd hl' id
    | exact hn.elim
    | exact hn'.elim
    | (dsimp only [R5SpellFaithful2.codeT] at heads; omega)
    | exact base_context j j' mu mu' p p' _ _ trivial trivial hn hn' eqList
    | (
        rw [R5StarTdmRouteDir.shearTM_toList,R5StarTdmRouteDir.shearTM_toList] at eqList
        have inner := (List.append_cancel_left_eq _ _ _).mp eqList
        obtain ⟨body,rfl⟩ := rsplit_comma i k inner
        obtain ⟨rfl,rfl,rfl,rfl⟩ := base_context j j' mu mu' p p' a b hl hl' hn hn' body
        exact ⟨rfl,rfl,rfl,rfl⟩)

/-- Actual emitted blocks, excluding the prospective next-pass LU. -/
def actualE : List R5TdnRouteJ.EntR :=
  R5TdnRouteJ.eT ++ R5TdnRouteJ.eLo true ++ R5TdnRouteJ.eLo false ++
    R5TdnRouteJ.eW ++ R5TdnRouteJ.eH

namespace ActualInput
open R5Lift1RouteJ (MoveR setFaceR)
open R5TdnRouteJ (shiftedT crossedGlueT bridgeTileT bridgeMovesT beforeBridgeT
  afterBridgeT shearGoT shearMovesT)
open R5StarLftCopyGrammar.RouteDomain (GoodLabel TileGood YNoLaunch AllGood RawGood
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
      R5StarLftCopyGrammar.RouteDomain.crossed_ne_launch oldPrev hraw true
    have hdown : crossedGlueT oldPrev false ≠ .launch :=
      R5StarLftCopyGrammar.RouteDomain.crossed_ne_launch oldPrev hraw false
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

private theorem annotated_tile (pr : R5OutBtermLiftJ.Pt) (xs : List MoveR)
    (en : R5TdnRouteJ.EntR) (hen : en ∈ R5TdnRouteJ.annotateR pr xs) :
    ∃ m ∈ xs, en.t=m.2 := by
  induction xs generalizing pr with
  | nil => cases hen
  | cons m rest ih =>
    simp only [R5TdnRouteJ.annotateR,List.mem_cons] at hen
    rcases hen with rfl | hen
    · exact ⟨m,List.mem_cons_self,rfl⟩
    · obtain ⟨n,hn,equal⟩ := ih _ hen
      exact ⟨n,List.mem_cons_of_mem _ hn,equal⟩

/-- Original raw-block certificates and structural shear induction exclude
sheared launch on every emitted route tile face, without a new decision table. -/
theorem tile_good (en : R5TdnRouteJ.EntR) (hen : en ∈ actualE) : TileGood en.t := by
  simp only [actualE,List.mem_append] at hen
  rcases hen with (((hen | hen) | hen) | hen) | hen
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ R5StarLftCopyGrammar.RouteDomain.rawT_good m hm
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ (R5StarLftCopyGrammar.RouteDomain.rawLo_good true) m hm
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ (R5StarLftCopyGrammar.RouteDomain.rawLo_good false) m hm
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact (R5StarLftCopyGrammar.RouteDomain.rawW_good m hm).2
  · obtain ⟨m,hm,equal⟩ := annotated_tile _ _ en hen
    rw [equal]
    exact moves_good _ R5StarLftCopyGrammar.RouteDomain.rawH_good m hm
end ActualInput

/-- Both recursive parser-domain restrictions come from the actual receiver,
including bridges; the reference stock's extra LU is not emitted. -/
theorem actual_receiving_domain (en : R5TdnRouteJ.EntR) (hen : en ∈ actualE) :
    Shallow (R5TdnRouteJ.inLabR en) ∧
      R5StarLftCopyGrammar.SourceWord.NoLaunch (R5TdnRouteJ.inLabR en) := by
  have all : en ∈ R5TdnRouteJ.allE := List.mem_append_left [R5TdnRouteJ.luE] hen
  have shallow := R5StarTdnRouteOrient.inLab_shallow en all
  refine ⟨shallow,R5StarLftCopyGrammar.SourceWord.noLaunch_of_shallow _ shallow ?_ ?_⟩
  · have labels := R5TdnRouteJ.nodup_all
    have decomposition : R5TdnRouteJ.allE=actualE ++ [R5TdnRouteJ.luE] := rfl
    have lu : R5TdnRouteJ.inLabR R5TdnRouteJ.luE=LR.launch := rfl
    rw [decomposition,List.map_append,List.map_cons,List.map_nil,lu] at labels
    exact (List.nodup_append.mp labels).2.2 _ (List.mem_map_of_mem hen) _ (by simp)
  · intro n equal
    have good := ActualInput.tile_good en hen en.ind _
      (R5TdnRouteJ.inFaceR en (R5TdnRouteJ.faces_all en all).1)
    rw [equal] at good
    exact good rfl

/-- The source constructor calls precisely the already checked TDM spelling. -/
theorem source_spell (j : Pass) (mu p : Bool) :
    R5StarOutgoingSource.tdmRouteSpell j mu p=spellTM j mu p := by
  funext l
  induction l with
  | shear l k ih =>
    simp only [R5StarOutgoingSource.tdmRouteSpell,spellTM,ih]
  | _ => rfl

/-- Full emitted route tiles retain their original source entry. The
prospective LU in the reference route is absent from this statement. -/
theorem body_entry {L : Type} [DecidableEq L]
    (M : PhysicalTile 3 LR → PhysicalTile 3 L) (n : Nat)
    (move : PhysicalMove 3 L) (member : move ∈ R5TdnRouteJ.routeBody M n) :
    ∃ en ∈ actualE,move.2=M en.t := by
  have tail : ∀ x ∈ R5TdnRouteJ.eT,x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have lo : ∀ b,∀ x ∈ R5TdnRouteJ.eLo b,x ∈ actualE := by
    intro b x hx
    cases b <;> simp only [actualE,List.mem_append]
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
  have west : ∀ x ∈ R5TdnRouteJ.eW,x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]; exact Or.inl (Or.inr hx)
  have head : ∀ x ∈ R5TdnRouteJ.eH,x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]; exact Or.inr hx
  simp only [R5TdnRouteJ.routeBody,R5TdnRouteJ.segG,List.mem_append,
    List.mem_map,List.mem_flatMap] at member
  rcases member with ⟨en,hen,rfl⟩ | ⟨i,hi,⟨en,hen,rfl⟩⟩ | ⟨en,hen,rfl⟩
  · exact ⟨en,tail en hen,rfl⟩
  · refine ⟨en,?_,rfl⟩
    rcases hen with lower | we
    · exact lo _ en lower
    · exact west en we
  · exact ⟨en,head en hen,rfl⟩

/-- Every original TDM-route source move has an internally authenticated
nonlaunch receiver domain and the complete unchanged rendered source tile. -/
theorem source_entry (word : R5StarOutgoingSource.WordVersion) (j : Pass) (mu p : Bool)
    (f : Fin 4) (move : R5StarOutgoingSource.StringMove)
    (member : move ∈ (R5StarOutgoingSource.SourcePiece.tdmRoute word j mu p).moves f) :
    ∃ en ∈ actualE,
      move.2=FrozenFrames.tile f (R5StarTdmRouteRef.rTileM j mu p en) ∧
      Shallow (R5TdnRouteJ.inLabR en) ∧
      R5StarLftCopyGrammar.SourceWord.NoLaunch (R5TdnRouteJ.inLabR en) := by
  simp only [R5StarOutgoingSource.SourcePiece.moves,List.mem_map] at member
  obtain ⟨m,hm,rfl⟩ := member
  obtain ⟨en,hen,tile⟩ := body_entry _ _ m hm
  refine ⟨en,hen,?_,actual_receiving_domain en hen⟩
  change R5StarOutgoingSource.plainTile f m.2=_
  rw [tile,R5StarOutgoingSource.plainTile_eq,source_spell]
  rfl

/-- Rendering changes tile payloads only; segment order and all positions
are the original symbolic routeBody, including arbitrary station count. -/
theorem body_map {L K : Type} [DecidableEq L] [DecidableEq K]
    (M : PhysicalTile 3 LR → PhysicalTile 3 L)
    (F : PhysicalTile 3 L → PhysicalTile 3 K) (n : Nat) :
    (R5TdnRouteJ.routeBody M n).map (fun m => (m.1,F m.2))=
      R5TdnRouteJ.routeBody (fun t => F (M t)) n := by
  simp only [R5TdnRouteJ.routeBody,R5TdnRouteJ.segG,List.map_append,
    List.map_flatMap,List.map_map]
  rfl

theorem source_moves (word : R5StarOutgoingSource.WordVersion) (j : Pass) (mu p : Bool)
    (f : Fin 4) :
    (R5StarOutgoingSource.SourcePiece.tdmRoute word j mu p).moves f=
      R5TdnRouteJ.routeBody
        (fun t => FrozenFrames.tile f (R5Lift1J.relabel (spellTM j mu p) t))
        word.bits.length := by
  simp only [R5StarOutgoingSource.SourcePiece.moves,R5StarOutgoingSource.plainTile_eq,
    source_spell]
  exact body_map _ _ _

open R5StarOutgoingSource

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

/-- An original nonterminal route occurrence has a source successor at
its actual next index, with precisely its original word/frame/choice. -/
theorem serial_target (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p) (ref : EntryRef)
    (more : r.index.val+1 < (r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence,SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.frame=r.frame ∧ after.predecessorLocal=r.localMove.1 ∧
      after.localMove=(r.source.moves r.frame.turn)[r.index.val+1] := by
  let after : Occurrence := ⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,
    ⟨r.index.val+1,more⟩,none,by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  refine ⟨after,SourceGraph.serial r after rfl rfl rfl ?_,rfl,rfl,rfl,rfl,?_,rfl⟩
  · unfold ChoiceStep
    rw [route_choice_none word j mu p r source]
    exact Or.inl rfl
  · change (if h : r.index.val+1=0 then r.source.producer else
        ((r.source.moves r.frame.turn)[r.index.val+1-1]'(by omega)).1)=_
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    rfl

/-- The actual route endpoint is the original head gate, not the LU
appended by the reference route. This equality keeps the entire tile. -/
theorem source_gate (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.localMove=(Tile.Checker.TreeStock.pos (-1) 18 (-7),
      FrozenFrames.tile r.frame.turn
        (TdmStructuralRouteShear.shearedRoleTile j mu p
          (.base (.head R5NativeKeyData.gateIdx)))) := by
  obtain ⟨en,headLast,cell,tile⟩ := R5TdnRouteJ.gate_ent
  have endpoint : (r.source.moves r.frame.turn).getLast?=some
      (Tile.Checker.TreeStock.pos (-1) 18 (-7),
        FrozenFrames.tile r.frame.turn
          (TdmStructuralRouteShear.shearedRoleTile j mu p
            (.base (.head R5NativeKeyData.gateIdx)))) := by
    rw [source,source_moves]
    simp only [R5TdnRouteJ.routeBody,List.getLast?_append,List.getLast?_map,headLast,
      Option.map_some,Option.orElse_some]
    apply congrArg some
    simp only [R5TdnRouteJ.mvS,cell,tile,R5TdnRouteJ.sh32,Int.mul_zero]
    apply Prod.ext
    · rfl
    · rw [R5StarTdmRouteRef.roleTileL_spellM]
  rw [List.getLast?_eq_getElem?,show (r.source.moves r.frame.turn).length-1=r.index.val by omega,
    List.getElem?_eq_getElem r.index.isLt] at endpoint
  exact Option.some.inj endpoint

/-- The existing reference route supplies geometry and masks only; its
receiver law is not used as a claim about the installed whole inventory. -/
theorem reference_good (n : Nat) (positive : 1≤n) :
    R5OutBtermLiftJ.GoodRoute R5TdnRouteJ.routeSys (R5TdnRouteJ.BR n)
      (R5OutBtermLiftJ.P ((31,1,0)+R5TdnRouteJ.sh32 ((n : Int)-1)))
      (R5TdnRouteJ.routeM (R5Lift1J.relabel (R5TdnRouteJ.tagR 0 false)) n) := by
  apply R5TdnRouteJ.good_routeM
  · intro en hen next hnext different face
    exact R5TdnRouteJ.recvR_next 0 false en next hnext face
  · intro en hen e different blank
    exact R5TdnRouteJ.recvR_blank _ _ (by simp only [R5Lift1J.relabel,blank,Option.map_none])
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
    (good : R5OutBtermLiftJ.GoodRoute S B pred xs)
    (i : Nat) (a b : PhysicalMove 3 L)
    (current : xs[i]?=some a) (next : xs[i+1]?=some b) :
    R5OutBtermLiftJ.GoodStep S B (previous pred xs i) a b := by
  induction xs generalizing pred i with
  | nil => simp at current
  | cons first rest ih =>
    cases rest with
    | nil =>
      have bound := (List.getElem?_eq_some_iff.mp next).1
      simp only [List.length_cons,List.length_nil] at bound
      omega
    | cons second rest =>
      change R5OutBtermLiftJ.GoodStep S B pred first second ∧
        R5OutBtermLiftJ.GoodRoute S B first.1 (second::rest) at good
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
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingPassWriters R5StarOutgoingStationChain

/-- The literal original guide ordinal already used by the checked DELAY
source has the same point in the shared original FAN guide path. -/
private theorem station_guide_position (word : WordVersion) (j : Pass) (mu p : Bool)
    (column : Fin word.bits.length) (f : Fin 4) :
    ∃ i : Fin ((SourcePiece.tdmStation word j mu p column).moves f).length,
      (((SourcePiece.tdmStation word j mu p column).moves f).get i).1=
        Position.translate (columnOrigin word.bits.length column.val)
          (Tile.Checker.TreeStock.pos 31 8 6) := by
  let i : Fin 63 := ⟨40,by decide⟩
  have point : FanStructuralGuide.thisPoint i=(31,8,6) := by decide +kernel
  let tile := GlueLift.liftTile (TdmStructuralPassFamily.Guide.relabel (j,mu,p))
    (TdmStructuralGuideFamily.baseTile i)
  have native : (Tile.Checker.TreeStock.pos 31 8 6,tile) ∈
      R5StarOutgoingSource.tdmStation j mu p (word.bits[column.val]'column.isLt) := by
    unfold R5StarOutgoingSource.tdmStation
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
    (R5StarTdmStripWriters.tdmFamily (code:=code) (hcode:=hcode) (hseed:=hseed) word j mu p)
    a ha r registered (by rw [source]; trivial)
    (fun r' same entry => by simp only [R5StarAdm0.SourceMaterial.IsEntry,same,source] at entry)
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
  have placed := R5StarOutgoingPassWriters.writer_position w (.tdmStation word j mu p column)
    r.frame index ws wf wi
  rw [eq] at placed
  have node := (T.1 b (lt_trans hb ha)).node_eq
  rw [hw] at node
  have earlier : (history.placement b).position=w.position := (congrArg Prod.fst node).symm
  exact R5StarSelectReturnRegistration.not_earlier_cell c b (by omega)
    (earlier.trans (placed.trans position))

/-- Adjacent original bonds and source position uniqueness propagate the
assigned input from the source head. No inventory receiver law is assumed. -/
theorem chain_inputs (R : String → Direction 3 → Prop)
    (functional : R5StarFOrientCore.Functional R)
    (xs : List G10PaintChain.SMove) (pred : Position 3)
    (unique : (pred::xs.map Prod.fst).Nodup) (chain : G10PaintChain.BondChain xs)
    (support : ∀ m ∈ xs,∃ d,R5StarFOrientCore.OrientedBy R m.2 d)
    (base : ∀ m,xs.head?=some m → ∀ d,R5StarFOrientCore.OrientedBy R m.2 d → nbr m.1 d=pred)
    (i : Nat) (a : G10PaintChain.SMove) (current : xs[i]?=some a)
    (d : Direction 3) (orientation : R5StarFOrientCore.OrientedBy R a.2 d) :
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
          (GluePhysics.bond_pos_iff R5Platform.glue _ _).mp positive
        have nextBase : ∀ m,(second::rest).head?=some m → ∀ e,
            R5StarFOrientCore.OrientedBy R m.2 e → nbr m.1 e=first.1 := by
          intro m hm e he
          simp only [List.head?_cons,Option.some.injEq] at hm
          subst m
          have backward := R5StarFOrientCore.pair functional oriented he out label face face' off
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
    (R5OutBtermLiftJ.P (R5TdnRouteJ.predR n)::
      (R5TdnRouteJ.routeBody (GlueLift.liftTile (spellTM j mu p)) n).map Prod.fst).Nodup := by
  let M : PhysicalTile 3 LR → PhysicalTile 3 String := GlueLift.liftTile (spellTM j mu p)
  have unique : ((R5TdnRouteJ.routeM M n).map Prod.fst).Nodup := by
    rw [R5TdnRouteJ.routeM_fst]
    exact (R5TdnRouteJ.cellsR_nodup n positive).map R5OutBtermLiftJ.P_injective
  have off : R5OutBtermLiftJ.P (R5TdnRouteJ.predR n) ∉
      (R5TdnRouteJ.routeM M n).map Prod.fst := by
    rw [R5TdnRouteJ.routeM_fst]
    intro member
    obtain ⟨c,hc,equal⟩ := List.mem_map.mp member
    exact ((R5TdnRouteJ.cellsR_off n positive c hc).2)
      (R5OutBtermLiftJ.P_injective equal)
  have all : (R5OutBtermLiftJ.P (R5TdnRouteJ.predR n)::
      (R5TdnRouteJ.routeM M n).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨off,unique⟩
  rw [R5TdnRouteJ.routeM_split,List.map_append] at all
  change ((R5OutBtermLiftJ.P (R5TdnRouteJ.predR n)::
    (R5TdnRouteJ.routeBody M n).map Prod.fst)++_).Nodup at all
  exact (List.nodup_append.mp all).1

/-- Every original route input, including ordinal zero, points to its
actual source predecessor. The reset head is the induction base; original
positive bonds and non-repeating positions exclude reverse propagation. -/
theorem body_inputs (j : Pass) (mu p : Bool) (n : Nat) (positive : 1≤n)
    (i : Nat) (move : G10PaintChain.SMove)
    (current : (R5TdnRouteJ.routeBody (GlueLift.liftTile (spellTM j mu p)) n)[i]?=some move)
    (d : Direction 3) (orientation : R5StarFOrientCore.OrientedBy
      R5StarTdmRouteRef.RecvTMR move.2 d) :
    nbr move.1 d=previous (R5OutBtermLiftJ.P (R5TdnRouteJ.predR n))
      (R5TdnRouteJ.routeBody (GlueLift.liftTile (spellTM j mu p)) n) i := by
  apply chain_inputs R5StarTdmRouteRef.RecvTMR R5StarTdmRouteDir.recvTMR_functional
    _ _ (body_unique j mu p n positive) _ _ _ i move current d orientation
  · rw [←source_spell]
    exact R5StarTdmTdnParents.tdm_route_chain j mu p n positive
  · intro m hm
    obtain ⟨en,hen,tile⟩ := body_entry _ _ m hm
    refine ⟨en.ind,?_⟩
    rw [tile]
    exact R5StarTdmRouteRef.route_oriented j mu p en (List.mem_append_left [R5TdnRouteJ.luE] hen)
  · intro m head input oriented
    rw [R5StarTdmTdnParents.routeBody_head] at head
    have eq := Option.some.inj head
    subst m
    have face : GlueLift.liftTile (spellTM j mu p) (R5TdnRouteJ.headE R5TdnRouteJ.eT).t
        ym=some (spellTM j mu p .resetStart) := rfl
    have known : R5StarTdmRouteRef.RecvTMR (spellTM j mu p .resetStart) ym := by
      refine ⟨j,mu,p,R5TdnRouteJ.headE R5TdnRouteJ.eT,
        R5TdnRouteJ.headE_mem R5TdnRouteJ.sub_allE.1,rfl,rfl⟩
    have inputEq : input=ym := by
      by_contra different
      have other := oriented.2 ym _ face (Ne.symm different)
      exact Direction.opposite_ne_self ym
        (R5StarTdmRouteDir.recvTMR_functional _ _ _ other known)
    rw [inputEq,R5OutBtermLiftJ.nbr_P,R5OutBtermLiftJ.mv_add]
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
    ∃ en ∈ actualE,r.tile=FrozenFrames.tile r.frame.turn (R5StarTdmRouteRef.rTileM j mu p en) ∧
      r.inputFace=r.frame.direction en.ind ∧
      nbr r.position (r.frame.direction en.ind)=r.predecessorPosition := by
  let xs := R5TdnRouteJ.routeBody (GlueLift.liftTile (spellTM j mu p)) word.bits.length
  have positive : 1≤word.bits.length := by
    have h := r.nonemptyWord
    rw [source] at h
    exact List.length_pos_of_ne_nil h
  have moves : r.source.moves r.frame.turn=xs.map
      (fun m => (m.1,FrozenFrames.tile r.frame.turn m.2)) := by
    rw [source]
    simp only [SourcePiece.moves,plainTile_eq,source_spell]
    rfl
  have length : (r.source.moves r.frame.turn).length=xs.length := by rw [moves,List.length_map]
  have bound : r.index.val<xs.length := lt_of_lt_of_eq r.index.isLt length
  let m := xs[r.index.val]'bound
  have lookup (k : Nat) (hk : k<(r.source.moves r.frame.turn).length) :
      (r.source.moves r.frame.turn)[k]'hk=
        ((xs[k]'(lt_of_lt_of_eq hk length)).1,
          FrozenFrames.tile r.frame.turn (xs[k]'(lt_of_lt_of_eq hk length)).2) := by
    have same := congrArg (fun ys : List StringMove => ys[k]?) moves
    simp only [List.getElem?_map,List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (lt_of_lt_of_eq hk length),Option.map_some,Option.some.injEq] at same
    exact same
  have move : r.localMove=(m.1,FrozenFrames.tile r.frame.turn m.2) := lookup _ _
  obtain ⟨en,hen,tile⟩ := body_entry (GlueLift.liftTile (spellTM j mu p)) word.bits.length m
    (List.getElem_mem bound)
  have pred : r.predecessorLocal=previous (R5OutBtermLiftJ.P (R5TdnRouteJ.predR word.bits.length))
      xs r.index.val := by
    unfold Occurrence.predecessorLocal
    split
    next zero =>
      rw [zero]
      rw [source,SourcePiece.producer]
      simp only [previous]
      rw [R5StarFupLinks.columnOrigin_eq (by omega)]
      have cast : ((word.bits.length-1 : Nat) : Int)=(word.bits.length : Int)-1 := by omega
      funext axis
      fin_cases axis <;>
        simp [R5TdnRouteJ.predR,R5TdnRouteJ.sh32,R5OutBtermLiftJ.P,
          Position.translate_apply,Tile.Checker.TreeStock.pos,cast] <;> ring
    next nonzero =>
      rw [lookup (r.index.val-1) (by omega)]
      rw [previous_nonzero _ _ _ nonzero (by omega)]
  have oriented : R5StarFOrientCore.OrientedBy R5StarTdmRouteRef.RecvTMR m.2 en.ind := by
    rw [tile]
    exact R5StarTdmRouteRef.route_oriented j mu p en (List.mem_append_left [R5TdnRouteJ.luE] hen)
  have aligned : nbr r.localMove.1 en.ind=r.predecessorLocal := by
    rw [move,pred]
    exact body_inputs j mu p word.bits.length positive r.index.val m
      (List.getElem?_eq_getElem bound) en.ind oriented
  refine ⟨en,hen,?_,?_,?_⟩
  · change r.localMove.2=_
    rw [move,tile]
    rfl
  · change r.frame.direction (PassDriverSelect.routeDirection r.localMove.1 r.predecessorLocal)=_
    rw [R5StarOrientationSelectInput.routeDirection_eq_of_nbr _ _ _ aligned]
  · change nbr (r.frame.place r.localMove.1) (OwnedFrame.turnJ r.frame.turn en.ind)=
      r.frame.place r.predecessorLocal
    rw [R5StarKeyedReturnContact.place_nbr,aligned]

/-- On a non-input source face, an empty reference fibre really means
blank: the original face grammar supplies a reference receiver otherwise. -/
theorem reference_blank (en : R5TdnRouteJ.EntR) (member : en ∈ R5TdnRouteJ.allE)
    (d : Direction 3) (off : d ≠ en.ind)
    (empty : incomingTiles R5TdnRouteJ.routeSys
      (R5Lift1J.relabel (R5TdnRouteJ.tagR 0 false) en.t) d=∅) : en.t d=none := by
  rcases (R5TdnRouteJ.faces_all en member).2 d with blank | input | ⟨next,hn,dir,face⟩
  · exact blank
  · exact (off input).elim
  · have nonempty := R5TdnRouteJ.recvR_next 0 false en next hn (by rw [←dir]; exact face)
    rw [←dir] at nonempty
    rw [empty] at nonempty
    exact (Finset.empty_ne_singleton _ nonempty).elim

/-- The existing checked reference step yields the actual source's face
mask once its input is aligned. This transports geometry only, and makes
no receiver-law assertion about the installed whole-star inventory. -/
theorem reference_step_mask (en : R5TdnRouteJ.EntR) (member : en ∈ R5TdnRouteJ.allE)
    (point pred : Position 3) (next : PhysicalMove 3 R5TdnRouteJ.GR)
    (B : Finset (Position 3))
    (input : nbr point en.ind=pred)
    (step : R5OutBtermLiftJ.GoodStep R5TdnRouteJ.routeSys B pred
      (point,R5Lift1J.relabel (R5TdnRouteJ.tagR 0 false) en.t) next) :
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
    (R5TdnRouteJ.routeBody id n).map (view M)=R5TdnRouteJ.routeBody M n :=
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
    (current : (R5TdnRouteJ.routeBody id n)[i]?=some old)
    (successor : (R5TdnRouteJ.routeBody id n)[i+1]?=some next) :
    ∃ out,nbr old.1 out=next.1 ∧ ∀ d,d ≠ out →
      nbr old.1 d=previous (R5OutBtermLiftJ.P (R5TdnRouteJ.predR n))
        (R5TdnRouteJ.routeBody id n) i ∨
      nbr old.1 d ∈ R5TdnRouteJ.BR n ∨ old.2 d=none := by
  let tag := R5Lift1J.relabel (R5TdnRouteJ.tagR 0 false)
  let spell : PhysicalTile 3 LR → PhysicalTile 3 String := GlueLift.liftTile (spellTM j mu p)
  let pred := R5OutBtermLiftJ.P (R5TdnRouteJ.predR n)
  have oldBound := (List.getElem?_eq_some_iff.mp current).1
  have nextBound := (List.getElem?_eq_some_iff.mp successor).1
  have refCurrent : (R5TdnRouteJ.routeM tag n)[i]?=some (view tag old) := by
    rw [R5TdnRouteJ.routeM_split,←body_view]
    rw [List.getElem?_append_left (by simpa only [List.length_map] using oldBound)]
    simp only [List.getElem?_map,current,Option.map_some]
  have refNext : (R5TdnRouteJ.routeM tag n)[i+1]?=some (view tag next) := by
    rw [R5TdnRouteJ.routeM_split,←body_view]
    rw [List.getElem?_append_left (by simpa only [List.length_map] using nextBound)]
    simp only [List.getElem?_map,successor,Option.map_some]
  have checked := good_at R5TdnRouteJ.routeSys (R5TdnRouteJ.BR n) pred
    (R5TdnRouteJ.routeM tag n) (reference_good n positive) i _ _ refCurrent refNext
  have refLength : i≤(R5TdnRouteJ.routeBody tag n).length := by
    rw [←body_view,List.length_map]
    omega
  rw [R5TdnRouteJ.routeM_split,previous_append _ _ _ _ refLength,
    ←body_view,previous_view] at checked
  obtain ⟨en,hen,tile⟩ := body_entry id n old (List.mem_of_getElem? current)
  have spelled : (R5TdnRouteJ.routeBody spell n)[i]?=some (view spell old) := by
    rw [←body_view]
    simp only [List.getElem?_map,current,Option.map_some]
  have orient : R5StarFOrientCore.OrientedBy R5StarTdmRouteRef.RecvTMR
      (view spell old).2 en.ind := by
    change R5StarFOrientCore.OrientedBy _ (spell old.2) en.ind
    rw [tile]
    exact R5StarTdmRouteRef.route_oriented j mu p en (List.mem_append_left [R5TdnRouteJ.luE] hen)
  have aligned := body_inputs j mu p n positive i (view spell old) spelled en.ind orient
  rw [←body_view,previous_view] at aligned
  change nbr old.1 en.ind=previous pred (R5TdnRouteJ.routeBody id n) i at aligned
  change R5OutBtermLiftJ.GoodStep _ _ _ (old.1,tag old.2) (view tag next) at checked
  rw [tile] at checked
  obtain ⟨out,edge,mask⟩ := reference_step_mask en (List.mem_append_left [R5TdnRouteJ.luE] hen)
    old.1 _ (view tag next) _ aligned checked
  refine ⟨out,edge,?_⟩
  intro d off
  rcases mask d off with input | blocked | blank
  · exact Or.inl input
  · exact Or.inr (Or.inl blocked)
  · exact Or.inr (Or.inr (by rw [tile]; exact blank))

private theorem station_parent_spell (j : Pass) (mu p b : Bool) :
    R5StarTdmStationParents.tdmSpell j mu p b=R5StarTdmStationRef.spellM j mu p b := by
  funext l
  induction l with
  | shear l k ih =>
    simp only [R5StarTdmStationParents.tdmSpell,R5StarTdmStationRef.spellM,ih]
  | _ => rfl

private theorem station_head (j : Pass) (mu p b : Bool) :
    ∃ en ∈ R5TdnStructJ.entsN p b,
      (R5StarOutgoingSource.tdmStation j mu p b).head?=some
        (Tile.Checker.TreeStock.pos (-1) 1 1,R5StarTdmStationRef.strTileM j mu p b en) ∧
      en.ind=Tile.Checker.TreeStock.zm ∧
      R5StarTdmStationRef.strTileM j mu p b en Tile.Checker.TreeStock.zm=
        some (TdmStructuralNorth.lo j mu p 3) := by
  obtain ⟨en,head,cell,tile⟩ := (R5TdnStructJ.allShapesN p b).head
  refine ⟨en,List.mem_of_head? head,?_,?_,?_⟩
  · rw [R5StarTdmStationParents.actual_tdmStation_eq,station_parent_spell,
      ←R5TdnStructJ.entsN_map]
    simp only [List.map_map,List.head?_map]
    rw [head]
    simp only [Option.map_some,Function.comp_apply,R5Lift1J.relabelMove,cell]
    rfl
  · cases native : R5TdnStructJ.stationN p b with
    | nil => simp [R5TdnStructJ.entsN,native,R5Lift1J.annotate] at head
    | cons m rest =>
      simp only [R5TdnStructJ.entsN,native,R5Lift1J.annotate,List.head?_cons,
        Option.some.injEq] at head
      subst en
      change R5Lift1J.dirTo (R5Lift1J.P3 m.1) R5Lift1J.parentC=Tile.Checker.TreeStock.zm
      change R5Lift1J.P3 m.1=(-1,1,1) at cell
      rw [cell]
      rfl
  · simp only [R5StarTdmStationRef.strTileM,tile]
    rfl

attribute [local irreducible] SourcePiece.moves

/-- Construct the genuine first station occurrence from its original
word and full source tile, with the requested identity and arbitrary frame. -/
theorem first_tdm_target (word : WordVersion) (j : Pass) (mu p : Bool)
    (f : NativeFrame) (ref parent : EntryRef) (positive : 0<word.bits.length) :
    ∃ (after : Occurrence) (en : R5Lift1J.Ent),
      after.source=.tdmStation word j mu p ⟨0,positive⟩ ∧
      en ∈ R5TdnStructJ.entsN p (word.bits[0]'positive) ∧
      after.ref=ref ∧ after.parent=parent ∧ after.choice=none ∧ after.index.val=0 ∧
      after.frame=f ∧ after.localMove=(Tile.Checker.TreeStock.pos (-1) 1 1,
        FrozenFrames.tile f.turn (R5StarTdmStationRef.strTileM j mu p (word.bits[0]'positive) en)) ∧
      after.predecessorLocal=Tile.Checker.TreeStock.pos (-1) 1 0 ∧ en.ind=Tile.Checker.TreeStock.zm ∧
      R5StarTdmStationRef.strTileM j mu p (word.bits[0]'positive) en Tile.Checker.TreeStock.zm=
        some (TdmStructuralNorth.lo j mu p 3) := by
  let column : Fin word.bits.length := ⟨0,positive⟩
  let piece := SourcePiece.tdmStation word j mu p column
  obtain ⟨en,member,native,input,face⟩ := station_head j mu p (word.bits[0]'positive)
  have origin : columnOrigin word.bits.length 0=Tile.Checker.TreeStock.pos 0 0 0 :=
    R5StarFupLinks.columnOrigin_eq positive
  have head : (piece.moves f.turn).head?=some
      (Tile.Checker.TreeStock.pos (-1) 1 1,
        FrozenFrames.tile f.turn (R5StarTdmStationRef.strTileM j mu p (word.bits[0]'positive) en)) := by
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
      FrozenFrames.tile f.turn (R5StarTdmStationRef.strTileM j mu p (word.bits[0]'positive) en)) := by
    change (piece.moves f.turn)[0]'length=_
    rw [List.head?_eq_getElem?] at head
    exact Option.some.inj ((List.getElem?_eq_getElem length).symm.trans head)
  refine ⟨after,en,rfl,member,rfl,rfl,rfl,rfl,rfl,move,?_,input,face⟩
  change piece.producer=_
  change Position.translate (columnOrigin word.bits.length 0) (Tile.Checker.TreeStock.pos (-1) 1 0)=_
  rw [origin]
  funext axis;fin_cases axis <;> rfl

/-- Exactly the original fixed head gate's two faces. The source label
parameters remain outside this literal source-geometry equality. -/
private theorem gate_local :
    R5TdnRouteJ.roleTileL (.base (.head R5NativeKeyData.gateIdx))=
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
  have native := FrozenFrames.tile_injective r.frame.turn (tile.symm.trans gate)
  rw [←R5StarTdmRouteRef.roleTileL_spellM] at native
  have face : (R5TdnRouteJ.roleTileL (.base (.head R5NativeKeyData.gateIdx)) en.ind).map
      (spellTM j mu p)=some (spellTM j mu p (R5TdnRouteJ.inLabR en)) := by
    change R5Lift1J.relabel (spellTM j mu p)
      (R5TdnRouteJ.roleTileL (.base (.head R5NativeKeyData.gateIdx))) en.ind=_
    rw [←native]
    change (en.t en.ind).map (spellTM j mu p)=_
    rw [R5TdnRouteJ.inFaceR en (R5TdnRouteJ.faces_all en
      (List.mem_append_left [R5TdnRouteJ.luE] hen)).1]
    rfl
  have direction : en.ind=Tile.Checker.TreeStock.zm := by
    rw [gate_local] at face
    dsimp only at face
    split_ifs at face with back forward
    · exact back
    · simp only [Option.map_some,Option.some.injEq] at face
      have label := R5StarTdmRouteDir.spellTM_inj j j mu mu p p LR.launch
        (R5TdnRouteJ.inLabR en) (by trivial) (actual_receiving_domain en hen).1 face
      have nonlaunch := (actual_receiving_domain en hen).2
      rw [←label] at nonlaunch
      exact nonlaunch.elim
    · cases face
  have fixed : r.frame.direction Tile.Checker.TreeStock.zm=Tile.Checker.TreeStock.zm := by
    change OwnedFrame.turnJ r.frame.turn Tile.Checker.TreeStock.zm=_
    generalize r.frame.turn=f
    fin_cases f <;> rfl
  rw [direction,fixed] at input neighbor
  exact ⟨input,neighbor⟩

private theorem frame_zm_symm (f : Fin 4) :
    (FrameAction.dirPerm (QT.rhoPow f.val)).symm Tile.Checker.TreeStock.zm=Tile.Checker.TreeStock.zm := by
  fin_cases f <;> rfl
private theorem frame_zp_symm (f : Fin 4) :
    (FrameAction.dirPerm (QT.rhoPow f.val)).symm Tile.Checker.TreeStock.zp=Tile.Checker.TreeStock.zp := by
  fin_cases f <;> rfl

private theorem gate_rendered (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.tile=FrozenFrames.tile r.frame.turn (R5Lift1J.relabel (spellTM j mu p)
      (R5TdnRouteJ.roleTileL (.base (.head R5NativeKeyData.gateIdx)))) := by
  change r.localMove.2=_
  rw [source_gate word j mu p r source last,R5StarTdmRouteRef.roleTileL_spellM]

private theorem gate_directions (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length)
    (e : Direction 3) (label : String) (face : r.tile e=some label) :
    e=Tile.Checker.TreeStock.zm ∨ e=Tile.Checker.TreeStock.zp := by
  by_cases back : e=Tile.Checker.TreeStock.zm
  · exact Or.inl back
  by_cases forward : e=Tile.Checker.TreeStock.zp
  · exact Or.inr forward
  have notBack : (FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)).symm e ≠ Tile.Checker.TreeStock.zm := by
    intro eq
    exact back ((FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)).symm.injective
      (eq.trans (frame_zm_symm r.frame.turn).symm))
  have notForward : (FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)).symm e ≠ Tile.Checker.TreeStock.zp := by
    intro eq
    exact forward ((FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)).symm.injective
      (eq.trans (frame_zp_symm r.frame.turn).symm))
  rw [gate_rendered word j mu p r source last] at face
  simp only [FrozenFrames.tile_apply,R5Lift1J.relabel,gate_local,notBack,notForward,
    if_false,Option.map_none] at face
  cases face

private theorem gate_output (word : WordVersion) (j : Pass) (mu p : Bool)
    (r : Occurrence) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.tile Tile.Checker.TreeStock.zp=some (FrozenFrames.label r.frame.turn
      (TdmStructuralRouteFamily.nextLaunch j mu p)) := by
  rw [gate_rendered word j mu p r source last,FrozenFrames.tile_apply,frame_zp_symm]
  change ((R5TdnRouteJ.roleTileL (.base (.head R5NativeKeyData.gateIdx)) Tile.Checker.TreeStock.zp).map
    (spellTM j mu p)).map (FrozenFrames.label r.frame.turn)=_
  rw [gate_local]
  rfl

attribute [local irreducible] Inventory.stock Family.stock P5SeamRepair.r5InventorySeam
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  DelayDepositRepairLabels.oldStock DelayDepositRepairLabels.M

/-- The checked full station inverse is reused on the original first
source entry, retaining its actual read bit and full tile. -/
private theorem first_station_receiver (j : Pass) (mu p b : Bool) (en : R5Lift1J.Ent)
    (member : en ∈ R5TdnStructJ.entsN p b) (input : en.ind=Tile.Checker.TreeStock.zm)
    (entry : R5StarTdmStationRef.strTileM j mu p b en Tile.Checker.TreeStock.zm=
      some (TdmStructuralNorth.lo j mu p 3))
    (f : Fin 4) (u : PhysicalTile 3 String)
    (stock : u ∈ DelayDepositRepairStock.starInventory.stock)
    (face : u Tile.Checker.TreeStock.zm=some
      (FrozenFrames.label f (TdmStructuralNorth.lo j mu p 3))) :
    u=FrozenFrames.tile f (R5StarTdmStationRef.strTileM j mu p b en) := by
  have atInput : R5StarTdmStationRef.strTileM j mu p b en en.ind=
      some (R5StarTdmStationRef.spellM j mu p b (R5Lift1J.inLab en)) := by
    change (en.t en.ind).map (R5StarTdmStationRef.spellM j mu p b)=_
    rw [R5Lift1J.inFace_some ((R5TdnStructJ.allShapesN p b).ent en member).1]
    rfl
  have oldInput : R5StarTdmStationRef.strTileM j mu p b en en.ind=
      some (TdmStructuralNorth.lo j mu p 3) := by rw [input];exact entry
  have query : R5StarTdmLabelDir.spellGM j mu
      (R5TdnStructJ.tag 0 p b (R5Lift1J.inLab en))=TdmStructuralNorth.lo j mu p 3 := by
    rw [R5StarTdmLabelDir.spellGM_tag]
    exact Option.some.inj (atInput.symm.trans oldInput)
  have direction : R5StarTrvStationOrient.rot f en.ind=Tile.Checker.TreeStock.zm := by
    rw [input]
    fin_cases f <;> rfl
  apply R5StarTdmStationRegistration.NativeReceiver.star_station u stock j mu p b en member f
  rw [direction,query]
  exact face

/-- Complete original terminal TDM.0/1 registration, constructing the
handed word, flipped parity, next pass, frame and full first source tile. -/
theorem raw_tdm_terminal_next_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (R5StarBirthStep.prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (mu p : Bool) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) (early : j.val<2) :
    ∃ after : Occurrence,SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩ := R5StarInteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength R5Platform.glue.interactionLaw r.tile (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := R5StarOrientationProjection.positive_faces _ _ _ positive
  have forward : e=Tile.Checker.TreeStock.zp := by
    rcases gate_directions word j mu p r source last e label parentFace with back | top
    · exfalso
      apply fresh
      rw [position,back,(gate_input word j mu p r source last).2]
      exact R5StarPredCell.predCell_mem_Blk (AuthSource.outgoing r : AuthSource code hcode hseed)
    · exact top
  let nextWord := word.write (SourcePiece.tdmRoute word j mu p).output
  have bits : nextWord.bits=word.bits := by
    simp only [nextWord,WordVersion.write,SourcePiece.output,R5StarDelayGeneration.tdm_output]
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
  simp only [TdmStructuralRouteFamily.nextLaunch,dif_pos early] at childFace
  have childTile : (history.placement c).tile=after.tile := by
    change (history.placement c).tile=after.localMove.2
    rw [move]
    apply first_station_receiver nextPass mu (!p) (nextWord.bits[0]'nonempty) en member input entry r.frame.turn _ stock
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
    have fixed : OwnedFrame.turnJ r.frame.turn Tile.Checker.TreeStock.zp=Tile.Checker.TreeStock.zp := by
      generalize r.frame.turn=f
      fin_cases f <;> rfl
    rw [←fixed,R5StarKeyedReturnContact.place_nbr]
    change r.frame.place (nbr (Tile.Checker.TreeStock.pos (-1) 18 (-7)) Tile.Checker.TreeStock.zp)=
      (r.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))).place (Tile.Checker.TreeStock.pos (-1) 1 1)
    rw [R5StarPredCell.shift_place]
    apply congrArg r.frame.place
    funext axis;fin_cases axis <;> rfl
  have predecessor : after.predecessorPosition=r.position := by
    change after.frame.place after.predecessorLocal=r.position
    rw [afterFrame,pred,oldPosition]
    change (r.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))).place
      (Tile.Checker.TreeStock.pos (-1) 1 0)=_
    rw [R5StarPredCell.shift_place]
    apply congrArg r.frame.place
    funext axis;fin_cases axis <;> rfl
  have afterInput : after.inputFace=Tile.Checker.TreeStock.zm := by
    change after.frame.direction (PassDriverSelect.routeDirection after.localMove.1 after.predecessorLocal)=_
    rw [move,pred]
    have native : PassDriverSelect.routeDirection (Tile.Checker.TreeStock.pos (-1) 1 1)
        (Tile.Checker.TreeStock.pos (-1) 1 0)=Tile.Checker.TreeStock.zm := by decide +kernel
    rw [native,afterFrame]
    change OwnedFrame.turnJ r.frame.turn Tile.Checker.TreeStock.zm=_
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
      run.parity=run.entryParity ∧ run.initial=DelayStructuralControl.initial := by
  refine ⟨?_,R5StarOutgoingEnvelope.run_frame_zero run zero,?_,?_⟩
  · simp only [DelayRun.word,zero,Nat.add_zero,DelayStructuralWord.stageRow]
  · simp only [DelayRun.parity,zero,Nat.zero_mod,ite_true]
  · simp only [DelayRun.initial,zero,DelayStructuralWord.passStart,ite_true]

theorem first_delay_target (run : DelayRun) (zero : run.generation=0)
    (ref parent : EntryRef) (positive : 0<run.word.bits.length) :
    ∃ after : Occurrence,
      after.source=.delayStation run ⟨0,positive⟩ ∧
      after.ref=ref ∧ after.parent=parent ∧ after.choice=none ∧ after.index.val=0 ∧
      after.frame=run.entryFrame ∧
      after.localMove=(Tile.Checker.TreeStock.pos (-1) 1 1,
        DelayDepositFBoundary.dlyRenderedTile run.entryFrame.turn
          (DelayStructuralPassDriver.luTile run.mode run.entryParity DelayStructuralControl.initial)) ∧
      after.predecessorLocal=Tile.Checker.TreeStock.pos (-1) 1 0 := by
  have data := delay_zero_data run zero
  let column : Fin run.word.bits.length := ⟨0,positive⟩
  let piece := SourcePiece.delayStation run column
  have origin : columnOrigin run.word.bits.length 0=Tile.Checker.TreeStock.pos 0 0 0 :=
    R5StarFupLinks.columnOrigin_eq positive
  have control : Engine.stateAt (.delay run.initial) run.word.bits 0=run.initial := rfl
  have head : (piece.moves run.frame.turn).head?=some
      (Tile.Checker.TreeStock.pos (-1) 1 1,
        DelayDepositFBoundary.dlyRenderedTile run.entryFrame.turn
          (DelayStructuralPassDriver.luTile run.mode run.entryParity DelayStructuralControl.initial)) := by
    simp only [piece,SourcePiece.moves]
    change ((DelayStructuralStation.stationPiece run.mode run.parity
      (Engine.stateAt (.delay run.initial) run.word.bits 0) (run.word.bits[0]'positive)).map
      (fun m=>(Position.translate (columnOrigin run.word.bits.length 0) m.1,
        delayTile run.frame.turn m.2))).head?=_
    rw [List.head?_map]
    apply Eq.trans (congrArg (Option.map (fun m =>
      (Position.translate (columnOrigin run.word.bits.length 0) m.1,
        delayTile run.frame.turn m.2)))
      (R5StarArmParents.delay_station_head run.mode run.parity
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
      DelayDepositFBoundary.dlyRenderedTile run.entryFrame.turn
        (DelayStructuralPassDriver.luTile run.mode run.entryParity DelayStructuralControl.initial)) := by
    change (piece.moves run.frame.turn)[0]'length=_
    rw [List.head?_eq_getElem?] at head
    exact Option.some.inj ((List.getElem?_eq_getElem length).symm.trans head)
  refine ⟨after,rfl,rfl,rfl,rfl,rfl,data.2.1,move,?_⟩
  change Position.translate (columnOrigin run.word.bits.length 0) (Tile.Checker.TreeStock.pos (-1) 1 0)=_
  rw [origin]
  funext axis;fin_cases axis <;> rfl

private theorem boundary_lo3_frame (mu : DelayStructuralControl.Mode)
    (p : DelayStructuralControl.Parity) (state : DelayStructuralControl.DState) (f : Fin 4) :
    DelayDepositRepairLabels.boundaryRendered (.north mu (.lo p state 3)) f=
      FrozenFrames.label f (DelayStructuralNorthSpelling.spell mu (.lo p state 3)) := by
  simp only [DelayDepositRepairLabels.boundaryRendered,FrameAction.standard_rotLabel,
    FamilyF0DelayTagged.taggedSpell]
  change FamilyF0DelayTagged.render (_, (0 : Fin 4)+f)=_
  rw [zero_add]
  exact DelayDepositP5Boundary.render_eq_frame _ f

/-- The actual final TDM pass enters the first DELAY station, with the
handed full word and generation-zero control produced internally. -/
theorem raw_tdm_terminal_delay_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (R5StarBirthStep.prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (mu p : Bool) (source : r.source=.tdmRoute word j mu p)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) (final : ¬j.val<2) :
    ∃ after : Occurrence,SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩ := R5StarInteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength R5Platform.glue.interactionLaw r.tile (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := R5StarOrientationProjection.positive_faces _ _ _ positive
  have forward : e=Tile.Checker.TreeStock.zp := by
    rcases gate_directions word j mu p r source last e label parentFace with back | top
    · exfalso
      apply fresh
      rw [position,back,(gate_input word j mu p r source last).2]
      exact R5StarPredCell.predCell_mem_Blk (AuthSource.outgoing r : AuthSource code hcode hseed)
    · exact top
  let nextWord := word.write (SourcePiece.tdmRoute word j mu p).output
  let frame := r.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))
  let run : DelayRun := ⟨nextWord,frame,TdmStructuralRouteFamily.delayMode mu,
    TdmStructuralRouteFamily.delayParity (!p),0⟩
  have data := delay_zero_data run rfl
  have bits : run.word.bits=word.bits := by
    rw [data.1]
    simp only [run,nextWord,WordVersion.write,SourcePiece.output,R5StarDelayGeneration.tdm_output]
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
    have member := Inventory.mem_fibre.mpr ⟨stock,childFace⟩
    change (history.placement c).tile ∈ DelayDepositRepairStock.starInventory.fibre
      Tile.Checker.TreeStock.zm (some (FrozenFrames.label r.frame.turn
        (TdmStructuralRouteFamily.nextLaunch j mu p))) at member
    simp only [TdmStructuralRouteFamily.nextLaunch,dif_neg final] at member
    rw [←boundary_lo3_frame] at member
    change (history.placement c).tile ∈ DelayDepositRepairStock.starInventory.fibre
      Tile.Checker.TreeStock.zm (some (DelayDepositRepairLabels.boundaryRendered
        (.north run.mode (.lo run.entryParity DelayStructuralControl.initial 3)) r.frame.turn)) at member
    rw [R5StarDelayTailRegistration.star_lo3_fibre] at member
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
    have fixed : OwnedFrame.turnJ r.frame.turn Tile.Checker.TreeStock.zp=Tile.Checker.TreeStock.zp := by
      generalize r.frame.turn=f
      fin_cases f <;> rfl
    rw [←fixed,R5StarKeyedReturnContact.place_nbr]
    change r.frame.place (nbr (Tile.Checker.TreeStock.pos (-1) 18 (-7)) Tile.Checker.TreeStock.zp)=
      (r.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))).place (Tile.Checker.TreeStock.pos (-1) 1 1)
    rw [R5StarPredCell.shift_place]
    apply congrArg r.frame.place
    funext axis;fin_cases axis <;> rfl
  have predecessor : after.predecessorPosition=r.position := by
    change after.frame.place after.predecessorLocal=r.position
    rw [afterFrame,pred,oldPosition]
    change (r.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))).place
      (Tile.Checker.TreeStock.pos (-1) 1 0)=_
    rw [R5StarPredCell.shift_place]
    apply congrArg r.frame.place
    funext axis;fin_cases axis <;> rfl
  have afterInput : after.inputFace=Tile.Checker.TreeStock.zm := by
    change after.frame.direction (PassDriverSelect.routeDirection after.localMove.1 after.predecessorLocal)=_
    rw [move,pred]
    have native : PassDriverSelect.routeDirection (Tile.Checker.TreeStock.pos (-1) 1 1)
        (Tile.Checker.TreeStock.pos (-1) 1 0)=Tile.Checker.TreeStock.zm := by decide +kernel
    rw [native,afterFrame]
    change OwnedFrame.turnJ r.frame.turn Tile.Checker.TreeStock.zm=_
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


open R5StarAdm0 R5StarAdm0.SourceMaterial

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
    (fresh : (history.placement c).position∉(AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (q : Position 3) (blocked : q∈R5TdnRouteJ.BR word.bits.length)
    (position : r.frame.place q=(history.placement c).position) : False := by
  simp only [R5TdnRouteJ.BR,List.mem_toFinset,List.mem_map] at blocked
  obtain ⟨point,member,rfl⟩ := blocked
  simp only [R5TdnRouteJ.blockersR,List.mem_append,List.mem_map,List.mem_range,
    List.mem_singleton] at member
  rcases member with ⟨column,bound,rfl⟩ | stop
  · have coordinate : R5OutBtermLiftJ.P (R5TdnRouteJ.guideC column)=
        Position.translate (columnOrigin word.bits.length column) (Tile.Checker.TreeStock.pos 31 8 6) := by
      rw [R5StarFupLinks.columnOrigin_eq bound]
      funext axis;fin_cases axis <;>
        simp [R5OutBtermLiftJ.P,R5TdnRouteJ.guideC,Position.translate_apply,Tile.Checker.TreeStock.pos]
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
        nbr r.localMove.1 d∈R5TdnRouteJ.BR word.bits.length ∨
        r.tile (r.frame.direction d)=none := by
  let xs := R5TdnRouteJ.routeBody id word.bits.length
  let spell : PhysicalTile 3 LR → PhysicalTile 3 String := GlueLift.liftTile (spellTM j mu p)
  let render : PhysicalMove 3 LR → StringMove := fun m =>
    (m.1,FrozenFrames.tile r.frame.turn (spell m.2))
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
  have pred : r.predecessorLocal=previous (R5OutBtermLiftJ.P (R5TdnRouteJ.predR word.bits.length))
      xs r.index.val := by
    unfold Occurrence.predecessorLocal
    split
    next zero =>
      rw [zero,source,SourcePiece.producer]
      simp only [previous]
      rw [R5StarFupLinks.columnOrigin_eq (by omega)]
      have cast : ((word.bits.length-1 : Nat) : Int)=(word.bits.length : Int)-1 := by omega
      funext axis;fin_cases axis <;>
        simp [R5TdnRouteJ.predR,R5TdnRouteJ.sh32,R5OutBtermLiftJ.P,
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
      change FrozenFrames.tile r.frame.turn (spell old.2)
        ((FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)) d)=none
      simp only [FrozenFrames.tile_apply,Equiv.symm_apply_apply]
      change ((old.2 d).map (spellTM j mu p)).map (FrozenFrames.label r.frame.turn)=none
      rw [blank]
      rfl


/-- Original earlier station writers and the inherited strip force a raw
nonterminal child to the actual next source position. Full receiver
identification is a separate whole-stock obligation. -/
theorem raw_serial_position {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (R5StarBirthStep.prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (mu p : Bool) (source : r.source=.tdmRoute word j mu p)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    (history.placement c).position=
      r.frame.place ((r.source.moves r.frame.turn)[r.index.val+1]'more).1 := by
  obtain ⟨position,stock,positive,fresh⟩ := R5StarInteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength R5Platform.glue.interactionLaw r.tile (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := R5StarOrientationProjection.positive_faces _ _ _ positive
  let d := (FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)).symm e
  have physical : r.frame.direction d=e := by
    change (FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)) d=e
    exact Equiv.apply_symm_apply _ e
  have placed : nbr r.position e=r.frame.place (nbr r.localMove.1 d) := by
    rw [←physical]
    change nbr (r.frame.place r.localMove.1) (OwnedFrame.turnJ r.frame.turn d)=_
    exact R5StarKeyedReturnContact.place_nbr r.frame _ d
  obtain ⟨out,edge,mask⟩ := occurrence_step_mask word j mu p r source more
  have forward : d=out := by
    by_contra different
    rcases mask d different with prior | blocked | blank
    · apply fresh
      rw [position,placed,prior]
      exact R5StarPredCell.predCell_mem_Blk (AuthSource.outgoing r : AuthSource code hcode hseed)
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
    ∃ (after : Occurrence) (en : R5TdnRouteJ.EntR),
      SourceSuccessor r after ∧ after.source=r.source ∧ after.ref=ref ∧
      after.parent=r.ref ∧ after.choice=none ∧ after.frame=r.frame ∧
      after.localMove=(r.source.moves r.frame.turn)[r.index.val+1]'more ∧
      en∈actualE ∧ after.tile=FrozenFrames.tile r.frame.turn (R5StarTdmRouteRef.rTileM j mu p en) ∧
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
  have serial : R5StarDeliveryLinks.Serial
      (R5StarDeliveryMoves.placed r.frame (r.source.moves r.frame.turn)) := by
    rw [source]
    exact R5StarArmParents.tdmRoute_serial word j mu p r.frame positive
  have linked := serial r.index.val (by simpa only [R5StarDeliveryMoves.placed,List.length_map] using more)
  simp only [R5StarDeliveryMoves.placed,List.getElem_map] at linked
  change R5StarDeliveryLinks.SLink (r.position,r.tile) (after.position,after.tile) at linked
  obtain ⟨d,edge,bond⟩ := linked
  have nativeEdge : nbr after.position d=r.position := by
    exact edge
  have direction : d=after.inputFace :=
    R5StarQ6StationRoute.nbr_dir_inj (nativeEdge.trans adjacent'.symm)
  rw [direction] at bond
  obtain ⟨label,childFace,parentFace⟩ := R5StarOrientationProjection.positive_faces _ _ _ bond
  refine ⟨after,en,⟨graph,rfl,predecessor.symm,adjacent',label,childFace,parentFace⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,member,tile,input⟩


/-- The raw birth supplies exactly the original emitted successor's
receiving query. All source and Tower restrictions are derived here;
only the whole-stock full-tile inverse remains to be consumed. -/
theorem raw_serial_receiver {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (R5StarBirthStep.prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (mu p : Bool) (source : r.source=.tdmRoute word j mu p)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ (after : Occurrence) (en : R5TdnRouteJ.EntR),
      SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      (history.placement c).position=after.position ∧ en∈actualE ∧
      after.tile=FrozenFrames.tile r.frame.turn (R5StarTdmRouteRef.rTileM j mu p en) ∧
      (history.placement c).tile∈DelayDepositRepairStock.starInventory.stock ∧
      (history.placement c).tile (r.frame.direction en.ind)=some
        (FrozenFrames.label r.frame.turn (spellTM j mu p (R5TdnRouteJ.inLabR en))) := by
  obtain ⟨after,en,successor,same,ref,parentEq,none,frame,move,member,tile,input⟩ :=
    serial_successor word j mu p r source (.birth (history.rank c)) more
  have placed : (history.placement c).position=after.position := by
    have h := raw_serial_position T c hc a ha parent r registered word j mu p source more
    change (history.placement c).position=after.frame.place after.localMove.1
    rw [frame,move]
    exact h
  obtain ⟨position,stock,positive,fresh⟩ := R5StarInteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength R5Platform.glue.interactionLaw r.tile (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := R5StarOrientationProjection.positive_faces _ _ _ positive
  have back : nbr r.position after.inputFace.opposite=after.position := by
    rw [←successor.adjacent]
    exact nbr_nbr_opposite _ _
  have direction : e=after.inputFace.opposite :=
    R5StarQ6StationRoute.nbr_dir_inj (position.symm.trans (placed.trans back.symm))
  have nativeFace : after.tile after.inputFace=some
      (FrozenFrames.label r.frame.turn (spellTM j mu p (R5TdnRouteJ.inLabR en))) := by
    rw [tile,input]
    change FrozenFrames.tile r.frame.turn (R5StarTdmRouteRef.rTileM j mu p en)
      ((FrameAction.dirPerm (QT.rhoPow r.frame.turn.val)) en.ind)=_
    simp only [FrozenFrames.tile_apply,Equiv.symm_apply_apply]
    change ((en.t en.ind).map (spellTM j mu p)).map (FrozenFrames.label r.frame.turn)=_
    rw [R5TdnRouteJ.inFaceR en (R5TdnRouteJ.faces_all en
      (List.mem_append_left [R5TdnRouteJ.luE] member)).1]
    rfl
  obtain ⟨glue,afterFace,beforeFace⟩ := successor.port
  have glueEq := Option.some.inj (afterFace.symm.trans nativeFace)
  rw [glueEq] at beforeFace
  rw [direction] at parentFace childFace
  have labelEq := Option.some.inj (parentFace.symm.trans beforeFace)
  rw [labelEq,Direction.opposite_opposite,input] at childFace
  exact ⟨after,en,successor,ref,parentEq,none,placed,member,tile,stock,childFace⟩

end Tile.Section4.Round3.R5StarTdmRouteRegistration
#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.context
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.base_context
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.context

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.actual_receiving_domain
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.actual_receiving_domain

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.source_entry
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.source_entry

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.serial_target
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.source_moves
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.serial_target

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.source_gate
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.source_gate

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.reference_good
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.reference_good
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.good_at

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.guide_not_birth
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.station_writer
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.guide_not_birth

#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.chain_inputs

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.body_inputs
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.body_unique
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.body_inputs

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.occurrence_entry
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.occurrence_entry

#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.reference_blank
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.reference_step_mask

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.body_step_mask
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.body_step_mask

#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.first_tdm_target

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.gate_input
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.gate_input

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.raw_tdm_terminal_next_node
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.raw_tdm_terminal_next_node

#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.delay_zero_data
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.first_delay_target
#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.raw_tdm_terminal_delay_node
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.raw_tdm_terminal_delay_node

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.blocker_not_birth
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.blocker_not_birth
#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.occurrence_step_mask
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.occurrence_step_mask

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.raw_serial_position
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.raw_serial_position

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.serial_successor
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.serial_successor

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.raw_serial_receiver
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.raw_serial_receiver

namespace Tile.Section4.Round3.R5StarTdmRouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5Lift1J (Pt)
open R5Lift1RouteJ
  (LR serialTileR tailForkTileR westTileR middleForkTileR setFaceR)
open R5TdnRouteJ
  (EntR eT eLo eW eH allE inLabR roleTileL roleTileU baseTileL
   bridgeRoleL crossedL tailTileL lowerTileL headTileL clearAndSetL tile2R)
open TdmStructuralRouteFamily (Role)
open TdmStructuralRouteShear (ShearedRole Crossing)
open R5StarOutgoingSource
  (WordVersion SourcePiece StringMove Occurrence plainTile plainTile_eq)

attribute [local irreducible] Inventory.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairLabels.oldStock


theorem actual_all (en : EntR) (hen : en ∈ actualE) : en∈allE :=
  List.mem_append_left [R5TdnRouteJ.luE] hen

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

theorem actual_shallow (en : EntR) (hen : en ∈ actualE) : R5SpellFaithful.Shallow (inLabR en) :=
  (actual_receiving_domain en hen).1

theorem role_actual (r : ShearedRole) :
    ∃ en ∈ actualE, en.t = roleTileL r :=
  R5StarTdmStationRegistration.NativeReceiver.role_actual r

theorem route_actual (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralRouteShear.shearedRouteFamily.stock) :
    ∃ j mu p en, en ∈ actualE ∧
      t = R5StarTdmRouteRef.rTileM j mu p en :=
  R5StarTdmStationRegistration.NativeReceiver.route_actual t ht

/-- Reverse direction of the checked five block/role equalities.
The original entry and all its tile fields are retained. -/
theorem actual_role (en : EntR) (hen : en ∈ actualE) :
    ∃ r : ShearedRole, en.t = roleTileL r := by
  obtain ⟨hT, hLo, hW, hH⟩ := R5TdnRouteJ.blocks_roles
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
theorem route_family_owned (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) :
    R5StarTdmRouteRef.rTileM jm mu p en ∈
      TdmStructuralRouteShear.shearedRouteFamily.stock := by
  obtain ⟨r, source⟩ := actual_role en hen
  rw [R5StarTdmRouteRef.rTileM, source,
    R5StarTdmRouteRef.roleTileL_spellM]
  exact Family.gen_mem_stock
    TdmStructuralRouteShear.shearedRouteFamily ((jm, mu, p), r)

theorem route_owned (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) :
    R5StarTdmRouteRef.rTileM jm mu p en ∈
      TdmStructuralPassFamily.componentFamily.stock :=
  TdmStructuralPassFamily.route_mem_component
    (route_family_owned jm mu p en hen)

/-- Produce an old-stock witness from the original source role before
using any receiving inverse. -/
theorem route_old (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f : Fin 4) :
    FrozenFrames.tile f (R5StarTdmRouteRef.rTileM jm mu p en) ∈
      DelayDepositRepairLabels.oldStock :=
  R5StarTdmStationRegistration.NativeReceiver.component_old _
    (route_owned jm mu p en hen) f

/-- The same original source tile supplies the exact old query face,
including its physical frame suffix. -/
theorem route_input (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f : Fin 4) :
    FrozenFrames.tile f (R5StarTdmRouteRef.rTileM jm mu p en)
        (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f
        (R5StarTdmRouteRef.spellTM jm mu p (inLabR en))) := by
  rw [FrozenFrames.tile_apply]
  simp only [R5StarTrvStationOrient.rot, Equiv.symm_apply_apply,
    R5StarTdmRouteRef.rTileM, R5Lift1J.relabel,
    R5TdnRouteJ.inFaceR en
      (R5TdnRouteJ.faces_all en (actual_all en hen)).1,
    Option.map_some]


end Tile.Section4.Round3.R5StarTdmRouteRegistration

namespace Tile.Section4.Round3.R5StarTdmRouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open R5Lift1RouteJ (LR)
open R5TdnRouteJ (EntR inLabR)
open R5StarTdmRouteRef (spellTM rTileM)
open R5SpellFaithful (NotShear Shallow)
open OwnedCore (StemIn HeadIn Sep)

attribute [local irreducible] Inventory.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairLabels.oldStock

private theorem route_base_has_M (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (l : LR) (hl : NotShear l) (notLaunch : l ≠ .launch) :
    'M' ∈ (spellTM jm mu p l).toList := by
  cases l with
  | shear a k => exact (hl : False).elim
  | missing => exact (hl : False).elim
  | launch => exact (notLaunch rfl).elim
  | _ =>
      have hm : 'M' ∈ ("TDM" : String).toList := by decide
      dsimp only [spellTM, TdmStructuralRouteFamily.resetStart,
        TdmStructuralRouteFamily.tailEdge, TdmStructuralRouteFamily.tailFork,
        TdmStructuralRouteFamily.lowerStart, TdmStructuralRouteFamily.lowerEdge,
        TdmStructuralRouteFamily.westIn, TdmStructuralRouteFamily.westEdge,
        TdmStructuralRouteFamily.westArrive, TdmStructuralRouteFamily.upperStart,
        TdmStructuralRouteFamily.headEdge, TdmStructuralRouteFamily.routeLabel,
        TdmStructuralRouteFamily.keyed, TdmStructuralRouteFamily.routeKey,
        TdmStructuralCore.modeSpell]
      simp only [String.toList_append, List.mem_append]
      tauto

theorem route_has_M (jm : TdmStructuralCore.Pass) (mu p : Bool)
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
      dsimp only [spellTM, FamilyF0TdmStructural.shearSpelling]
      simp only [String.toList_append, List.mem_append]
      tauto
  | _ => exact route_base_has_M jm mu p _ hl notLaunch

theorem actual_route_has_M (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) :
    'M' ∈ (spellTM jm mu p (inLabR en)).toList :=
  route_has_M jm mu p (inLabR en)
    (R5StarTdnRouteOrient.inLab_shallow en (actual_all en hen))
    (actual_not_launch en hen) (actual_no_shear_launch en hen)

private def nonresetRouteHeads : List String :=
  ["c43-r1-edge[", "c43-r1-reset-tail-fork[", "c43-r1-reset-lower[",
   "c43-r1-reset-west-in[", "c43-r1-reset-arrive[", "c43-r1-reset-upper[",
   "c43-r1-shear[tdm,"]
private def dlyResetHead : String := "c43-r1-reset-start["

macro "tdm_route_nonreset_stem" : tactic =>
  `(tactic| repeat (first | exact StemIn.lit (by decide) | apply StemIn.append))

private theorem route_nonreset_stem (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (l : LR) (hl : Shallow l) (notReset : l ≠ .resetStart)
    (notLaunch : l ≠ .launch) :
    StemIn nonresetRouteHeads (spellTM jm mu p l) := by
  cases l with
  | resetStart => exact (notReset rfl).elim
  | launch => exact (notLaunch rfl).elim
  | missing => exact (hl : False).elim
  | _ =>
      dsimp only [spellTM, TdmStructuralRouteFamily.tailEdge,
        TdmStructuralRouteFamily.tailFork, TdmStructuralRouteFamily.lowerStart,
        TdmStructuralRouteFamily.lowerEdge, TdmStructuralRouteFamily.westIn,
        TdmStructuralRouteFamily.westEdge, TdmStructuralRouteFamily.westArrive,
        TdmStructuralRouteFamily.upperStart, TdmStructuralRouteFamily.headEdge,
        TdmStructuralRouteFamily.routeLabel, TdmStructuralRouteFamily.keyed,
        TdmStructuralCore.modeSpell, FamilyF0TdmStructural.shearSpelling]
      try simp only [← String.append_assoc, String.reduceAppend]
      tdm_route_nonreset_stem

private theorem nonresetRoute_sep :
    ∀ h ∈ nonresetRouteHeads, Sep h [dlyResetHead] := by decide

private theorem dly_reset_head (mu : DelayStructuralControl.Mode)
    (p : DelayStructuralControl.Parity) (token : DelayStructuralCore.ResetToken) :
    ∃ rest, DelayStructuralNorthSpelling.resetStartSpell mu p token =
      dlyResetHead ++ rest := by
  have regroup (a b c d e : String) :
      dlyResetHead ++ a ++ b ++ c ++ d ++ e =
        dlyResetHead ++ (a ++ b ++ c ++ d ++ e) := by
    simp only [String.append_assoc]
  exact ⟨_, regroup (DelayStructuralWestSpelling.paritySpell p) ","
    (DelayStructuralNorthSpelling.resetTokenSpell token) "]~"
    (DelayStructuralWestSpelling.modeSpell mu)⟩

private theorem dly_reset_base_ne (dmu : DelayStructuralControl.Mode)
    (dp : DelayStructuralControl.Parity) (token : DelayStructuralCore.ResetToken)
    (jm : TdmStructuralCore.Pass) (mu p : Bool) (l : LR)
    (hl : Shallow l) (notLaunch : l ≠ .launch) :
    DelayStructuralNorthSpelling.resetStartSpell dmu dp token ≠
      spellTM jm mu p l := by
  by_cases isReset : l = .resetStart
  · subst l
    exact R5DelayFieldGrammar.resetStart_ne_tdm dmu dp token jm mu p
  · intro equal
    obtain ⟨rest,head⟩ := dly_reset_head dmu dp token
    have incoming : HeadIn [dlyResetHead] (spellTM jm mu p l) := by
      rw [← equal,head]
      exact HeadIn.of_stemIn
        ((StemIn.lit (by simp : dlyResetHead ∈ [dlyResetHead])).append rest)
    exact OwnedCore.not_headIn_of_stemIn nonresetRoute_sep
      (route_nonreset_stem jm mu p l hl isReset notLaunch) incoming

private theorem dly_reset_safe (mu : DelayStructuralControl.Mode)
    (p : DelayStructuralControl.Parity) (token : DelayStructuralCore.ResetToken) :
    R5StarTrvComponentOrient.FrameSafe
      (DelayStructuralNorthSpelling.resetStartSpell mu p token) := by
  dsimp only [DelayStructuralNorthSpelling.resetStartSpell]
  rw [String.append_assoc]
  apply R5StarTrvComponentOrient.fs_append
  · cases mu <;> decide
  · cases mu <;> decide

private theorem dly_framed_reset_ne (dmu : DelayStructuralControl.Mode)
    (dp : DelayStructuralControl.Parity) (token : DelayStructuralCore.ResetToken)
    (jm : TdmStructuralCore.Pass) (mu p : Bool) (l : LR)
    (hl : Shallow l) (notLaunch : l ≠ .launch) (j f : Fin 4) :
    FrozenFrames.label j (DelayStructuralNorthSpelling.resetStartSpell dmu dp token) ≠
      FrozenFrames.label f (spellTM jm mu p l) := by
  intro equal
  have frames := R5StarTrvComponentOrient.frame_eq
    (dly_reset_safe dmu dp token)
    (R5StarTdmComponentOrient.route_fs jm mu p l hl) equal
  exact dly_reset_base_ne dmu dp token jm mu p l hl notLaunch frames.2

private theorem noM_append {a b : String}
    (ha : 'M' ∉ a.toList) (hb : 'M' ∉ b.toList) :
    'M' ∉ (a ++ b).toList := by
  simpa only [String.toList_append,List.mem_append,not_or] using And.intro ha hb

private theorem noM_decimal (n : Nat) : 'M' ∉ (toString n).toList := by
  intro h
  have hd := R5SpellFaithful.digits_isDigit n 'M' (by simpa using h)
  exact (by decide : ('M' : Char).isDigit ≠ true) hd

private theorem render_noM (s : String) (j : Fin 4) (h : 'M' ∉ s.toList) :
    'M' ∉ (FamilyF0DelayTagged.render (s,j)).toList := by
  dsimp only [FamilyF0DelayTagged.render]
  split
  · exact h
  · exact noM_append (noM_append h (by decide)) (noM_decimal j.val)

private theorem boundary_ordinary_noM (g : DelayStructuralCore.Label)
    (notReset : ∀ mu p token, g ≠ .resetStart mu p token) (j : Fin 4) :
    'M' ∉ (DelayDepositRepairLabels.boundaryRendered g j).toList := by
  have base : 'M' ∉ (FamilyF0DelayTagged.taggedSpell g).1.toList := by
    cases g with
    | gate dmu dp =>
        change 'M' ∉ (FamilyF0DelayTagged.gateBase dmu dp).toList
        cases dmu <;> cases dp <;> decide
    | resetStart dmu dp token => exact (notReset dmu dp token rfl).elim
    | _ => exact R5StarTdmStationRegistration.DelayFields.ordinary_noM _ notReset
  change 'M' ∉ (FamilyF0DelayTagged.render
    ((FamilyF0DelayTagged.taggedSpell g).1,
      (FamilyF0DelayTagged.taggedSpell g).2+j)).toList
  exact render_noM _ _ base

private theorem route_input_unframed (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) :
    rTileM jm mu p en en.ind = some (spellTM jm mu p (inLabR en)) := by
  change (en.t en.ind).map (spellTM jm mu p) = _
  rw [R5TdnRouteJ.inFaceR en (R5TdnRouteJ.faces_all en (actual_all en hen)).1,
    Option.map_some]

theorem dly_boundary_route_ne (g : DelayStructuralCore.Label)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (j f : Fin 4) :
    DelayDepositRepairLabels.boundaryRendered g j ≠
      FrozenFrames.label f (spellTM jm mu p (inLabR en)) := by
  have ordinary (g : DelayStructuralCore.Label)
      (notReset : ∀ dmu dp token, g ≠ .resetStart dmu dp token) :
      DelayDepositRepairLabels.boundaryRendered g j ≠
        FrozenFrames.label f (spellTM jm mu p (inLabR en)) := by
    have left := boundary_ordinary_noM g notReset j
    have right : 'M' ∈
        (FrozenFrames.label f (spellTM jm mu p (inLabR en))).toList := by
      rw [FrozenFrames.label,String.toList_append]
      exact List.mem_append_left _ (actual_route_has_M jm mu p en hen)
    intro equal
    apply left
    rw [equal]
    exact right
  cases g with
  | route dmu dp key port =>
      simpa only [DelayDepositP5Boundary.frozen_eq_frame] using
        R5StarDelayTailRegistration.tdm_route_apart
          (rTileM jm mu p en) (route_family_owned jm mu p en hen)
          en.ind (spellTM jm mu p (inLabR en))
          (route_input_unframed jm mu p en hen)
          (.route dmu dp key port) (by trivial) j f
  | west w =>
      simpa only [DelayDepositP5Boundary.frozen_eq_frame] using
        R5StarDelayTailRegistration.tdm_route_apart
          (rTileM jm mu p en) (route_family_owned jm mu p en hen)
          en.ind (spellTM jm mu p (inLabR en))
          (route_input_unframed jm mu p en hen)
          (.west w) (by trivial) j f
  | resetStart dmu dp token =>
      have render :
          DelayDepositRepairLabels.boundaryRendered (.resetStart dmu dp token) j =
            FrozenFrames.label j
              (DelayStructuralNorthSpelling.resetStartSpell dmu dp token) := by
        dsimp only [DelayDepositRepairLabels.boundaryRendered,
          FamilyF0DelayTagged.taggedSpell,FrameAction.standard_rotLabel,
          FrameAction.tagAdd,Equiv.coe_fn_mk]
        rw [zero_add]
        dsimp only [FamilyF0DelayTagged.render,FrozenFrames.label,
          FrozenFrames.suffix,DelayStructuralSpelling.spell]
        split_ifs <;> simp only [String.append_empty,String.append_assoc]
      rw [render]
      exact dly_framed_reset_ne dmu dp token jm mu p (inLabR en)
        (R5StarTdnRouteOrient.inLab_shallow en (actual_all en hen))
        (actual_not_launch en hen) j f
  | _ => exact ordinary _ (by intro dmu dp token equal; cases equal)

theorem dly_component_route_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (owned : t ∈ (DelayDepositFBoundary.dlyComponent j).stock)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f : Fin 4) :
    t (R5StarTrvStationOrient.rot f en.ind) ≠
      some (FrozenFrames.label f (spellTM jm mu p (inLabR en))) := by
  obtain ⟨u,hu,rfl⟩ := (DelayDepositFBoundary.dlyComponent_mem j t).mp owned
  rw [DelayDepositFBoundary.dlyRenderedTile_face]
  intro equal
  obtain ⟨g,hg,hlabel⟩ := Option.map_eq_some_iff.mp equal
  exact dly_boundary_route_ne g jm mu p en hen j f hlabel

theorem new_route_ne (a : DelayDepositRepairStock.Params) (j : Fin 4)
    (i : Fin (DelayDepositRepairStock.newPoints a).length)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f : Fin 4) :
    DelayDepositRepairStock.newTile a j i
        (R5StarTrvStationOrient.rot f en.ind) ≠
      some (FrozenFrames.label f (spellTM jm mu p (inLabR en))) := by
  intro face
  rcases DelayDepositRepairInternal.newTile_boundary_or_fresh a j i _ _ face with
    reset | ⟨n,fresh⟩ | ⟨d,l,_,_,boundary⟩
  · exact dly_boundary_route_ne _ jm mu p en hen j f reset.2.2.symm
  · exact DelayDepositRepairLabels.freshRendered_ne_old_face
      (DelayDepositRepairStock.fields a n) j
      (FrozenFrames.tile f (rTileM jm mu p en))
      (route_old jm mu p en hen f)
      (R5StarTrvStationOrient.rot f en.ind)
      (FrozenFrames.label f (spellTM jm mu p (inLabR en)))
      (route_input jm mu p en hen f) fresh.symm
  · exact dly_boundary_route_ne l jm mu p en hen j f boundary.symm

theorem N_route_ne (t : PhysicalTile 3 String)
    (owned : t ∈ DelayDepositRepairStock.N)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f : Fin 4) :
    t (R5StarTrvStationOrient.rot f en.ind) ≠
      some (FrozenFrames.label f (spellTM jm mu p (inLabR en))) := by
  obtain ⟨a,j,i,rfl⟩ := (DelayDepositRepairStock.mem_N_iff t).mp owned
  exact new_route_ne a j i jm mu p en hen f

end Tile.Section4.Round3.R5StarTdmRouteRegistration

namespace Tile.Section4.Round3.R5StarTdmRouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open R5Lift1J (Ent inLab inFace_some)
open R5Lift1RouteJ (LR)
open R5TdnStructJ (tag entsN allShapesN)
open R5TdnRouteJ (EntR inLabR)
open R5StarTdmRouteRef (spellTM rTileM)
open R5StarTdmStationRegistration.NativeReceiver
  (input_from_query received_face)

attribute [local irreducible] Inventory.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairLabels.oldStock

/-- Recover every original context field before identifying the full entry tile. -/
theorem route_same (jm jm' : TdmStructuralCore.Pass)
    (mu mu' p p' : Bool) (en en' : EntR)
    (hen : en ∈ actualE) (hen' : en' ∈ actualE)
    (labels : spellTM jm mu p (inLabR en) =
      spellTM jm' mu' p' (inLabR en')) :
    rTileM jm mu p en = rTileM jm' mu' p' en' := by
  obtain ⟨pass, mode, parity, label⟩ :=
    context jm jm' mu mu' p p' (inLabR en) (inLabR en')
      (actual_receiving_domain en hen).1 (actual_receiving_domain en' hen').1
      (actual_receiving_domain en hen).2 (actual_receiving_domain en' hen').2 labels
  have entry : en = en' := R5StarTdnRouteOrient.inLabR_inj
    (actual_all en hen) (actual_all en' hen') label
  cases pass
  cases mode
  cases parity
  cases entry
  rfl

/-- Full inverse inside the original TDM component, including reset. -/
theorem component_route (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.componentFamily.stock)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f f' : Fin 4)
    (face : FrozenFrames.tile f' t (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellTM jm mu p (inLabR en)))) :
    FrozenFrames.tile f' t = FrozenFrames.tile f (rTileM jm mu p en) := by
  have source : R5StarTdmComponentOrient.RecvTdm
      (spellTM jm mu p (inLabR en)) en.ind :=
    Or.inr ⟨jm, mu, p, en, actual_all en hen, rfl, rfl⟩
  have alternatives :
      (∃ j nu q beta e, e ∈ entsN q beta ∧
        t = R5StarTdmStationRef.strTileM j nu q beta e) ∨
      (∃ j nu q e, e ∈ actualE ∧ t = rTileM j nu q e) := by
    rw [TdmStructuralPassFamily.component_stock] at ht
    simp only [Finset.mem_union] at ht
    rcases ht with ((hs | hg) | hf) | hr
    · exact Or.inl (R5StarTdmStationRef.mem_station_cases t (Or.inl hs))
    · exact Or.inl (R5StarTdmStationRef.mem_station_cases t (Or.inr (Or.inl hg)))
    · exact Or.inl (R5StarTdmStationRef.mem_station_cases t (Or.inr (Or.inr hf)))
    · exact Or.inr (route_actual t hr)
  rcases alternatives with
      ⟨j, nu, q, beta, e, he, rfl⟩ | ⟨j, nu, q, e, he, rfl⟩
  · obtain ⟨_, _, actual⟩ := input_from_query
      R5StarTdmComponentOrient.recvTdm_functional
      R5StarTdmComponentOrient.recvTdm_safe
      (R5StarFOrientCore.mono (fun _ _ h => Or.inl h)
        (R5StarTdmLabelDir.station_oriented j nu q beta e he))
      _ _ source f f' face
    change (e.t e.ind).map (R5StarTdmStationRef.spellM j nu q beta) = _ at actual
    rw [inFace_some ((allShapesN q beta).ent e he).1,
      Option.map_some, Option.some.injEq] at actual
    rw [← R5StarTdmLabelDir.spellGM_tag j nu 0 q beta (inLab e)] at actual
    exact (R5StarTdmStationRegistration.NativeReceiver.route_not_station_input
      j jm nu mu q beta p e he en hen actual).elim
  · obtain ⟨frames, _, actual⟩ := input_from_query
      R5StarTdmComponentOrient.recvTdm_functional
      R5StarTdmComponentOrient.recvTdm_safe
      (R5StarFOrientCore.mono (fun _ _ h => Or.inr h)
        (R5StarTdmRouteRef.route_oriented j nu q e (actual_all e he)))
      _ _ source f f' face
    subst f'
    change (e.t e.ind).map (spellTM j nu q) = _ at actual
    rw [R5TdnRouteJ.inFaceR e (R5TdnRouteJ.faces_all e (actual_all e he)).1,
      Option.map_some, Option.some.injEq] at actual
    exact congrArg (FrozenFrames.tile f)
      (route_same j jm nu mu q p e en he hen actual)

/-- Preserve genuine TRV outputs; first force the assigned clean input. -/
theorem trv_route_apart (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.stock)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f f' : Fin 4) :
    FrozenFrames.tile f' t (R5StarTrvStationOrient.rot f en.ind) ≠
      some (FrozenFrames.label f (spellTM jm mu p (inLabR en))) := by
  intro face
  obtain ⟨i, oriented, clean⟩ :=
    R5StarTdmStationRegistration.NativeReceiver.trv_input_clean t ht
  have source : R5StarTdmComponentOrient.RecvTdm
      (spellTM jm mu p (inLabR en)) en.ind :=
    Or.inr ⟨jm, mu, p, en, actual_all en hen, rfl, rfl⟩
  have forced := input_from_query
    R5StarTdmStationRegistration.NativeReceiver.recvMP_functional
    R5StarTdmStationRegistration.NativeReceiver.recvMP_safe
    (R5StarFOrientCore.mono (fun _ _ h => Or.inr h) oriented)
    _ _ (Or.inl source) f f' face
  exact clean _ forced.2.2 (R5StarTdmCrossOrient.tdm_has_tilde source)

/-- Recover original receiving-label and frame witnesses before no-tilde. -/
theorem tdn_route_apart (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f f' : Fin 4) :
    FrozenFrames.tile f' t (R5StarTrvStationOrient.rot f en.ind) ≠
      some (FrozenFrames.label f (spellTM jm mu p (inLabR en))) := by
  intro face
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a, ha, labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i, oriented, _⟩ := R5StarTdnComponentOrient.tdn_oriented t ht
  obtain ⟨d, receiving⟩ := received_face oriented _ a ha
  have source : R5StarTdmComponentOrient.RecvTdm
      (spellTM jm mu p (inLabR en)) en.ind :=
    Or.inr ⟨jm, mu, p, en, actual_all en hen, rfl, rfl⟩
  obtain ⟨_, equal⟩ := R5StarTrvComponentOrient.frame_eq
    (R5StarTdnComponentOrient.recvTdn_safe a d receiving)
    (R5StarTdmComponentOrient.recvTdm_safe _ _ source) labels
  subst a
  exact R5StarTdmCrossOrient.tdn_no_tilde receiving
    (R5StarTdmCrossOrient.tdm_has_tilde source)

/-- Recover the actual LIFT/COPY receiving-label witness before M exclusion. -/
theorem lft_route_apart (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.lftFamily.stock)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f f' : Fin 4) :
    FrozenFrames.tile f' t (R5StarTrvStationOrient.rot f en.ind) ≠
      some (FrozenFrames.label f (spellTM jm mu p (inLabR en))) := by
  intro face
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a, ha, labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i, oriented, _⟩ := R5StarLftCopyGrammar.lftFamily_oriented t ht
  obtain ⟨d, receiving⟩ := received_face oriented _ a ha
  obtain ⟨_, equal⟩ := R5StarTrvComponentOrient.frame_eq
    (R5StarLftCopyGrammar.recvLft_safe a d receiving)
    (R5StarTdmComponentOrient.route_fs jm mu p (inLabR en)
      (R5StarTdnRouteOrient.inLab_shallow en (actual_all en hen))) labels
  subst a
  have hM : 'M' ∉ (spellTM jm mu p (inLabR en)).toList :=
    R5StarTdmCrossOrient.LftClean.receiving 'M' (Or.inl rfl) receiving
  exact hM (actual_route_has_M jm mu p en hen)

/-- Reset is exactly the first original route entry. -/
theorem reset_entry_eq (en : EntR) (hen : en ∈ actualE)
    (reset : inLabR en = .resetStart) :
    en = R5TdnRouteJ.headE R5TdnRouteJ.eT := by
  apply R5StarTdnRouteOrient.inLabR_inj (actual_all en hen)
    (R5TdnRouteJ.headE_mem R5TdnRouteJ.sub_allE.1)
  exact reset.trans
    (show inLabR (R5TdnRouteJ.headE R5TdnRouteJ.eT) = LR.resetStart from rfl).symm

/-- Internal reset branch; the unconditional endpoint derives this case split. -/
theorem star_route_reset (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (reset : inLabR en = .resetStart)
    (f : Fin 4)
    (face : u (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellTM jm mu p (inLabR en)))) :
    u = FrozenFrames.tile f (rTileM jm mu p en) := by
  have entry := reset_entry_eq en hen reset
  subst en
  change u (R5StarTrvStationOrient.rot f ym) =
    some (FrozenFrames.label f (spellTM jm mu p .resetStart)) at face
  rw [R5StarTdmStationRegistration.NativeReceiver.route_reset_spell] at face
  exact R5StarTdmStationRegistration.NativeReceiver.star_reset
    u hu jm mu p f face

end Tile.Section4.Round3.R5StarTdmRouteRegistration

namespace Tile.Section4.Round3.R5StarTdmRouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5Lift1RouteJ (LR)
open R5TdnRouteJ (EntR inLabR)
open R5StarTdmRouteRef (spellTM)
open R5SpellFaithful (NotShear Shallow)
open OwnedCore OwnedFamHeads
open OwnedFamGroupA OwnedFamGroupB OwnedFamRet OwnedFamCbp
open P5TOwnForeign (drp_grammar q6d_grammar)

attribute [local irreducible] Inventory.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairLabels.oldStock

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

private theorem route_mode_form (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (l : LR) (ordinary : NotShear l) (notLaunch : l ≠ .launch) :
    ∃ base, spellTM jm mu p l = base ++ (if mu then "~T" else "~D") := by
  cases l <;> (try exact ordinary.elim) <;> (try exact (notLaunch rfl).elim)
  all_goals
    dsimp only [spellTM,
      TdmStructuralRouteFamily.resetStart, TdmStructuralRouteFamily.tailEdge,
      TdmStructuralRouteFamily.tailFork, TdmStructuralRouteFamily.lowerStart,
      TdmStructuralRouteFamily.lowerEdge, TdmStructuralRouteFamily.westIn,
      TdmStructuralRouteFamily.westEdge, TdmStructuralRouteFamily.westArrive,
      TdmStructuralRouteFamily.upperStart, TdmStructuralRouteFamily.headEdge,
      TdmStructuralRouteFamily.routeLabel, TdmStructuralRouteFamily.keyed,
      TdmStructuralCore.modeSpell]
    exact ⟨_, rfl⟩

macro "tdm_route_ordinary_stem" : tactic =>
  `(tactic| repeat (first
    | exact StemIn.lit (by decide)
    | apply StemIn.append))

private theorem route_ordinary_stem (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) :
    StemIn route_ordinary_heads (spellTM jm mu p l) := by
  cases l <;> (try exact ordinary.elim) <;>
    (try exact (notReset rfl).elim) <;> (try exact (notLaunch rfl).elim)
  all_goals
    dsimp only [spellTM,
      TdmStructuralRouteFamily.tailEdge, TdmStructuralRouteFamily.tailFork,
      TdmStructuralRouteFamily.lowerStart, TdmStructuralRouteFamily.lowerEdge,
      TdmStructuralRouteFamily.westIn, TdmStructuralRouteFamily.westEdge,
      TdmStructuralRouteFamily.westArrive, TdmStructuralRouteFamily.upperStart,
      TdmStructuralRouteFamily.headEdge, TdmStructuralRouteFamily.routeLabel,
      TdmStructuralRouteFamily.keyed, TdmStructuralCore.modeSpell]
    simp only [R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4]
    simp only [← String.append_assoc, String.reduceAppend]
    tdm_route_ordinary_stem

private theorem route_ordinary_head (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (l : LR) (ordinary : NotShear l)
    (notReset : l ≠ .resetStart) (notLaunch : l ≠ .launch) (f : Fin 4) :
    HeadIn route_ordinary_heads (FrozenFrames.label f (spellTM jm mu p l)) :=
  (HeadIn.of_stemIn (route_ordinary_stem jm mu p l ordinary notReset notLaunch)).append _

private theorem ordinary_stem_ne {P : List String} {a : String}
    (sep : ∀ h ∈ P, Sep h route_ordinary_heads) (source : StemIn P a)
    (jm : TdmStructuralCore.Pass) (mu p : Bool) (l : LR)
    (ordinary : NotShear l) (notReset : l ≠ .resetStart)
    (notLaunch : l ≠ .launch) (j f : Fin 4) :
    FrozenFrames.label j a ≠ FrozenFrames.label f (spellTM jm mu p l) := by
  intro same
  have incoming := route_ordinary_head jm mu p l ordinary notReset notLaunch f
  rw [← same] at incoming
  exact not_headIn_of_stemIn sep (source.append (FrozenFrames.suffix j)) incoming

/-- Original mode suffixes are compared after both actual physical frames.
No delimiter-free or frame-safe base is postulated. -/
private theorem ordinary_closed_ne {a : String} (closed : Q6ESourceLabels.Closed a)
    (jm : TdmStructuralCore.Pass) (mu p : Bool) (l : LR)
    (ordinary : NotShear l) (notLaunch : l ≠ .launch) (j f : Fin 4) :
    FrozenFrames.label j a ≠ FrozenFrames.label f (spellTM jm mu p l) := by
  intro same
  obtain ⟨base, mode⟩ := route_mode_form jm mu p l ordinary notLaunch
  rw [mode] at same
  have different := SourceLabelGrammar.framed_mode_ne_closed base mu closed f j
  apply different
  simpa only [DelayDepositP5Boundary.frozen_eq_frame] using same.symm

private theorem ordinary_side_ne (a : String) (side : Fin 4)
    (jm : TdmStructuralCore.Pass) (mu p : Bool) (l : LR)
    (ordinary : NotShear l) (notLaunch : l ≠ .launch) (j f : Fin 4) :
    FrozenFrames.label j (SourceSpell.side a side) ≠
      FrozenFrames.label f (spellTM jm mu p l) := by
  intro same
  obtain ⟨base, mode⟩ := route_mode_form jm mu p l ordinary notLaunch
  rw [mode] at same
  have different := SourceLabelGrammar.framed_mode_ne_side base a mu f j side
  apply different
  simpa only [DelayDepositP5Boundary.frozen_eq_frame] using same.symm

private theorem route_side0_eq (a : String) :
    a ++ "#side0" = SourceSpell.side a (0 : Fin 4) := by
  unfold SourceSpell.side SourceSpell.suffix
  exact congrArg (fun suffix : String => a ++ suffix) (by decide)

/-- The original non-F catalogue grammars suffice except for the two
source folds whose reset/route heads genuinely overlap. -/
theorem regular_route_free (fam : R5Inventory.Fam)
    (nonF : ∀ j, fam ≠ .f j)
    (notEven : ∀ j, fam ≠ .q6e j)
    (notZ : ∀ j, fam ≠ .z10b j) :
    Free (HeadIn route_ordinary_heads) (R5Inventory.r5Inventory.family fam) := by
  cases fam with
  | f j => exact (nonF j rfl).elim
  | q6e j => exact (notEven j rfl).elim
  | z10b j => exact (notZ j rfl).elim
  | bgate j => exact free_of_stemGrammar (bgate_grammar j) (by decide)
  | bgateSide side j => exact free_of_stemGrammar (bgateSide_grammar side j) (by decide)
  | cbp side => exact free_of_stemGrammar (cbp_grammar side) (by decide)
  | cdprime j => exact free_of_stemGrammar (cdprime_grammar j) (by decide)
  | drp j => exact free_of_stemGrammar (drp_grammar j) (by decide)
  | fan side => exact free_of_stemGrammar (fan_grammar side) (by decide)
  | fup side => exact free_of_stemGrammar (fup_grammar side) (by decide)
  | leg j => exact free_of_stemGrammar (leg_grammar j) (by decide)
  | originGate j => exact free_of_stemGrammar (originGate_grammar j) (by decide)
  | originProbeRace j => exact free_of_stemGrammar (originProbeRace_grammar j) (by decide)
  | originRetCd j => exact free_of_stemGrammar (originRetCd_grammar j) (by decide)
  | originSeal j => exact free_of_stemGrammar (originSeal_grammar j) (by decide)
  | q6d j => exact free_of_stemGrammar (q6d_grammar j) (by decide)
  | q6eStitch j => exact free_of_stemGrammar (q6eStitch_grammar j) (by decide)
  | race55 j => exact free_of_stemGrammar (race55_grammar j) (by decide)
  | ret j => exact free_of_stemGrammar (ret_grammar j) (by decide)
  | retSide side j => exact free_of_stemGrammar (retSide_grammar side j) (by decide)
  | seed => exact free_of_stemGrammar seed_grammar (by decide)

private theorem q6e_ordinary_ne (j : Fin 4)
    (i : (R5Q6Lo3Q6EStructural.sourceFamily j).Index)
    (e : Direction 3) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (l : LR) (ordinary : NotShear l) (notLaunch : l ≠ .launch) (f : Fin 4) :
    (R5Q6Lo3Q6EStructural.sourceFamily j).gen i e ≠
      some (FrozenFrames.label f (spellTM jm mu p l)) := by
  intro equal
  obtain ⟨t, owned, d, a, face, render⟩ := Q6ESourceLabels.family_face j i e _ equal
  rcases Q6ESourceLabels.base_closed t owned d a face with closed | ⟨b, rfl⟩
  · exact ordinary_closed_ne closed jm mu p l ordinary notLaunch j f render.symm
  · rw [route_side0_eq] at render
    exact ordinary_side_ne b 0 jm mu p l ordinary notLaunch j f render.symm

open Q6ESourceLabels in
private theorem route_q6_closed (g : Q6StructuralReader.Label) :
    Q6ESourceLabels.Closed (Q6StructuralSpelling.labelSpell g) := by
  cases g with
  | north port =>
    cases port <;> dsimp only [Q6StructuralSpelling.labelSpell,
      Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase]
    all_goals exact Q6ESourceLabels.Closed.of_append _ (by closed_lit)
  | guide p s port =>
    cases port <;> dsimp only [Q6StructuralSpelling.labelSpell,
      Q6StructuralSpelling.guidePortSpell]
    all_goals exact Q6ESourceLabels.Closed.of_append _ (by closed_lit)
  | _ =>
    dsimp only [Q6StructuralSpelling.labelSpell]
    first | closed_lit | exact Q6ESourceLabels.Closed.of_append _ (by closed_lit)

open Q6ESourceLabels in
private theorem route_seal_closed (port : Q6StructuralSealLN.Port) :
    Q6ESourceLabels.Closed (Q6StructuralSealLN.spell port) := by
  cases port with
  | launch => exact (Q6ESourceLabels.probeSpell_shaped _).2
  | _ =>
    dsimp only [Q6StructuralSealLN.spell, Q6StructuralSealLN.oddNamespace,
      Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.returnExit]
    first | closed_lit | exact Q6ESourceLabels.Closed.of_append _ (by closed_lit)

/-- The six original source summands are kept. In particular the PROBE
reset heads are not claimed to be prefix-separated from route heads. -/
private theorem z10_core_ordinary_ne
    (t : PhysicalTile 3 String) (ht : t ∈ Z10BStructuralCore.coreFamily.stock)
    (e : Direction 3) (a : String) (face : t e = some a)
    (jm : TdmStructuralCore.Pass) (mu p : Bool) (l : LR)
    (ordinary : NotShear l) (notReset : l ≠ .resetStart)
    (notLaunch : l ≠ .launch) (j f : Fin 4) :
    FrozenFrames.label j a ≠ FrozenFrames.label f (spellTM jm mu p l) := by
  rw [Z10BStructuralCore.coreFamily] at ht
  simp only [Family.stock_union, Finset.mem_union] at ht
  rcases ht with ht | ht | ht | ht | ht | ht
  · obtain ⟨s, b, q, source, hs, rfl⟩ :=
      (Q6StructuralOddFamily.mem_stringFamily_stock_iff t).mp ht
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp face
    exact ordinary_closed_ne (route_q6_closed g)
      jm mu p l ordinary notLaunch j f
  · obtain ⟨role, rfl, _⟩ := (Q6StructuralWorkingReset.mem_fibre_iff e a t).mp
      (Family.mem_fibre.mpr ⟨ht, face⟩)
    exact ordinary_stem_ne (P := R5StarQ6EvenStationForeign.coreE) (by decide)
      (R5StarQ6EvenStationForeign.wr_stem role e a face)
      jm mu p l ordinary notReset notLaunch j f
  · change t ∈ Q6StructuralReturn.recipe.family.stock at ht
    rw [Q6StructuralIndex.Recipe.family_stock] at ht
    obtain ⟨role, rfl⟩ := (Q6StructuralReturn.mem_stock_iff t).mp ht
    change (Q6StructuralReturn.typedFaces role e).map Q6StructuralReturn.spell =
      some a at face
    obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
    exact ordinary_stem_ne (P := R5StarQ6EvenStationForeign.coreE) (by decide)
      (R5StarQ6EvenStationForeign.return_stem port)
      jm mu p l ordinary notReset notLaunch j f
  · obtain ⟨role, rfl⟩ := (Q6StructuralSealLN.mem_stock_iff t).mp ht
    change (Q6StructuralSealLN.typedFaces role e).map Q6StructuralSealLN.spell =
      some a at face
    obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
    exact ordinary_closed_ne (route_seal_closed port)
      jm mu p l ordinary notLaunch j f
  · rcases Q6ESourceLabels.probeStation_shape t ht e a face with
      shaped | ⟨base, _, rfl⟩
    · exact ordinary_closed_ne shaped.2 jm mu p l ordinary notLaunch j f
    · rw [route_side0_eq]
      exact ordinary_side_ne base 0 jm mu p l ordinary notLaunch j f
  · exact ordinary_closed_ne (Q6ESourceLabels.reset_shaped t ht e a face).2
      jm mu p l ordinary notLaunch j f

private theorem z10_ordinary_ne (j : Fin 4)
    (t : PhysicalTile 3 String)
    (owned : t ∈ (R5Inventory.r5Inventory.family (.z10b j)).stock)
    (e : Direction 3) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (l : LR) (ordinary : NotShear l) (notReset : l ≠ .resetStart)
    (notLaunch : l ≠ .launch) (f : Fin 4) :
    t e ≠ some (FrozenFrames.label f (spellTM jm mu p l)) := by
  intro equal
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp owned
  obtain ⟨a, source, render⟩ := R5LabelOwnershipR1Z10B.installed_sound j i e _ equal
  rcases source with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ordinary_stem_ne (P := R5StarQ6EvenStationForeign.SDe) (by decide)
      (R5StarQ6EvenStationForeign.seed_stem _
        (Family.gen_mem_stock Z10BStructuralSeed.family i) _ a hi)
      jm mu p l ordinary notReset notLaunch j f render
  · exact ordinary_stem_ne (P := R5StarQ6EvenStationForeign.SDe) (by decide)
      (R5StarQ6EvenStationForeign.drop_stem _
        (Family.gen_mem_stock Z10BStructuralDrop.family i) _ a hi)
      jm mu p l ordinary notReset notLaunch j f render
  · exact z10_core_ordinary_ne _
      (Family.gen_mem_stock Z10BStructuralCore.coreFamily i) _ a hi
      jm mu p l ordinary notReset notLaunch j f render

private theorem nonF_ordinary_ne (fam : R5Inventory.Fam)
    (nonF : ∀ j, fam ≠ .f j) (t : PhysicalTile 3 String)
    (owned : t ∈ (R5Inventory.r5Inventory.family fam).stock)
    (e : Direction 3) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (l : LR) (ordinary : NotShear l) (notReset : l ≠ .resetStart)
    (notLaunch : l ≠ .launch) (f : Fin 4) :
    t e ≠ some (FrozenFrames.label f (spellTM jm mu p l)) := by
  intro equal
  by_cases even : ∃ j, fam = .q6e j
  · obtain ⟨j, rfl⟩ := even
    obtain ⟨i, rfl⟩ := Family.mem_stock.mp owned
    exact q6e_ordinary_ne j i e jm mu p l ordinary notLaunch f equal
  by_cases z : ∃ j, fam = .z10b j
  · obtain ⟨j, rfl⟩ := z
    exact z10_ordinary_ne j t owned e jm mu p l ordinary notReset notLaunch f equal
  exact regular_route_free fam nonF
    (by intro j same; exact even ⟨j, same⟩)
    (by intro j same; exact z ⟨j, same⟩)
    t owned e _ equal (route_ordinary_head jm mu p l ordinary notReset notLaunch f)

/-- This is the actual source shear wrapper; its inner LR remains arbitrary. -/
private theorem route_shear_head (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (l : LR) (k : Nat) (f : Fin 4) :
    HeadIn ["c43-r1-shear[tdm,"]
      (FrozenFrames.label f (spellTM jm mu p (.shear l k))) := by
  apply HeadIn.append
  apply HeadIn.of_stemIn
  change StemIn ["c43-r1-shear[tdm,"]
    (FamilyF0TdmStructural.shearSpelling (spellTM jm mu p l) k)
  dsimp only [FamilyF0TdmStructural.shearSpelling]
  repeat (first | apply StemIn.append | exact StemIn.lit (by simp))

private theorem route_shear_station_head (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (l : LR) (k : Nat) (f : Fin 4) :
    HeadIn R5StarTdmStationRegistration.StationNamespace.heads
      (FrozenFrames.label f (spellTM jm mu p (.shear l k))) :=
  headIn_mono (route_shear_head jm mu p l k f) (by
    intro h hh
    have : h = "c43-r1-shear[tdm," := List.mem_singleton.mp hh
    subst h
    decide)

private theorem q6e_shear_ne (j : Fin 4)
    (i : (R5Q6Lo3Q6EStructural.sourceFamily j).Index)
    (e : Direction 3) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (l : LR) (k : Nat) (f : Fin 4) :
    (R5Q6Lo3Q6EStructural.sourceFamily j).gen i e ≠
      some (FrozenFrames.label f (spellTM jm mu p (.shear l k))) := by
  intro equal
  obtain ⟨head, member, tail, shape⟩ := Q6ESourceLabels.family_stem j i e _ equal
  have all : ∀ h ∈ Q6ESourceLabels.stemsC,
      Sep (String.ofList h) ["c43-r1-shear[tdm,"] := by decide
  exact not_headIn_of_sep (all head member)
    (by rw [← shape]; exact route_shear_head jm mu p l k f)

private theorem nonF_shear_ne (fam : R5Inventory.Fam)
    (nonF : ∀ j, fam ≠ .f j) (t : PhysicalTile 3 String)
    (owned : t ∈ (R5Inventory.r5Inventory.family fam).stock)
    (e : Direction 3) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (l : LR) (k : Nat) (f : Fin 4) :
    t e ≠ some (FrozenFrames.label f (spellTM jm mu p (.shear l k))) := by
  intro equal
  by_cases even : ∃ j, fam = .q6e j
  · obtain ⟨j, rfl⟩ := even
    obtain ⟨i, rfl⟩ := Family.mem_stock.mp owned
    exact q6e_shear_ne j i e jm mu p l k f equal
  by_cases z : ∃ j, fam = .z10b j
  · obtain ⟨j, rfl⟩ := z
    exact R5StarTdmStationRegistration.StationNamespace.Z10B.installed j
      t owned e _ equal (route_shear_station_head jm mu p l k f)
  exact R5StarTdmStationRegistration.StationNamespace.regular_free fam nonF
    (by intro j same; exact even ⟨j, same⟩)
    (by intro j same; exact z ⟨j, same⟩)
    t owned e _ equal (route_shear_station_head jm mu p l k f)

/-- Source exclusion at the actual incoming face of an emitted route entry.
The final whole-stock theorem handles reset by the accepted reset inverse. -/
theorem nonF_route_ne (fam : R5Inventory.Fam)
    (nonF : ∀ j, fam ≠ .f j) (t : PhysicalTile 3 String)
    (ht : t ∈ (R5Inventory.r5Inventory.family fam).stock)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE)
    (notReset : inLabR en ≠ .resetStart) (f : Fin 4) :
    t (R5StarTrvStationOrient.rot f en.ind) ≠
      some (FrozenFrames.label f (spellTM jm mu p (inLabR en))) := by
  by_cases ordinary : NotShear (inLabR en)
  · exact nonF_ordinary_ne fam nonF t ht _ jm mu p (inLabR en)
      ordinary notReset (actual_not_launch en hen) f
  cases label : inLabR en with
  | shear l k =>
    simpa only [label] using nonF_shear_ne fam nonF t ht
      (R5StarTrvStationOrient.rot f en.ind) jm mu p l k f
  | missing =>
    have impossible : False := by
      simpa only [label, Shallow] using actual_shallow en hen
    exact impossible.elim
  | _ => exact (ordinary (by simp only [label, NotShear])).elim

private theorem seam_shear_label_ne (side : Fin 4) (q : Bool)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (l : LR) (k : Nat) (f : Fin 4) :
    P5ForkReplacementDesign.seamLabel side q ≠
      FrozenFrames.label f (spellTM jm mu p (.shear l k)) := by
  intro same
  obtain ⟨head, member, hprefix⟩ := P5TOwnClass.seam_headIn side q
  have source := stemIn_of_prefix member hprefix
  have incoming := route_shear_head jm mu p l k f
  rw [← same] at incoming
  exact not_headIn_of_stemIn
    (by decide : ∀ h ∈ P5TOwnClass.HP5, Sep h ["c43-r1-shear[tdm,"])
    source incoming

/-- The P5 output is already physically framed at frame 2 and side j+2.
Every other face remains the exact original framed Z10B fork face. -/
theorem seam_route_ne (j : Fin 4) (q : Bool)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE)
    (notReset : inLabR en ≠ .resetStart) (f : Fin 4) :
    P5SeamRepair.seamFork j q (R5StarTrvStationOrient.rot f en.ind) ≠
      some (FrozenFrames.label f (spellTM jm mu p (inLabR en))) := by
  intro face
  by_cases output : R5StarTrvStationOrient.rot f en.ind =
      P5ForkReplacementDesign.outputDir j
  · rw [output, P5SeamRepair.seamFork_output] at face
    have same := Option.some.inj face
    by_cases ordinary : NotShear (inLabR en)
    · change FrozenFrames.label 2
        (SourceSpell.side (Race55Source.baseSpell (.resetTerminal q)) (j + 2)) =
          FrozenFrames.label f (spellTM jm mu p (inLabR en)) at same
      exact ordinary_side_ne (Race55Source.baseSpell (.resetTerminal q)) (j + 2)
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
  · rw [P5SeamRepair.seamFork_off_output j q _ output] at face
    have old : P5ForkReplacementDesign.oldFork j q ∈
        (R5Inventory.r5Inventory.family (.z10b j)).stock := by
      change P5ForkReplacementDesign.oldFork j q ∈
        (FrozenFrames.family j Z10BStructural.base).stock
      exact P5SeamRepair.oldFork_mem_framed_base j q
    exact nonF_route_ne (.z10b j) (by intro k h; cases h)
      (P5ForkReplacementDesign.oldFork j q) old jm mu p en hen notReset f face

end Tile.Section4.Round3.R5StarTdmRouteRegistration

namespace Tile.Section4.Round3.R5StarTdmRouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5Lift1RouteJ (LR)
open R5TdnRouteJ (EntR inLabR)
open R5StarTdmRouteRef (spellTM rTileM)

attribute [local irreducible] Inventory.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairLabels.oldStock

/-- Invert the original five F components at the actual receiving face. -/
private theorem f_route_component (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (FamilyF0Structural.family j).stock)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE) (f : Fin 4)
    (face : t (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellTM jm mu p (inLabR en)))) :
    ∃ u ∈ TdmStructuralPassFamily.componentFamily.stock,
      t = FrozenFrames.tile j u := by
  rw [DelayDepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [DelayDepositTravelBoundary.component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact (trv_route_apart u hu jm mu p en hen f j face).elim
  · exact (dly_component_route_ne j t ht jm mu p en hen f face).elim
  · change t ∈ (((LiftCopyR5Family.lftFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) j).lift FamilyF0TaggedCore.render).stock at ht
    rw [R5StarTdmStationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact (lft_route_apart u hu jm mu p en hen f j face).elim
  · change t ∈ (((TdmStructuralPassFamily.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) j).lift FamilyF0TaggedCore.render).stock at ht
    rw [R5StarTdmStationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨u, hu, rfl⟩
  · change t ∈ (((FamilyF0TdnStructural.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) j).lift FamilyF0TaggedCore.render).stock at ht
    rw [R5StarTdmStationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact (tdn_route_apart u hu jm mu p en hen f j face).elim

private theorem u0_route_component (t : PhysicalTile 3 String)
    (ht : t ∈ R5Inventory.r5Inventory.stock)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE)
    (notReset : inLabR en ≠ .resetStart) (f : Fin 4)
    (face : t (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellTM jm mu p (inLabR en)))) :
    ∃ j u, u ∈ TdmStructuralPassFamily.componentFamily.stock ∧
      t = FrozenFrames.tile j u := by
  obtain ⟨fam, owned⟩ :=
    (Inventory.mem_stock (I := R5Inventory.r5Inventory) (t := t)).mp ht
  rcases DelayDepositOldBoundary.nonF_or_F fam with nonF | ⟨j, rfl⟩
  · exact (nonF_route_ne fam
      (by intro j equal; cases equal; exact nonF)
      t owned jm mu p en hen notReset f face).elim
  · obtain ⟨u, hu, equal⟩ := f_route_component j t owned jm mu p en hen f face
    exact ⟨j, u, hu, equal⟩

private theorem u5_route_component (t : PhysicalTile 3 String)
    (ht : t ∈ P5SeamRepair.r5InventorySeam.stock)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE)
    (notReset : inLabR en ≠ .resetStart) (f : Fin 4)
    (face : t (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellTM jm mu p (inLabR en)))) :
    ∃ j u, u ∈ TdmStructuralPassFamily.componentFamily.stock ∧
      t = FrozenFrames.tile j u := by
  rcases (P5SeamRepair.mem_r5InventorySeam_stock_iff t).mp ht with
      ⟨old, _⟩ | ⟨j, q, _, rfl⟩
  · exact u0_route_component t old jm mu p en hen notReset f face
  · exact (seam_route_ne j q jm mu p en hen notReset f face).elim

/-- Ownership is derived from the complete repaired stock.
The fresh-label branch obtains its old face from the original route factory. -/
private theorem star_route_component (t : PhysicalTile 3 String)
    (ht : t ∈ DelayDepositRepairStock.starInventory.stock)
    (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (en : EntR) (hen : en ∈ actualE)
    (notReset : inLabR en ≠ .resetStart) (f : Fin 4)
    (face : t (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellTM jm mu p (inLabR en)))) :
    ∃ j u, u ∈ TdmStructuralPassFamily.componentFamily.stock ∧
      t = FrozenFrames.tile j u := by
  rcases (DelayDepositRepairStock.mem_star_iff t).mp ht with ⟨prior, _⟩ | new
  · exact u5_route_component t prior jm mu p en hen notReset f face
  · exact (N_route_ne t new jm mu p en hen f face).elim

/-- Whole-inventory inverse for an actual original route receiving entry.
Every field of the actual same tile is recovered. -/
theorem star_route (en : EntR) (hen : en ∈ actualE)
    (jm : TdmStructuralCore.Pass) (mu p : Bool) (f : Fin 4)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (face : u (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellTM jm mu p (inLabR en)))) :
    u = FrozenFrames.tile f (rTileM jm mu p en) := by
  by_cases reset : inLabR en = .resetStart
  · exact star_route_reset u hu jm mu p en hen reset f face
  · obtain ⟨j, t, ht, rfl⟩ :=
      star_route_component u hu jm mu p en hen reset f face
    exact component_route t ht jm mu p en hen f j face

end Tile.Section4.Round3.R5StarTdmRouteRegistration

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.star_route
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.route_same
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.component_route
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.star_route

namespace Tile.Section4.Round3.R5StarTdmRouteRegistration
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Section4.U4
open TdmStructuralCore (Pass)
open R5StarOutgoingSource R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarSeamLifts
attribute [local irreducible] Inventory.stock Family.stock P5SeamRepair.r5InventorySeam
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  DelayDepositRepairLabels.oldStock DelayDepositRepairLabels.M
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every original TDM route ordinal, including all three terminal
handoffs, preserves its original registered source and full child tile. -/
theorem raw_tdm_route_node {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (R5StarBirthStep.prevOf T c hc a ha).source=.outgoing r)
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
    · exact raw_tdm_terminal_delay_node T c hc a ha parent r registered word j mu p source last early

/-- Complete original TDM route parent registration. Only the original
raw skeleton, strict earlier Tower parent and actual source are inputs. -/
theorem raw_tdm_route_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (R5StarBirthStep.prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (mu p : Bool) (source : r.source=.tdmRoute word j mu p) :
    Admitted raw c (R5StarBirthStep.prevOf T c hc) := by
  obtain ⟨after,successor,ref,parentEq,none,node⟩ :=
    raw_tdm_route_node T c hc a ha parent r registered word j mu p source
  have binding := (R5StarBirthStep.prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (R5StarBirthStep.prevOf T c hc) parent (.outgoing after) node.symm
    (R5StarSeamLifts.outgoing_none_bound after c ref none) trivial ?_ ?_ ?_
  · change after.parent=.birth (history.rank a)
    exact parentEq.trans binding.1
  · rw [registered]
    exact AuthSourceEdge.outgoing r after successor
  · intro d hd
    cases hd

end Tile.Section4.Round3.R5StarTdmRouteRegistration

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.raw_tdm_route_node
#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.raw_tdm_route_admitted
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.raw_tdm_route_node
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.raw_tdm_route_admitted

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.route_ordinary_heads

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.regular_route_free
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.regular_route_free

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.first_tdm_target
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.first_tdm_target

#check @Tile.Section4.Round3.R5StarTdmRouteRegistration.first_delay_target
#print axioms Tile.Section4.Round3.R5StarTdmRouteRegistration.first_delay_target
