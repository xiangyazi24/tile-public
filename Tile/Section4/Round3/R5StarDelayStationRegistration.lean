/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarDelayIdleRegistration
import Tile.Section4.U4.DelayStructuralGuideSpelling

/-! Registration of the original DELAY station. Native north/guide
receivers are identified by the source serializer and actual receiving
face. The first-LU launch exception remains separate; original blockers
and handoffs come from the raw history and earlier Tower. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarDelayStationRegistration
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4 DelayStructuralControl DelayStructuralCore
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep R5StarOutgoingSource R5StarSeamLifts
noncomputable section
attribute [local irreducible] DelayDepositRepairLabels.M

/-- Exactly the two source constructors of private station wires. -/
private def StationWire : Label → Prop
  | .north .. | .guide .. => True
  | _ => False
/-- Real external LO3 senders are retained; their receiving zm case is
already covered by the checked full-star launch fibre. -/
private abbrev NotLaunch (g : Label) : Prop :=
  ∀mu p s,g≠.north mu (.lo p s 3)
private def Away (s : String) : Prop :=
  ∀g,StationWire g→NotLaunch g→∀r j : Fin 4,
    DelayDepositRepairLabels.boundaryRendered g r≠SourceSpell.frame s j
private abbrev TileAway (t : PhysicalTile 3 String) : Prop :=∀e l,t e=some l→Away l

private theorem close_mode (s t : String) : s++"]~"++t=(s++"]")++"~"++t :=
  congrArg (fun a=>a++t) (show s++"]"++"~"=s++("]"++"~") from String.append_assoc).symm

private theorem mode_parts (g : Label) (wire : StationWire g) :
    ∃stem mu,DelayStructuralSpelling.spell g=stem++"~"++DelayStructuralWestSpelling.modeSpell mu := by
  cases g with
  | north mu port => exact ⟨_,mu,rfl⟩
  | guide mu p state port =>
    cases port with
    | entrance => exact ⟨_,mu,close_mode
        ("c43-r1-guide-in["++DelayStructuralWestSpelling.paritySpell p++","++stateName state) _⟩
    | edge i => exact ⟨_,mu,close_mode
        ("c43-r1-edge[guide,"++DelayStructuralWestSpelling.paritySpell p++","++stateName state++","++toString i.val) _⟩
    | fork => exact ⟨_,mu,close_mode
        ("c43-r1-guide-fork["++DelayStructuralWestSpelling.paritySpell p++","++stateName state) _⟩
  | _ => cases wire
private theorem query_frame (g : Label) (wire : StationWire g) (r : Fin 4) :
    DelayDepositRepairLabels.boundaryRendered g r=SourceSpell.frame (DelayStructuralSpelling.spell g) r := by
  cases g with
  | north mu port | guide mu p state port =>
    simp only [DelayDepositRepairLabels.boundaryRendered,FrameAction.standard_rotLabel,
      FamilyF0DelayTagged.taggedSpell]
    change FamilyF0DelayTagged.render (_, (0 : Fin 4)+r)=_
    rw [zero_add]
    exact DelayDepositP5Boundary.render_eq_frame _ r
  | _ => cases wire
private theorem closed_apart (s : String) (closed : SourceLabelGrammar.Closed s) : Away s := by
  intro g wire launch r j
  obtain ⟨stem,mu,eq⟩:=mode_parts g wire
  rw [query_frame g wire r,eq,←DelayDepositP5Boundary.render_eq_frame]
  exact DelayDepositP5Boundary.mode_ne_closed stem mu s closed r j
private theorem side_apart (s : String) (side : Fin 4) : Away (SourceSpell.side s side) := by
  intro g wire launch r j
  obtain ⟨stem,mu,eq⟩:=mode_parts g wire
  rw [query_frame g wire r,eq,←DelayDepositP5Boundary.render_eq_frame]
  exact DelayDepositP5Boundary.mode_ne_side stem mu s r j side
private theorem source_query (g : Label) (wire : StationWire g) (e : Direction 3) :
    DelayStructuralFrameExclusion.InternalReceiverQuery e g := by
  cases g with
  | north mu port => exact .north e mu port
  | guide mu p state port => exact .guide e mu p state port
  | _ => cases wire

private theorem dly_preimage (a g : Label) (wire : StationWire g) (j r : Fin 4)
    (equal : DelayDepositRepairLabels.boundaryRendered a j=DelayDepositRepairLabels.boundaryRendered g r) :
    a=g ∧ j=r := by
  have rendered : FamilyF0DelayTagged.render
      ((FamilyF0DelayTagged.taggedSpell a).1,(FamilyF0DelayTagged.taggedSpell a).2+j)=
    FamilyF0DelayTagged.render
      ((FamilyF0DelayTagged.taggedSpell g).1,(FamilyF0DelayTagged.taggedSpell g).2+r) := equal
  obtain ⟨base,frame⟩:=DelayDepositRepairLabels.render_no_at_injective _ _ _ _
    (DelayDepositSignature.noAt_taggedSpell a) (DelayDepositSignature.noAt_taggedSpell g) rendered
  have right : (FamilyF0DelayTagged.taggedSpell g).1=DelayStructuralSpelling.spell g := by
    cases g <;> try cases wire
    all_goals rfl
  rw [right] at base
  have notGate : ∀mu p,a≠.gate mu p := by
    intro mu p eq
    subst a
    have closed : SourceLabelGrammar.Closed (FamilyF0DelayTagged.gateBase mu p) := by
      unfold FamilyF0DelayTagged.gateBase
      rw [show (",3]]]" : String)=",3]]"++"]" from rfl,←String.append_assoc]
      exact DelayDepositP5Boundary.append_closed _
    obtain ⟨stem,nu,eq⟩:=mode_parts g wire
    simp only [FamilyF0DelayTagged.taggedSpell,Prod.fst] at base
    rw [eq] at base
    exact DelayDepositP5Boundary.mode_ne_closed stem nu _ closed 0 0
      (by simpa only [DelayDepositP5Boundary.render_eq_frame] using
        congrArg (fun s=>SourceSpell.frame s 0) base.symm)
  have left : (FamilyF0DelayTagged.taggedSpell a).1=DelayStructuralSpelling.spell a := by
    cases a <;> try rfl
    exact False.elim (notGate _ _ rfl)
  rw [left] at base
  have typed : a=g := by
    cases g with
    | north mu port => exact DelayStructuralNorthSpellingInj.north_preimage a mu port base
    | guide mu p state port => exact DelayStructuralGuideSpelling.guide_preimage a mu p state port base
    | _ => cases wire
  subst a
  refine ⟨rfl,?_⟩
  cases g <;> try cases wire
  all_goals simpa only [FamilyF0DelayTagged.taggedSpell,Prod.snd,zero_add] using frame

private theorem dly_fibre (g : Label) (wire : StationWire g) (j r : Fin 4)
    (e : Direction 3) (t : PhysicalTile 3 String) :
    t∈(DelayDepositFBoundary.dlyComponent j).fibre ((FrameAction.standard String).rotDir r e)
      (some (DelayDepositRepairLabels.boundaryRendered g r)) ↔
    j=r ∧ ∃u∈DelayStructuralInventory.delayFamily.fibre e (some g),
      DelayDepositFBoundary.dlyRenderedTile r u=t := by
  constructor
  · intro member
    obtain ⟨stock,face⟩:=Family.mem_fibre.mp member
    obtain ⟨u,owned,rfl⟩:=(DelayDepositFBoundary.dlyComponent_mem j t).mp stock
    rw [DelayDepositFBoundary.dlyRenderedTile_face] at face
    obtain ⟨a,native,equal⟩:=Option.map_eq_some_iff.mp face
    obtain ⟨rfl,rfl⟩:=dly_preimage a g wire j r equal
    simp only [Equiv.symm_apply_apply] at native
    exact ⟨rfl,u,Family.mem_fibre.mpr ⟨owned,native⟩,rfl⟩
  · rintro ⟨rfl,u,owned,rfl⟩
    obtain ⟨stock,face⟩:=Family.mem_fibre.mp owned
    refine Family.mem_fibre.mpr ⟨(DelayDepositFBoundary.dlyComponent_mem j _).mpr ⟨u,stock,rfl⟩,?_⟩
    simp only [DelayDepositFBoundary.dlyRenderedTile_face,Equiv.symm_apply_apply,face,Option.map_some]

private theorem has_tilde (g : Label) (wire : StationWire g) :
    '~'∈(DelayStructuralSpelling.spell g).toList := by
  obtain ⟨stem,mu,eq⟩:=mode_parts g wire
  rw [eq]
  simp only [String.toList_append,List.mem_append]
  exact Or.inl (Or.inr (by decide))
private theorem state_has_Y (s : DState) : 'Y'∈(DelayStructuralControl.stateName s).toList := by
  obtain ⟨tail,eq⟩:=R5StarTdmComponentOrient.delay_name_head s
  rw [eq,String.toList_append]
  exact List.mem_append_left _ (by decide)
private theorem source_state_has_Y (p : Parity) (s : DState) :
    'Y'∈(DelayStructuralControl.sourceStateName p s).toList := by
  rw [R5DelayFieldGrammar.sourceStateName_eq]
  simp only [String.toList_append,List.mem_append]
  exact Or.inr (state_has_Y s)
private theorem transition_has_Y (tr : Transition) :
    'Y'∈(DelayStructuralNorthSpelling.transitionTuple tr).toList := by
  unfold DelayStructuralNorthSpelling.transitionTuple
  simp only [String.toList_append,List.mem_append]
  aesop (add safe source_state_has_Y)
private theorem has_Y (g : Label) (wire : StationWire g) : 'Y'∈(DelayStructuralSpelling.spell g).toList := by
  cases g with
  | north mu port =>
    cases port <;> dsimp only [DelayStructuralSpelling.spell,DelayStructuralNorthSpelling.spell,
      DelayStructuralNorthSpelling.portSpell,DelayStructuralNorthSpelling.northBase]
    all_goals simp only [String.toList_append,List.mem_append]
    all_goals aesop (add safe [source_state_has_Y,transition_has_Y])
  | guide mu p state port =>
    cases port <;> dsimp only [DelayStructuralSpelling.spell,DelayStructuralNorthSpelling.guidePortSpell]
    all_goals simp only [String.toList_append,List.mem_append]
    all_goals aesop (add safe state_has_Y)
  | _ => cases wire

private theorem noY_nat (n : Nat) : 'Y'∉(toString n).toList := by
  intro h
  have d:=R5SpellFaithful.digits_isDigit n 'Y' (by simpa using h)
  contradiction
private theorem noTilde_nat (n : Nat) : '~'∉(toString n).toList := by
  intro h
  have d:=R5SpellFaithful.digits_isDigit n '~' (by simpa using h)
  exact (by decide : ('~' : Char).isDigit≠true) d
private theorem noY_frame (s : String) (hs : 'Y'∉s.toList) (j : Fin 4) :
    'Y'∉(FrozenFrames.label j s).toList := by
  unfold FrozenFrames.label FrozenFrames.suffix
  split_ifs
  · simpa using hs
  · simp only [String.toList_append,List.mem_append,not_or]
    exact ⟨hs,⟨by decide,noY_nat j.val⟩⟩
private theorem noTilde_frame (s : String) (hs : '~'∉s.toList) (j : Fin 4) :
    '~'∉(FrozenFrames.label j s).toList := by
  unfold FrozenFrames.label FrozenFrames.suffix
  split_ifs
  · simpa using hs
  · simp only [String.toList_append,List.mem_append,not_or]
    exact ⟨hs,⟨by decide,noTilde_nat j.val⟩⟩
private theorem noY_apart (s : String) (hs : 'Y'∉s.toList) : Away s := by
  intro g wire launch r j equal
  have query : 'Y'∈(DelayDepositRepairLabels.boundaryRendered g r).toList := by
    rw [query_frame g wire r,SourceSpell.frame,SourceSpell.suffix,String.toList_append]
    exact List.mem_append_left _ (has_Y g wire)
  apply noY_frame s hs j
  rw [DelayDepositP5Boundary.frozen_eq_frame,←equal]
  exact query
private theorem noTilde_apart (s : String) (hs : '~'∉s.toList) : Away s := by
  intro g wire launch r j equal
  have query : '~'∈(DelayDepositRepairLabels.boundaryRendered g r).toList := by
    rw [query_frame g wire r,SourceSpell.frame,SourceSpell.suffix,String.toList_append]
    exact List.mem_append_left _ (has_tilde g wire)
  apply noTilde_frame s hs j
  rw [DelayDepositP5Boundary.frozen_eq_frame,←equal]
  exact query
private theorem lft_source_apart (t : PhysicalTile 3 String)
    (owned : t∈LiftCopyR5Family.lftFamily.stock) : TileAway t := by
  intro e l face
  obtain ⟨d,oriented,_⟩:=R5StarLftCopyGrammar.lftFamily_oriented t owned
  have receiving : ∃d,R5StarLftCopyGrammar.RecvLft l d := by
    by_cases same : e=d
    · subst e;exact ⟨_,oriented.1 l face⟩
    · exact ⟨_,oriented.2 e l face same⟩
  obtain ⟨d,hr⟩:=receiving
  exact noY_apart l (R5StarTdmCrossOrient.LftClean.receiving 'Y' (Or.inr rfl) hr)
private theorem tdn_source_apart (t : PhysicalTile 3 String)
    (owned : t∈FamilyF0TdnStructural.componentFamily.stock) : TileAway t := by
  intro e l face
  obtain ⟨d,oriented,_⟩:=R5StarTdnComponentOrient.tdn_oriented t owned
  have receiving : ∃d,R5StarTdnComponentOrient.RecvTdn l d := by
    by_cases same : e=d
    · subst e;exact ⟨_,oriented.1 l face⟩
    · exact ⟨_,oriented.2 e l face same⟩
  obtain ⟨d,hr⟩:=receiving
  exact noTilde_apart l (R5StarTdmCrossOrient.tdn_no_tilde hr)
private theorem lft_empty (j r : Fin 4) (g : Label) (wire : StationWire g) (launch : NotLaunch g)
    (e : Direction 3) :
    (DelayDepositLiftBoundary.lftComponent j).fibre e
      (some (DelayDepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Family.mem_fibre.mp member
  rw [R5StarLft1ComponentOrient.lft_component_stock] at stock
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp stock
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨l,hl,equal⟩:=Option.map_eq_some_iff.mp face
  exact lft_source_apart u hu _ l hl g wire launch r j
    (by simpa only [DelayDepositP5Boundary.frozen_eq_frame] using equal.symm)
private theorem tdn_empty (j r : Fin 4) (g : Label) (wire : StationWire g) (launch : NotLaunch g)
    (e : Direction 3) :
    (DelayDepositTdnBoundary.tdnComponent j).fibre e
      (some (DelayDepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Family.mem_fibre.mp member
  rw [R5StarTdnComponentOrient.tdn_component_stock] at stock
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp stock
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨l,hl,equal⟩:=Option.map_eq_some_iff.mp face
  exact tdn_source_apart u hu _ l hl g wire launch r j
    (by simpa only [DelayDepositP5Boundary.frozen_eq_frame] using equal.symm)

/-- Literal heads of the original station serializer, before arbitrary
state/transition/index/mode/frame suffixes. LO/LN and guide heads retain
the DLY field that distinguishes their genuine shared prefixes. -/
private def heads : List String :=
  ["c43-r1-north[north17[base,lo[e,e:kDLY.","c43-r1-north[north17[base,lo[o,o:kDLY.",
   "c43-r1-north[north17[base,ln[e,e:kDLY.","c43-r1-north[north17[base,ln[o,o:kDLY.",
   "c43-r1-north[north17[base,bi[","c43-r1-north[north17[base,cp[",
   "c43-r1-north[north17[base,branch[","c43-r1-north[north17[base,q[",
   "c43-r1-north[north17[base,d[","c43-r1-north[north17[base,sa[",
   "c43-r1-north[north17[base,store[","c43-r1-north[north17[base,np[",
   "c43-r1-north[north17[base,even-jog[","c43-r1-north[north17[base,even-drop[",
   "c43-r1-north[north17[base,odd-repair[","c43-r1-north[north17[base,return[",
   "c43-r1-north[north17[bridge,",
   "c43-r1-guide-in[e,DLY.","c43-r1-guide-in[o,DLY.",
   "c43-r1-edge[guide,e,DLY.","c43-r1-edge[guide,o,DLY.",
   "c43-r1-guide-fork[e,DLY.","c43-r1-guide-fork[o,DLY."]
private theorem head_start (h : String) (member : h∈heads) : OwnedCore.HeadIn heads h :=
  ⟨h,member,List.prefix_refl _⟩
attribute [local irreducible] OwnedCore.HeadIn
private theorem north_base_head (tag tail : String)
    (member : "c43-r1-north[north17[base,"++tag∈heads) :
    OwnedCore.HeadIn heads (DelayStructuralNorthSpelling.northBase (tag++tail)) := by
  have h : OwnedCore.HeadIn heads
      (("c43-r1-north[north17[base,"++tag)++tail++"]]") :=
    ((head_start ("c43-r1-north[north17[base,"++tag) member).append tail).append "]]"
  change OwnedCore.HeadIn heads ("c43-r1-north[north17[base,"++(tag++tail)++"]]")
  simpa only [String.append_assoc] using h

private theorem named_head (lead : String) (s : DState) (member : lead++"DLY."∈heads) :
    OwnedCore.HeadIn heads (lead++stateName s) := by
  obtain ⟨tail,eq⟩:=R5StarTdmComponentOrient.delay_name_head s
  have h := (head_start (lead++"DLY.") member).append tail
  rw [eq]
  simpa only [String.append_assoc] using h

private theorem north_lo_head (p : Parity) (s : DState) (n : Nat) :
    OwnedCore.HeadIn heads (DelayStructuralNorthSpelling.portSpell (.lo p s n)) := by
  cases p with
  | even =>
    have h := ((((named_head "c43-r1-north[north17[base,lo[e,e:k" s (by change "c43-r1-north[north17[base,lo[e,e:kDLY."∈heads; exact List.mem_cons_self)).append ",").append (toString n)).append "]").append "]]"
    change OwnedCore.HeadIn heads
      ("c43-r1-north[north17[base,"++("lo["++"e"++","++("e"++":k"++stateName s)++","++toString n++"]")++"]]")
    simp only [←String.append_assoc]
    rw [show "c43-r1-north[north17[base,"++"lo["++"e"++","++"e"++":k"=
      "c43-r1-north[north17[base,lo[e,e:k" from by decide +kernel]
    exact h
  | odd =>
    have h := ((((named_head "c43-r1-north[north17[base,lo[o,o:k" s (by change "c43-r1-north[north17[base,lo[o,o:kDLY."∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_self))).append ",").append (toString n)).append "]").append "]]"
    change OwnedCore.HeadIn heads
      ("c43-r1-north[north17[base,"++("lo["++"o"++","++("o"++":k"++stateName s)++","++toString n++"]")++"]]")
    simp only [←String.append_assoc]
    rw [show "c43-r1-north[north17[base,"++"lo["++"o"++","++"o"++":k"=
      "c43-r1-north[north17[base,lo[o,o:k" from by decide +kernel]
    exact h
private theorem north_ln_head (p : Parity) (s : DState) (n : Fin 2) :
    OwnedCore.HeadIn heads (DelayStructuralNorthSpelling.portSpell (.ln p s n)) := by
  cases p with
  | even =>
    have h := ((((named_head "c43-r1-north[north17[base,ln[e,e:k" s (by change "c43-r1-north[north17[base,ln[e,e:kDLY."∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))).append ",").append (toString n.val)).append "]").append "]]"
    change OwnedCore.HeadIn heads
      ("c43-r1-north[north17[base,"++("ln["++"e"++","++("e"++":k"++stateName s)++","++toString n.val++"]")++"]]")
    simp only [←String.append_assoc]
    rw [show "c43-r1-north[north17[base,"++"ln["++"e"++","++"e"++":k"=
      "c43-r1-north[north17[base,ln[e,e:k" from by decide +kernel]
    exact h
  | odd =>
    have h := ((((named_head "c43-r1-north[north17[base,ln[o,o:k" s (by change "c43-r1-north[north17[base,ln[o,o:kDLY."∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))).append ",").append (toString n.val)).append "]").append "]]"
    change OwnedCore.HeadIn heads
      ("c43-r1-north[north17[base,"++("ln["++"o"++","++("o"++":k"++stateName s)++","++toString n.val++"]")++"]]")
    simp only [←String.append_assoc]
    rw [show "c43-r1-north[north17[base,"++"ln["++"o"++","++"o"++":k"=
      "c43-r1-north[north17[base,ln[o,o:k" from by decide +kernel]
    exact h
private theorem north_flat4 (tag a b c d : String)
    (h : OwnedCore.HeadIn heads (DelayStructuralNorthSpelling.northBase (tag++(a++b++c++d)))) :
    OwnedCore.HeadIn heads (DelayStructuralNorthSpelling.northBase (tag++a++b++c++d)) := by
  have eq : tag++(a++b++c++d)=tag++a++b++c++d := by simp only [String.append_assoc]
  exact (congrArg (fun x=>OwnedCore.HeadIn heads (DelayStructuralNorthSpelling.northBase x)) eq).mp h
private theorem north_flat6 (tag a b c d e f : String)
    (h : OwnedCore.HeadIn heads (DelayStructuralNorthSpelling.northBase (tag++(a++b++c++d++e++f)))) :
    OwnedCore.HeadIn heads (DelayStructuralNorthSpelling.northBase (tag++a++b++c++d++e++f)) := by
  have eq : tag++(a++b++c++d++e++f)=tag++a++b++c++d++e++f := by simp only [String.append_assoc]
  exact (congrArg (fun x=>OwnedCore.HeadIn heads (DelayStructuralNorthSpelling.northBase x)) eq).mp h
private theorem head_tail2 (a b c : String)
    (h : OwnedCore.HeadIn heads (a++(b++c))) : OwnedCore.HeadIn heads (a++b++c) :=
  (congrArg (OwnedCore.HeadIn heads) (show a++b++c=a++(b++c) from String.append_assoc)).mpr h
private theorem head_tail4 (a b c d e : String)
    (h : OwnedCore.HeadIn heads (a++(b++c++d++e))) :
    OwnedCore.HeadIn heads (a++b++c++d++e) := by
  have eq : a++(b++c++d++e)=a++b++c++d++e := by simp only [String.append_assoc]
  exact (congrArg (OwnedCore.HeadIn heads) eq).mp h
private theorem north_head (mu : Mode) (port : NorthPort) :
    OwnedCore.HeadIn heads (DelayStructuralNorthSpelling.spell mu port) := by
  apply OwnedCore.HeadIn.append
  apply OwnedCore.HeadIn.append
  cases port with
  | lo p s n => exact north_lo_head p s n
  | ln p s n => exact north_ln_head p s n
  | bi p s =>
    have h := north_base_head "bi[" (DelayStructuralWestSpelling.paritySpell p++","++sourceStateName p s++"]") (by change "c43-r1-north[north17[base,bi["∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
    exact north_flat4 _ _ _ _ _ h
  | cp p s =>
    have h := north_base_head "cp[" (DelayStructuralWestSpelling.paritySpell p++","++sourceStateName p s++"]") (by change "c43-r1-north[north17[base,cp["∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
    exact north_flat4 _ _ _ _ _ h
  | branch p s b =>
    have h := north_base_head "branch[" (DelayStructuralWestSpelling.paritySpell p++","++sourceStateName p s++","++DelayStructuralWestSpelling.bitSpell b++"]") (by change "c43-r1-north[north17[base,branch["∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
    exact north_flat6 _ _ _ _ _ _ _ h
  | q p s b =>
    have h := north_base_head "q[" (DelayStructuralWestSpelling.paritySpell p++","++sourceStateName p s++","++DelayStructuralWestSpelling.bitSpell b++"]") (by change "c43-r1-north[north17[base,q["∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
    exact north_flat6 _ _ _ _ _ _ _ h
  | d p s b =>
    have h := north_base_head "d[" (DelayStructuralWestSpelling.paritySpell p++","++sourceStateName p s++","++DelayStructuralWestSpelling.bitSpell b++"]") (by change "c43-r1-north[north17[base,d["∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))
    exact north_flat6 _ _ _ _ _ _ _ h
  | sa p s b =>
    have h := north_base_head "sa[" (DelayStructuralWestSpelling.paritySpell p++","++sourceStateName p s++","++DelayStructuralWestSpelling.bitSpell b++"]") (by change "c43-r1-north[north17[base,sa["∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
    exact north_flat6 _ _ _ _ _ _ _ h
  | store tr e =>
    have h := north_base_head "store[" (DelayStructuralNorthSpelling.transitionTuple tr++","++DelayStructuralNorthSpelling.storeEdgeSpell e++"]") (by change "c43-r1-north[north17[base,store["∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
    exact north_flat4 _ _ _ _ _ h
  | northPath tr n =>
    have h := north_base_head "np[" (DelayStructuralNorthSpelling.transitionTuple tr++","++toString n++"]") (by change "c43-r1-north[north17[base,np["∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))
    exact north_flat4 _ _ _ _ _ h
  | evenJog tr n =>
    have h := north_base_head "even-jog[" (DelayStructuralNorthSpelling.transitionTuple tr++","++toString n.val++"]") (by change "c43-r1-north[north17[base,even-jog["∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))
    exact north_flat4 _ _ _ _ _ h
  | evenDrop tr n =>
    have h := north_base_head "even-drop[" (DelayStructuralNorthSpelling.transitionTuple tr++","++toString n.val++"]") (by change "c43-r1-north[north17[base,even-drop["∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))
    exact north_flat4 _ _ _ _ _ h
  | oddRepair tr n =>
    have h := north_base_head "odd-repair[" (DelayStructuralNorthSpelling.transitionTuple tr++","++toString n++"]") (by change "c43-r1-north[north17[base,odd-repair["∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))
    exact north_flat4 _ _ _ _ _ h
  | returnPath tr n =>
    have h := north_base_head "return[" (DelayStructuralNorthSpelling.transitionTuple tr++","++toString n++"]") (by change "c43-r1-north[north17[base,return["∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))
    exact north_flat4 _ _ _ _ _ h
  | bridge tr n out =>
    have member : "c43-r1-north[north17[bridge,"∈heads:=by decide
    have h:=((((((head_start _ member).append (DelayStructuralNorthSpelling.transitionTuple tr)).append ",").append
      (toString n.val)).append ",").append (if out then "out" else "in")).append "]]"
    exact h
private theorem guide_head_common (lead : String) (s : DState) (rest : String)
    (member : lead++"DLY."∈heads) :
    OwnedCore.HeadIn heads ((lead++stateName s)++rest) := by
  obtain ⟨tail,eq⟩:=R5StarTdmComponentOrient.delay_name_head s
  rw [eq]
  have h : OwnedCore.HeadIn heads (((lead++"DLY.")++tail)++rest) :=
    ((head_start (lead++"DLY.") member).append tail).append rest
  simpa only [String.append_assoc] using h
private theorem guide_member (p : Parity) (lead even odd : String)
    (he : lead++DelayStructuralWestSpelling.paritySpell .even++","++"DLY."=even)
    (ho : lead++DelayStructuralWestSpelling.paritySpell .odd++","++"DLY."=odd)
    (hme : even∈heads) (hmo : odd∈heads) :
    lead++DelayStructuralWestSpelling.paritySpell p++","++"DLY."∈heads := by
  cases p with
  | even => rw [he]; exact hme
  | odd => rw [ho]; exact hmo
private theorem guide_entrance_head (mu : Mode) (p : Parity) (s : DState) :
    OwnedCore.HeadIn heads (DelayStructuralNorthSpelling.guidePortSpell mu p s .entrance) := by
  have member := guide_member p "c43-r1-guide-in[" "c43-r1-guide-in[e,DLY." "c43-r1-guide-in[o,DLY."
    (by decide +kernel) (by decide +kernel) (by change "c43-r1-guide-in[e,DLY."∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))) (by change "c43-r1-guide-in[o,DLY."∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))
  have h := guide_head_common ("c43-r1-guide-in["++DelayStructuralWestSpelling.paritySpell p++",") s
    ("]~"++DelayStructuralWestSpelling.modeSpell mu) member
  exact head_tail2 _ _ _ h
private theorem guide_edge_head (mu : Mode) (p : Parity) (s : DState) (i : Fin 62) :
    OwnedCore.HeadIn heads (DelayStructuralNorthSpelling.guidePortSpell mu p s (.edge i)) := by
  have member := guide_member p "c43-r1-edge[guide," "c43-r1-edge[guide,e,DLY." "c43-r1-edge[guide,o,DLY."
    (by decide +kernel) (by decide +kernel) (by change "c43-r1-edge[guide,e,DLY."∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))) (by change "c43-r1-edge[guide,o,DLY."∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))
  have h := guide_head_common ("c43-r1-edge[guide,"++DelayStructuralWestSpelling.paritySpell p++",") s
    (","++toString i.val++"]~"++DelayStructuralWestSpelling.modeSpell mu) member
  exact head_tail4 _ _ _ _ _ h
private theorem guide_fork_head (mu : Mode) (p : Parity) (s : DState) :
    OwnedCore.HeadIn heads (DelayStructuralNorthSpelling.guidePortSpell mu p s .fork) := by
  have member := guide_member p "c43-r1-guide-fork[" "c43-r1-guide-fork[e,DLY." "c43-r1-guide-fork[o,DLY."
    (by decide +kernel) (by decide +kernel) (by change "c43-r1-guide-fork[e,DLY."∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))) (by change "c43-r1-guide-fork[o,DLY."∈heads; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))))
  have h := guide_head_common ("c43-r1-guide-fork["++DelayStructuralWestSpelling.paritySpell p++",") s
    ("]~"++DelayStructuralWestSpelling.modeSpell mu) member
  exact head_tail2 _ _ _ h
private theorem guide_head (mu : Mode) (p : Parity) (s : DState) (port : GuidePort) :
    OwnedCore.HeadIn heads (DelayStructuralNorthSpelling.guidePortSpell mu p s port) := by
  cases port with
  | entrance => exact guide_entrance_head mu p s
  | edge i => exact guide_edge_head mu p s i
  | fork => exact guide_fork_head mu p s
private theorem query_head (g : Label) (wire : StationWire g) (r : Fin 4) :
    OwnedCore.HeadIn heads (DelayDepositRepairLabels.boundaryRendered g r) := by
  rw [query_frame g wire r]
  apply OwnedCore.HeadIn.append
  cases g with
  | north mu port => exact north_head mu port
  | guide mu p s port => exact guide_head mu p s port
  | _ => cases wire
private theorem seam_sep : ∀p∈OwnedFamHeads.seamStems,OwnedCore.Sep p heads := by decide
private theorem grammar_empty {P : List String} {k : R5Inventory.Fam}
    (grammar : OwnedCore.StemGrammar P (OwnedCore.Inv.family k))
    (sep : ∀p∈P,OwnedCore.Sep p heads)
    (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) :
    (OwnedCore.InstInv.family k).fibre e
      (some (DelayDepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Family.mem_fibre.mp member
  exact OwnedFamHeads.free_installed_of_grammar grammar sep seam_sep t stock e _ face
    (query_head g wire r)

private theorem catalog_empty (k : R5Inventory.Fam)
    (hk : match k with | .f _ | .q6e _ | .z10b _ => False | _ => True)
    (g : Label) (wire : StationWire g) (r : Fin 4) (e : Direction 3) :
    (OwnedCore.InstInv.family k).fibre e
      (some (DelayDepositRepairLabels.boundaryRendered g r))=∅ := by
  cases k with
  | bgate j => exact grammar_empty (OwnedFamGroupA.bgate_grammar j) (by decide) g wire r e
  | bgateSide s j => exact grammar_empty (OwnedFamGroupA.bgateSide_grammar s j) (by decide) g wire r e
  | cbp s => exact grammar_empty (OwnedFamCbp.cbp_grammar s) (by decide) g wire r e
  | cdprime j => exact grammar_empty (OwnedFamGroupA.cdprime_grammar j) (by decide) g wire r e
  | drp j => exact grammar_empty (P5TOwnForeign.drp_grammar j) (by decide) g wire r e
  | fan s => exact grammar_empty (OwnedFamGroupA.fan_grammar s) (by decide) g wire r e
  | fup s => exact grammar_empty (OwnedFamGroupA.fup_grammar s) (by decide) g wire r e
  | leg j => exact grammar_empty (OwnedFamGroupA.leg_grammar j) (by decide) g wire r e
  | originGate j => exact grammar_empty (OwnedFamGroupA.originGate_grammar j) (by decide) g wire r e
  | originProbeRace j => exact grammar_empty (OwnedFamGroupA.originProbeRace_grammar j) (by decide) g wire r e
  | originRetCd j => exact grammar_empty (OwnedFamGroupA.originRetCd_grammar j) (by decide) g wire r e
  | originSeal j => exact grammar_empty (OwnedFamGroupA.originSeal_grammar j) (by decide) g wire r e
  | q6d j => exact grammar_empty (P5TOwnForeign.q6d_grammar j) (by decide) g wire r e
  | q6eStitch j => exact grammar_empty (OwnedFamGroupB.q6eStitch_grammar j) (by decide) g wire r e
  | race55 j => exact grammar_empty (OwnedFamGroupB.race55_grammar j) (by decide) g wire r e
  | ret j => exact grammar_empty (OwnedFamRet.ret_grammar j) (by decide) g wire r e
  | retSide s j => exact grammar_empty (OwnedFamRet.retSide_grammar s j) (by decide) g wire r e
  | seed => exact grammar_empty (OwnedFamGroupB.seed_grammar) (by decide) g wire r e
  | f j | q6e j | z10b j => cases hk


private def AvoidAt (s : String) (n : Nat) (c : Char) : Prop :=
  ∃d,d≠c ∧ s.toList[n]?=some d
private theorem avoid_append {s : String} (t : String) {n : Nat} {c : Char}
    (h : AvoidAt s n c) : AvoidAt (s++t) n c := by
  obtain ⟨d,hd,he⟩:=h
  exact ⟨d,hd,DelayDepositCatalogForeign.char_append s t n d he⟩
private theorem apart_of_char (s : String) (n : Nat) (c : Char)
    (hq : ∀g,StationWire g→AvoidAt (DelayStructuralSpelling.spell g) n c)
    (hs : s.toList[n]?=some c) : Away s := by
  intro g wire launch r j he
  obtain ⟨d,hd,hg⟩:=hq g wire
  have h1:=DelayDepositCatalogForeign.frame_char _ r n d hg
  have h2:=DelayDepositCatalogForeign.frame_char _ j n c hs
  rw [query_frame g wire r] at he
  rw [he,h2] at h1
  exact hd (Option.some.inj h1.symm)
private theorem query_first (g : Label) (wire : StationWire g) :
    (DelayStructuralSpelling.spell g).toList[0]?=some 'c' := by
  cases g with
  | north mu port =>
    dsimp only [DelayStructuralSpelling.spell,DelayStructuralNorthSpelling.spell]
    repeat apply DelayDepositCatalogForeign.char_append
    cases port <;> dsimp only [DelayStructuralNorthSpelling.portSpell,DelayStructuralNorthSpelling.northBase]
    all_goals repeat apply DelayDepositCatalogForeign.char_append
    all_goals decide
  | guide mu p s port =>
    cases port <;> dsimp only [DelayStructuralSpelling.spell,DelayStructuralNorthSpelling.guidePortSpell]
    all_goals repeat apply DelayDepositCatalogForeign.char_append
    all_goals decide
  | _ => cases wire
private theorem nonC_apart (s : String) (c : Char) (hc : c≠'c')
    (hs : s.toList[0]?=some c) : Away s := by
  apply apart_of_char s 0 c _ hs
  exact fun g wire=>⟨'c',Ne.symm hc,query_first g wire⟩
private theorem apart_namespace (s : String) (c : Char) (hn : c≠'n') (hg : c≠'g') (he : c≠'e')
    (hs : s.toList[7]?=some c) : Away s := by
  apply apart_of_char s 7 c _ hs
  intro g wire
  cases g with
  | north mu port =>
    dsimp only [DelayStructuralSpelling.spell,DelayStructuralNorthSpelling.spell]
    repeat apply avoid_append
    cases port <;> dsimp only [DelayStructuralNorthSpelling.portSpell,DelayStructuralNorthSpelling.northBase]
    all_goals repeat apply avoid_append
    all_goals exact ⟨'n',Ne.symm hn,by decide⟩
  | guide mu p s port =>
    cases port <;> dsimp only [DelayStructuralSpelling.spell,DelayStructuralNorthSpelling.guidePortSpell]
    all_goals repeat apply avoid_append
    all_goals first | exact ⟨'g',Ne.symm hg,by decide⟩ | exact ⟨'e',Ne.symm he,by decide⟩
  | _ => cases wire

private theorem apart_union {F G : Family String}
    (hF : F.FaceLabelsIn (fun _ l=>Away l))
    (hG : G.FaceLabelsIn (fun _ l=>Away l)) :
    (F.union G).FaceLabelsIn (fun _ l=>Away l) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

private theorem apart_of_stock {F : Family String}
    (hF : ∀t∈F.stock,TileAway t) : F.FaceLabelsIn (fun _ l=>Away l) :=
  fun i e l h=>hF _ (Family.gen_mem_stock F i) e l h

open Q6ESourceLabels in
private theorem q6_closed (l : Q6StructuralReader.Label) :
    Q6ESourceLabels.Closed (Q6StructuralSpelling.labelSpell l) := by
  cases l with
  | north port =>
    cases port <;> dsimp only [Q6StructuralSpelling.labelSpell,
      Q6StructuralSpelling.northPortSpell,Q6StructuralSpelling.northBase]
    all_goals exact Q6ESourceLabels.Closed.of_append _ (by closed_lit)
  | guide p s port =>
    cases port <;> dsimp only [Q6StructuralSpelling.labelSpell,Q6StructuralSpelling.guidePortSpell]
    all_goals exact Q6ESourceLabels.Closed.of_append _ (by closed_lit)
  | _ =>
    dsimp only [Q6StructuralSpelling.labelSpell]
    first | closed_lit | exact Q6ESourceLabels.Closed.of_append _ (by closed_lit)

private theorem z10_seed_apart : Z10BStructuralSeed.family.FaceLabelsIn (fun _ l=>Away l) := by
  have leg (l : LegStructuralSource.Label) : Away (LegStructuralSource.spell l) := by
    cases l <;> (try (rename_i b; cases b)) <;>
      apply apart_namespace _ 'd' (by decide) (by decide) (by decide) <;>
      simp [LegStructuralSource.spell,String.toList_append]
  have root : Away Z10BStructuralSeed.privateRootGlue := by
    apply nonC_apart _ 'D' (by decide)
    dsimp only [Z10BStructuralSeed.privateRootGlue]
    apply DelayDepositCatalogForeign.char_append
    decide
  apply apart_of_stock
  intro t ht e l hl
  have fromLeg (r : LegStructuralSource.Role) (h : LegStructuralSource.tile r e=some l) : Away l := by
    obtain ⟨m,rfl⟩:=LegStructuralSource.tile_face r e _ h
    exact leg m
  rw [Z10BStructuralSeed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r,_,_,rfl⟩:=(Z10BStructuralSeed.mem_support_stock t).mp hs
    exact fromLeg r hl
  · rw [Z10BStructuralSeed.controllerFamily,Family.stock_ofList] at hc
    simp only [List.mem_toFinset,List.mem_map] at hc
    obtain ⟨r,_,rfl⟩:=hc
    exact fromLeg r hl
  · rw [Z10BStructuralSeed.mem_predecessor_stock] at hp
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.predecessorTile,FamiliesSmall.mk,xm,xp,ym,yp,zm] at hl
    all_goals (subst hl; exact leg .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile,FamiliesSmall.mk,xm,xp,ym,yp,zm] at hl
    all_goals (subst hl; exact root)

private theorem z10_drop_apart : Z10BStructuralDrop.family.FaceLabelsIn (fun _ l=>Away l) := by
  have prefixed (g : String) : Away (Q6StructuralDropSource.prefixLabel "DRP7" g) := by
    unfold Q6StructuralDropSource.prefixLabel
    split_ifs
    · apply apart_namespace _ 'D' (by decide) (by decide) (by decide)
      simp [String.toList_append]
    · apply nonC_apart _ 'D' (by decide)
      simp [String.toList_append]
  have bridge (g : String) (k : Nat) : Away (Q6StructuralDropSource.bridgeLabel g k) := by
    apply nonC_apart _ 'D' (by decide)
    simp [Q6StructuralDropSource.bridgeLabel,String.toList_append]
  have launch : Away (DRPString.oldLaunch false) :=
    closed_apart _ (by change Q6ESourceLabels.Closed _; simp only [DRPString.oldLaunch,Bool.false_eq_true,ite_false]; closed_lit)
  have port : Away DRPString.portLabel :=
    closed_apart _ (by change Q6ESourceLabels.Closed _; dsimp only [DRPString.portLabel]; closed_lit)
  have privateLabel (g : String) : Away ("DRP7_Q6SER_PRIVATE:"++g) := by
    apply nonC_apart _ 'D' (by decide)
    simp [String.toList_append]
  apply apart_union
  · apply apart_of_stock
    intro t ht e l hl
    by_contra hn
    have hm:=Family.mem_fibre.mpr ⟨ht,hl⟩
    rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
      (fun g hg=>hn (hg ▸ prefixed g))
      (fun g k hg=>hn (hg ▸ bridge g k))
      (fun hg=>hn (hg ▸ launch))] at hm
    exact Finset.notMem_empty _ hm
  · apply apart_of_stock
    intro t ht e l hl
    by_contra hn
    have hm:=Family.mem_fibre.mpr ⟨ht,hl⟩
    rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
      (fun hg=>hn (hg ▸ port))
      (fun g hg=>hn (hg ▸ privateLabel g))] at hm
    exact Finset.notMem_empty _ hm

private theorem z10_working_apart (r : Q6StructuralWorkingReset.ResetRole)
    (e : Direction 3) (l : String) (hl : Q6StructuralWorkingReset.faces r e=some l) : Away l := by
  rcases R5StarQ6PeriodicReturnContact.wr_label_cases r e l hl with ⟨m,rfl⟩ | rfl | rfl
  · exact closed_apart _ (Q6ESourceLabels.Closed.of_append _ (by closed_lit))
  · exact closed_apart _ (by change Q6ESourceLabels.Closed _; dsimp only [Q6StructuralWorkingReset.resetEntry]; closed_lit)
  · exact closed_apart _ (by change Q6ESourceLabels.Closed _; dsimp only [Q6StructuralWorkingReset.returnEntry]; closed_lit)

private theorem z10_return_apart (p : Q6StructuralReturn.Port) : Away (Q6StructuralReturn.spell p) := by
  apply closed_apart
  change Q6ESourceLabels.Closed _
  cases p <;> dsimp only [Q6StructuralReturn.spell,Q6StructuralReturn.lab]
  all_goals first | closed_lit | exact Q6ESourceLabels.Closed.of_append _ (by closed_lit)

private theorem z10_seal_apart (p : Q6StructuralSealLN.Port) : Away (Q6StructuralSealLN.spell p) := by
  apply closed_apart
  change Q6ESourceLabels.Closed _
  cases p with
  | launch => exact (Q6ESourceLabels.probeSpell_shaped _).2
  | _ =>
    dsimp only [Q6StructuralSealLN.spell,Q6StructuralSealLN.oddNamespace,
      Q6StructuralWorkingReset.resetEntry,Q6StructuralWorkingReset.returnExit]
    first | closed_lit | exact Q6ESourceLabels.Closed.of_append _ (by closed_lit)

private theorem z10_core_apart : Z10BStructuralCore.coreFamily.FaceLabelsIn (fun _ l=>Away l) := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Q6StructuralOddFamily.stationTile i e).map Q6StructuralSpelling.labelSpell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact closed_apart _ (q6_closed m)
  · obtain ⟨r,hr⟩:=Q6StructuralWorkingReset.recipe.gen_surjective i
    change Q6StructuralWorkingReset.recipe.gen i e=some l at h
    rw [←hr] at h
    exact z10_working_apart r e l h
  · obtain ⟨r,hr⟩:=Q6StructuralReturn.recipe.gen_surjective i
    change Q6StructuralReturn.recipe.gen i e=some l at h
    rw [←hr] at h
    change (Q6StructuralReturn.typedFaces r e).map Q6StructuralReturn.spell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact z10_return_apart m
  · obtain ⟨r,hr⟩:=Q6StructuralSealLN.recipe.gen_surjective i
    change Q6StructuralSealLN.recipe.gen i e=some l at h
    rw [←hr] at h
    change (Q6StructuralSealLN.typedFaces r e).map Q6StructuralSealLN.spell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact z10_seal_apart m
  · change Z10BStructuralProbe.repair (Q6StructuralProbeFamily.stringFamily.gen i) e=some l at h
    have base : ∀f m,(Q6StructuralProbeFamily.stringFamily.gen i) f=some m→Away m := by
      intro f m hm
      obtain ⟨a,_,rfl⟩:=Option.map_eq_some_iff.mp hm
      exact closed_apart _ (Q6ESourceLabels.probeSpell_shaped a).2
    unfold Z10BStructuralProbe.repair at h
    split at h
    · simp only [Q6InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m,hm,rfl⟩:=Option.map_eq_some_iff.mp h
        obtain ⟨a,_,rfl⟩:=Option.map_eq_some_iff.mp hm
        exact side_apart _ 0
      · exact base e l h
    · exact base e l h
  · change (Q6StructuralProbeResetLN.typedFaces i.val e).map Q6StructuralProbeResetLN.spell=some l at h
    obtain ⟨m,_,rfl⟩:=Option.map_eq_some_iff.mp h
    exact closed_apart _ (Q6ESourceLabels.resetSpell_shaped m).2

private theorem q6e_empty (j r : Fin 4) (g : Label) (wire : StationWire g) (launch : NotLaunch g)
    (e : Direction 3) :
    (R5Q6Lo3Q6EStructural.sourceFamily j).fibre e
      (some (DelayDepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Family.mem_fibre.mp member
  obtain ⟨i,rfl⟩:=Family.mem_stock.mp stock
  obtain ⟨u,hu,d,a,ha,equal⟩:=Q6ESourceLabels.family_face j i e _ face
  have rendered : DelayDepositRepairLabels.boundaryRendered g r=SourceSpell.frame a j := by
    simpa only [DelayDepositP5Boundary.frozen_eq_frame] using equal
  rcases Q6ESourceLabels.base_closed u hu d a ha with closed | ⟨b,rfl⟩
  · exact closed_apart a closed g wire launch r j rendered
  · have side : b++"#side0"=SourceSpell.side b (0 : Fin 4) := by
      simp [SourceSpell.side,SourceSpell.suffix];rfl
    rw [side] at rendered
    exact side_apart b 0 g wire launch r j rendered
private theorem z10b_empty (j r : Fin 4) (g : Label) (wire : StationWire g) (launch : NotLaunch g)
    (e : Direction 3) :
    (R5Inventory.r5Inventory.family (.z10b j)).fibre e
      (some (DelayDepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩:=Family.mem_fibre.mp ht
  obtain ⟨i,rfl⟩:=Family.mem_stock.mp hs
  obtain ⟨a,ha,he⟩:=R5LabelOwnershipR1Z10B.installed_sound j i e _ hf
  have hAway : Away a := by
    rcases ha with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
    · exact z10_seed_apart i _ a hi
    · exact z10_drop_apart i _ a hi
    · exact z10_core_apart i _ a hi
  apply hAway g wire launch r j
  simpa only [DelayDepositP5Boundary.frozen_eq_frame] using he.symm


private theorem query_fs (g : Label) (wire : StationWire g) :
    R5StarTrvComponentOrient.FrameSafe (DelayStructuralSpelling.spell g) := by
  obtain ⟨stem,mu,eq⟩:=mode_parts g wire
  rw [eq,String.append_assoc]
  apply R5StarTrvComponentOrient.fs_append
  · cases mu <;> decide
  · cases mu <;> decide
private theorem trv_empty (j r : Fin 4) (g : Label) (wire : StationWire g)
    (launch : NotLaunch g) (e : Direction 3) :
    (DelayDepositTravelBoundary.trvComponent j).fibre e
      (some (DelayDepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t member
  obtain ⟨stock,face⟩:=Family.mem_fibre.mp member
  rw [DelayDepositTravelBoundary.component_stock] at stock
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp stock
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a,ha,equal⟩:=Option.map_eq_some_iff.mp face
  obtain ⟨i,hi,_⟩:=R5StarTrvComponentOrient.trv_oriented u hu
  have equality : FrozenFrames.label j a=FrozenFrames.label r (DelayStructuralSpelling.spell g) := by
    rw [query_frame g wire r] at equal
    exact equal
  obtain ⟨_,base⟩:=R5StarTrvComponentOrient.frame_eq
    (R5StarTrvComponentOrient.oriented_fs hi _ a ha) (query_fs g wire) equality
  rw [base] at ha
  obtain ⟨_,mu,p,s,eq⟩:=R5DelayFieldGrammar.trv_internal_receiver_source
    (source_query g wire _) u (Family.mem_fibre.mpr ⟨hu,ha⟩)
  exact launch mu p s eq


private theorem edge_namespace_apart (s : String) (c : Char)
    (hn : c≠'n') (hi : c≠'i') (hu : c≠'u') (hf : c≠'f')
    (hs : s.toList[13]?=some c) : Away s := by
  apply apart_of_char s 13 c _ hs
  intro g wire
  cases g with
  | north mu port =>
    dsimp only [DelayStructuralSpelling.spell,DelayStructuralNorthSpelling.spell]
    repeat apply avoid_append
    cases port <;> dsimp only [DelayStructuralNorthSpelling.portSpell,DelayStructuralNorthSpelling.northBase]
    all_goals repeat apply avoid_append
    all_goals exact ⟨'n',Ne.symm hn,by decide⟩
  | guide mu p state port =>
    cases port <;> dsimp only [DelayStructuralSpelling.spell,DelayStructuralNorthSpelling.guidePortSpell]
    all_goals repeat apply avoid_append
    all_goals first | exact ⟨'i',Ne.symm hi,by decide⟩
                    | exact ⟨'u',Ne.symm hu,by decide⟩
                    | exact ⟨'f',Ne.symm hf,by decide⟩
  | _ => cases wire
private theorem away_of_safe (a : String) (safe : R5StarTrvComponentOrient.FrameSafe a)
    (native : ∀g,StationWire g→NotLaunch g→DelayStructuralSpelling.spell g≠a) : Away a := by
  intro g wire launch r j equal
  have eq : FrozenFrames.label r (DelayStructuralSpelling.spell g)=FrozenFrames.label j a := by
    rw [query_frame g wire r] at equal
    exact equal
  obtain ⟨_,base⟩:=R5StarTrvComponentOrient.frame_eq (query_fs g wire) safe eq
  exact native g wire launch base
private theorem tdm_route_label_apart (j : TdmStructuralCore.Pass) (mu p : Bool)
    (lab : R5Lift1RouteJ.LR) (shallow : R5SpellFaithful.Shallow lab) :
    Away (R5StarTdmRouteRef.spellTM j mu p lab) := by
  cases lab with
  | missing => exact False.elim shallow
  | shear base n =>
    apply apart_namespace _ 's' (by decide) (by decide) (by decide)
    dsimp only [R5StarTdmRouteRef.spellTM,FamilyF0TdmStructural.shearSpelling]
    repeat apply DelayDepositCatalogForeign.char_append
    decide
  | launch =>
    apply away_of_safe _ (R5StarTdmComponentOrient.route_fs j mu p .launch (by trivial))
    intro g wire launch equal
    change DelayStructuralSpelling.spell g=TdmStructuralRouteFamily.nextLaunch j mu p at equal
    unfold TdmStructuralRouteFamily.nextLaunch at equal
    split at equal
    · exact R5DelayFieldGrammar.internal_ne_tdm_lo (source_query g wire zm) _ _ _ _ equal
    · obtain ⟨nu,q,state,eq⟩:=R5DelayFieldGrammar.internal_eq_dly_lo3
        (source_query g wire zm) _ _ _ equal
      exact launch nu q state eq
  | tailEdge i =>
    apply edge_namespace_apart _ 'a' (by decide) (by decide) (by decide) (by decide)
    dsimp only [R5StarTdmRouteRef.spellTM,TdmStructuralRouteFamily.tailEdge,
      TdmStructuralRouteFamily.routeLabel,TdmStructuralRouteFamily.keyed,
      TdmStructuralCore.modeSpell]
    rw [String.intercalate_cons_cons]
    try simp only [←String.append_assoc]
    rw [show "c43-r1-"++"edge"++"["++"tail"="c43-r1-edge[tail" from by decide +kernel]
    repeat apply DelayDepositCatalogForeign.char_append
    decide
  | lowerEdge first i =>
    apply edge_namespace_apart _ 'o' (by decide) (by decide) (by decide) (by decide)
    dsimp only [R5StarTdmRouteRef.spellTM,TdmStructuralRouteFamily.lowerEdge,
      TdmStructuralRouteFamily.routeLabel,TdmStructuralRouteFamily.keyed,
      TdmStructuralCore.modeSpell]
    rw [String.intercalate_cons_cons]
    try simp only [←String.append_assoc]
    rw [show "c43-r1-"++"edge"++"["++"lower"="c43-r1-edge[lower" from by decide +kernel]
    repeat apply DelayDepositCatalogForeign.char_append
    decide
  | westEdge i | headEdge i =>
    apply edge_namespace_apart _ 'e' (by decide) (by decide) (by decide) (by decide)
    dsimp only [R5StarTdmRouteRef.spellTM,TdmStructuralRouteFamily.westEdge,
      TdmStructuralRouteFamily.headEdge,TdmStructuralRouteFamily.routeLabel,
      TdmStructuralRouteFamily.keyed,TdmStructuralCore.modeSpell]
    all_goals rw [String.intercalate_cons_cons]
    all_goals try simp only [←String.append_assoc]
    all_goals first
      | rw [show "c43-r1-"++"edge"++"["++"west"="c43-r1-edge[west" from by decide +kernel]
      | rw [show "c43-r1-"++"edge"++"["++"head"="c43-r1-edge[head" from by decide +kernel]
    all_goals repeat apply DelayDepositCatalogForeign.char_append
    all_goals decide
  | resetStart | tailFork | lowerStart first | westIn | westArrive | upperStart =>
    apply apart_namespace _ 'r' (by decide) (by decide) (by decide)
    dsimp only [R5StarTdmRouteRef.spellTM,TdmStructuralRouteFamily.resetStart,
      TdmStructuralRouteFamily.tailFork,TdmStructuralRouteFamily.lowerStart,
      TdmStructuralRouteFamily.westIn,TdmStructuralRouteFamily.westArrive,
      TdmStructuralRouteFamily.upperStart,TdmStructuralRouteFamily.routeLabel,
      TdmStructuralRouteFamily.keyed,TdmStructuralCore.modeSpell]
    all_goals try simp only [←String.append_assoc]
    all_goals first
      | rw [show "c43-r1-"++"reset-tail-fork"="c43-r1-reset-tail-fork" from by decide +kernel]
      | rw [show "c43-r1-"++"reset-lower"="c43-r1-reset-lower" from by decide +kernel]
      | rw [show "c43-r1-"++"reset-west-in"="c43-r1-reset-west-in" from by decide +kernel]
      | rw [show "c43-r1-"++"reset-arrive"="c43-r1-reset-arrive" from by decide +kernel]
      | rw [show "c43-r1-"++"reset-upper"="c43-r1-reset-upper" from by decide +kernel]
      | skip
    all_goals repeat apply DelayDepositCatalogForeign.char_append
    all_goals decide
private theorem tdm_source_apart (t : PhysicalTile 3 String)
    (owned : t∈TdmStructuralPassFamily.componentFamily.stock) : TileAway t := by
  obtain ⟨input,orient,_⟩:=R5StarTdmComponentOrient.tdm_oriented t owned
  intro e l face
  have receiver : ∃d,R5StarTdmComponentOrient.RecvTdm l d := by
    by_cases h : e=input
    · subst e; exact ⟨input,orient.1 l face⟩
    · exact ⟨e.opposite,orient.2 e l face h⟩
  obtain ⟨d,station | route⟩:=receiver
  · obtain ⟨jm,mu,gamma,canonical,rfl,_⟩:=station
    intro g wire launch r j
    simpa only [DelayDepositP5Boundary.frozen_eq_frame] using
      R5StarTdmStationRegistration.DelayFields.boundary_ne g jm mu gamma canonical r j
  · obtain ⟨jm,mu,p,en,hen,rfl,_⟩:=route
    exact tdm_route_label_apart jm mu p (R5TdnRouteJ.inLabR en)
      (R5StarTdnRouteOrient.inLab_shallow en hen)
private theorem tdm_empty (j r : Fin 4) (g : Label) (wire : StationWire g)
    (launch : NotLaunch g) (e : Direction 3) :
    (DelayDepositTdmBoundary.tdmComponent j).fibre e
      (some (DelayDepositRepairLabels.boundaryRendered g r))=∅ := by
  have hfaces : (DelayDepositTdmBoundary.tdmComponent j).FaceLabelsIn
      (fun _ s=>∃a,Away a ∧ SourceSpell.frame a j=s) := by
    intro i e s h
    change GlueLift.liftTile FamilyF0TaggedCore.render
      ((FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (FrameAction.tag0 String)
          (TdmStructuralPassFamily.componentFamily.gen i))) e=some s at h
    rw [DelayDepositTravelBoundary.plain_frame_tile,FrozenFrames.tile_apply] at h
    obtain ⟨a,ha,he⟩:=Option.map_eq_some_iff.mp h
    have hn:=tdm_source_apart (TdmStructuralPassFamily.componentFamily.gen i)
      (Family.gen_mem_stock TdmStructuralPassFamily.componentFamily i)
    refine ⟨a,hn _ a ha,?_⟩
    simpa only [DelayDepositP5Boundary.frozen_eq_frame] using he
  apply Family.fibre_eq_empty_of_faceLabelsIn hfaces e _
  rintro ⟨a,ha,he⟩
  exact ha g wire launch r j he.symm


private theorem prefix_no_station (a : DelayDepositRepairStock.Params)
    (i : Fin (DelayDepositRepairStock.oldPoints a).length)
    (e : Direction 3) (g : Label)
    (hf : DelayStructuralRoutePrefix.prefixTile a.1 a.2.1
      (DelayDepositRepairStock.key a) 31 0 i e=some g) : ¬ StationWire g := by
  have hIn : ¬ StationWire (.resetStart a.1 a.2.1 (.live (DelayDepositRepairStock.key a))) :=
    fun h=>h
  have hEdge (n : Nat) : ¬ StationWire
      (DelayStructuralRoutePrefix.prefixEdge a.1 a.2.1 (DelayDepositRepairStock.key a) n) := by
    obtain ⟨ph,bit,first,final,hkey⟩:=DelayDepositRepairStock.key_deposit a
    rw [hkey,DelayStructuralRoutePrefix.prefixEdge]
    exact fun h=>h
  have hFinal (d : Direction 3) (l : Label)
      (h : DelayStructuralRoutePrefix.prefixFinal a.1 a.2.1
        (DelayDepositRepairStock.key a)=some (d,l)) : ¬ StationWire l := by
    obtain ⟨ph,bit,first,final,hkey⟩:=DelayDepositRepairStock.key_deposit a
    rw [hkey] at h
    cases final <;> simp only [DelayStructuralRoutePrefix.prefixFinal,Option.some.injEq,
      Prod.mk.injEq] at h
    all_goals obtain ⟨_,rfl⟩:=h
    all_goals exact fun h=>h
  obtain hi | ho | hfin:=DelayStructuralSerialClassifier.serialTile_face_cases
    (DelayDepositRepairStock.oldPoints a) (31,1,0)
    (.resetStart a.1 a.2.1 (.live (DelayDepositRepairStock.key a)))
    (DelayStructuralRoutePrefix.prefixEdge a.1 a.2.1 (DelayDepositRepairStock.key a))
    (DelayStructuralRoutePrefix.prefixFinal a.1 a.2.1 (DelayDepositRepairStock.key a))
    i e g hf
  · obtain ⟨_,hg⟩:=hi
    split_ifs at hg
    · exact hg ▸ hIn
    · exact hg ▸ hEdge _
  · obtain ⟨_,_,hg⟩:=ho
    exact hg ▸ hEdge _
  · exact hFinal e g hfin.2

/-- No removed old deposit-prefix type has an occupied retained-route
query face. This uses original serial source constructors, not a test of
all removed physical tiles. -/
theorem removed_no_station (t : PhysicalTile 3 String)
    (ht : t ∈ DelayDepositRepairStock.E) (g : Label) (hg : StationWire g)
    (r : Fin 4) (e : Direction 3) :
    t e ≠ some (DelayDepositRepairLabels.boundaryRendered g r) := by
  intro hf
  obtain ⟨a,j,i,rfl⟩:=(DelayDepositRepairStock.mem_E_iff t).mp ht
  change DelayDepositFBoundary.dlyRenderedTile j
    (DelayStructuralRoutePrefix.prefixTile a.1 a.2.1 (DelayDepositRepairStock.key a) 31 0 i) e =
      some (DelayDepositRepairLabels.boundaryRendered g r) at hf
  rw [DelayDepositFBoundary.dlyRenderedTile_face] at hf
  obtain ⟨l,hl,hspell⟩:=Option.map_eq_some_iff.mp hf
  obtain ⟨rfl,_⟩:=dly_preimage l g hg j r hspell
  exact prefix_no_station a i _ _ hl hg



private theorem fresh_ne_station (f : DelayDepositRepairLabels.Fields) (j r : Fin 4)
    (g : Label) (wire : StationWire g) :
    DelayDepositRepairLabels.freshRendered f j≠DelayDepositRepairLabels.boundaryRendered g r := by
  have hb : (DelayDepositRepairLabels.freshBase f).toList[0]?=some '!' := by
    have hbang : DelayDepositRepairLabels.bangs.toList[0]?=some '!' := by
      rw [DelayDepositRepairLabels.bangs,String.toList_ofList,List.replicate_succ]
      rfl
    exact DelayDepositCatalogForeign.char_append _ _ 0 '!'
      (DelayDepositCatalogForeign.char_append _ _ 0 '!' hbang)
  have apart:=nonC_apart (DelayDepositRepairLabels.freshBase f) '!' (by decide) hb
  unfold DelayDepositRepairLabels.freshRendered
  rw [DelayDepositP5Boundary.render_eq_frame]
  -- No launch restriction is used by this character argument.
  intro eq
  have native : SourceSpell.frame (DelayDepositRepairLabels.freshBase f) j=
      DelayDepositRepairLabels.boundaryRendered g r := by
    simpa only [DelayDepositP5Boundary.frozen_eq_frame] using eq
  have qchar:=DelayDepositCatalogForeign.frame_char _ r 0 'c' (query_first g wire)
  have fchar:=DelayDepositCatalogForeign.frame_char _ j 0 '!' hb
  rw [←query_frame g wire r,←native,fchar] at qchar
  cases qchar
private theorem new_station_empty (g : Label) (wire : StationWire g)
    (r : Fin 4) (e : Direction 3) :
    DelayDepositRepairInternal.newFibre e
      (some (DelayDepositRepairLabels.boundaryRendered g r))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hface⟩:=(DelayDepositRepairInternal.mem_newFibre _ _ t).mp ht
  obtain ⟨a,j,i,rfl⟩:=(DelayDepositRepairStock.mem_N_iff t).mp hs
  rcases DelayDepositRepairInternal.newTile_boundary_or_fresh a j i _ _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,l,hfinal,_,hspell⟩
  · have he:=(dly_preimage _ g wire j r hspell.symm).1
    have hg' : StationWire (.resetStart a.1 a.2.1 (.live (DelayDepositRepairStock.key a))) :=
      he.symm ▸ wire
    exact hg'
  · exact fresh_ne_station _ j r g wire hfresh.symm
  · have he:=(dly_preimage l g wire j r hspell.symm).1
    have hl : ¬StationWire l := by
      obtain ⟨ph,bit,first,final,hkey⟩:=DelayDepositRepairStock.key_deposit a
      rw [hkey] at hfinal
      cases final <;> simp only [DelayStructuralRoutePrefix.prefixFinal,Option.some.injEq,
        Prod.mk.injEq] at hfinal
      all_goals obtain ⟨_,rfl⟩:=hfinal
      all_goals exact fun h=>h
    exact hl (he.symm ▸ wire)


attribute [local irreducible] Inventory.stock Family.stock

private theorem station_ne_oldFork (g : Label) (hg : StationWire g) (hl : NotLaunch g)
    (r j : Fin 4) (p : Bool) (e : Direction 3) :
    P5ForkReplacementDesign.oldFork j p e≠some (DelayDepositRepairLabels.boundaryRendered g r) := by
  intro h
  rcases DelayDepositP5Boundary.oldFork_faces j p e _ h with h | h | h
  · exact closed_apart _ (DelayDepositP5Boundary.guide_closed p) g hg hl r j h
  · exact side_apart _ 0 g hg hl r j h
  · exact closed_apart _ (DelayDepositP5Boundary.launch_closed p) g hg hl r j h

private theorem U5_station_eq (g : Label) (hg : StationWire g) (hl : NotLaunch g) (r : Fin 4) (e : Direction 3) :
    P5SeamRepair.r5InventorySeam.fibre e (some (DelayDepositRepairLabels.boundaryRendered g r))=
      R5Inventory.r5Inventory.fibre e (some (DelayDepositRepairLabels.boundaryRendered g r)) := by
  apply P5SeamRepair.r5InventorySeam_fibre_eq
  · intro j p _
    exact station_ne_oldFork g hg hl r j p e
  · intro j p _
    unfold P5SeamRepair.seamFork P5ForkReplacementDesign.newFork
    split_ifs
    · intro h
      exact side_apart _ (j+2) g hg hl r 2
        (by simpa only [DelayDepositP5Boundary.seamLabel_eq] using (Option.some.inj h).symm)
    · exact station_ne_oldFork g hg hl r j p e

private theorem F_station_fibre (j r : Fin 4) (g : Label) (hg : StationWire g) (hl : NotLaunch g) (e : Direction 3) :
    (FamilyF0Structural.family j).fibre e (some (DelayDepositRepairLabels.boundaryRendered g r))=
      (DelayDepositFBoundary.dlyComponent j).fibre e
        (some (DelayDepositRepairLabels.boundaryRendered g r)) := by
  unfold Family.fibre
  rw [DelayDepositOldBoundary.F_stock]
  simp only [Finset.filter_union]
  change (((DelayDepositTravelBoundary.trvComponent j).fibre e
    (some (DelayDepositRepairLabels.boundaryRendered g r)) ∪
    (DelayDepositFBoundary.dlyComponent j).fibre e
    (some (DelayDepositRepairLabels.boundaryRendered g r))) ∪
    (DelayDepositLiftBoundary.lftComponent j).fibre e
    (some (DelayDepositRepairLabels.boundaryRendered g r))) ∪
    (DelayDepositTdmBoundary.tdmComponent j).fibre e
    (some (DelayDepositRepairLabels.boundaryRendered g r)) ∪
    (DelayDepositTdnBoundary.tdnComponent j).fibre e
    (some (DelayDepositRepairLabels.boundaryRendered g r))=_
  rw [trv_empty j r g hg hl e,lft_empty j r g hg hl e,
    tdm_empty j r g hg hl e,tdn_empty j r g hg hl e]
  simp
  rfl

private theorem old_station_fibre (g : Label) (hg : StationWire g) (hl : NotLaunch g)
    (r : Fin 4) (e : Direction 3) (t : PhysicalTile 3 String) :
    t ∈ R5Inventory.r5Inventory.fibre ((FrameAction.standard String).rotDir r e)
      (some (DelayDepositRepairLabels.boundaryRendered g r)) ↔
    ∃u∈DelayStructuralInventory.delayFamily.fibre e (some g),
      DelayDepositFBoundary.dlyRenderedTile r u=t := by
  constructor
  · intro ht
    obtain ⟨hs,hf⟩:=(Inventory.mem_fibre (I:=R5Inventory.r5Inventory) (t:=t)).mp ht
    obtain ⟨k,hk⟩:=(Inventory.mem_stock (I:=R5Inventory.r5Inventory) (t:=t)).mp hs
    have member : t∈(R5Inventory.r5Inventory.family k).fibre
        ((FrameAction.standard String).rotDir r e)
        (some (DelayDepositRepairLabels.boundaryRendered g r)) := Family.mem_fibre.mpr ⟨hk,hf⟩
    have notDeleted : ¬ P5ForkReplacementDesign.Delete6 t := by
      intro hd
      obtain ⟨j,p,_,rfl⟩:=(P5SeamRepair.delete6_iff t).mp hd
      exact station_ne_oldFork g hg hl r j p _ hf
    have installed := R5ExemptWorld.mem_installed_family_of_old hk notDeleted
    cases k with
    | f j =>
      change t ∈ (FamilyF0Structural.family j).fibre _ _ at member
      rw [F_station_fibre j r g hg hl] at member
      obtain ⟨rfl,u,hu,he⟩:=(dly_fibre g hg j r e t).mp member
      exact ⟨u,hu,he⟩
    | q6e j =>
      change t ∈ (R5Q6Lo3Q6EStructural.sourceFamily j).fibre _ _ at member
      rw [q6e_empty j r g hg hl] at member
      exact False.elim (Finset.notMem_empty t member)
    | z10b j =>
      rw [z10b_empty j r g hg hl] at member
      exact False.elim (Finset.notMem_empty t member)
    | _ =>
      have hm:=Family.mem_fibre.mpr ⟨installed,hf⟩
      rw [catalog_empty _ trivial g hg r] at hm
      exact False.elim (Finset.notMem_empty t hm)
  · rintro ⟨u,hu,rfl⟩
    have member := (dly_fibre g hg r r e _).mpr ⟨rfl,u,hu,rfl⟩
    rw [← F_station_fibre r r g hg hl] at member
    obtain ⟨hs,hf⟩:=Family.mem_fibre.mp member
    exact Inventory.mem_fibre.mpr ⟨Inventory.mem_stock.mpr ⟨R5Inventory.Fam.f r,hs⟩,hf⟩

/-- Exact whole-U* receiver projection for original nonlaunch station wires.
The physical frame, full native tile, and the actual receiving face survive
the catalogue, fork replacement, old-prefix deletion and repaired-N folds. -/
theorem star_station_fibre (g : Label) (hg : StationWire g) (hl : NotLaunch g)
    (r : Fin 4) (e : Direction 3) (t : PhysicalTile 3 String) :
    t ∈ DelayDepositRepairStock.starInventory.fibre ((FrameAction.standard String).rotDir r e)
      (some (DelayDepositRepairLabels.boundaryRendered g r)) ↔
    ∃u∈DelayStructuralInventory.delayFamily.fibre e (some g),
      DelayDepositFBoundary.dlyRenderedTile r u=t := by
  constructor
  · intro ht
    obtain ⟨hs,hf⟩:=(Inventory.mem_fibre (I:=DelayDepositRepairStock.starInventory) (t:=t)).mp ht
    rcases (DelayDepositRepairStock.mem_star_iff t).mp hs with ⟨hs,_⟩ | hn
    · have old : t∈P5SeamRepair.r5InventorySeam.fibre
          ((FrameAction.standard String).rotDir r e)
          (some (DelayDepositRepairLabels.boundaryRendered g r)) := Inventory.mem_fibre.mpr ⟨hs,hf⟩
      rw [U5_station_eq g hg hl r] at old
      exact (old_station_fibre g hg hl r e t).mp old
    · have hn' := (DelayDepositRepairInternal.mem_newFibre _ _ t).mpr ⟨hn,hf⟩
      rw [new_station_empty g hg r] at hn'
      exact False.elim (Finset.notMem_empty t hn')
  · intro native
    have old := (old_station_fibre g hg hl r e t).mpr native
    rw [← U5_station_eq g hg hl r] at old
    obtain ⟨hs,hf⟩:=(Inventory.mem_fibre (I:=P5SeamRepair.r5InventorySeam) (t:=t)).mp old
    have notE : t∉DelayDepositRepairStock.E := by
      intro hE
      exact removed_no_station t hE g hg r _ hf
    exact Inventory.mem_fibre.mpr ⟨(DelayDepositRepairStock.mem_star_iff t).mpr (Or.inl ⟨hs,notE⟩),hf⟩



/-- The original RouteOK cut at a symbolic ordinal. This only exposes the
existing source certificate; it creates no new path or occupancy premise. -/
private theorem route_step_at {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L) (i : Nat) :
    ∀ (A : Finset (Position 3)) (xs : List (PhysicalMove 3 L)),
      RouteOK S index A xs → ∀hi : i+1<xs.length,
      ∃d,LocalStepOK S index (DelayStructuralIndexedRoute.occupiedAfter A (xs.take i))
        ⟨xs[i]'(by omega),d,xs[i+1]'hi⟩ := by
  induction i with
  | zero =>
    intro A xs route bound
    cases xs with
    | nil => simp at bound
    | cons a xs =>
      cases xs with
      | nil => simp at bound
      | cons b rest => simpa only [List.take_zero,DelayStructuralIndexedRoute.occupiedAfter,List.foldl_nil,Nat.zero_add,List.getElem_cons_succ,List.getElem_cons_zero] using route.1
  | succ i ih =>
    intro A xs route bound
    cases xs with
    | nil => simp at bound
    | cons a xs =>
      cases xs with
      | nil => simp at bound
      | cons b rest =>
        have hbound : i+1<(b::rest).length := by simp only [List.length_cons] at bound ⊢;omega
        obtain ⟨d,step⟩:=ih (insert a.1 A) (b::rest) route.2 hbound
        refine ⟨d,?_⟩
        simpa only [List.take_succ_cons,DelayStructuralIndexedRoute.occupiedAfter,List.foldl_cons,
          List.getElem_cons_succ] using step

private abbrev stationState (run : DelayRun) (column : Fin run.word.bits.length) : DState :=
  Engine.stateAt (.delay run.initial) run.word.bits column.val
private abbrev stationNative (run : DelayRun) (column : Fin run.word.bits.length) :=
  DelayStructuralStation.stationPiece run.mode run.parity (stationState run column)
    (run.word.bits[column.val]'column.isLt)
private theorem station_route (run : DelayRun) (column : Fin run.word.bits.length) :
    RouteOK PassDriverDelayStage.J.refDly (canonicalIndex PassDriverDelayStage.J.refDly.tileSet)
      (DelayStructuralStationRoute.stationInitial run.mode run.parity (stationState run column)
        (run.word.bits[column.val]'column.isLt) (decide (column.val+1=run.word.bits.length)))
      (stationNative run column) := by
  have h:=DelayStructuralStationRoute.wholeStation_route
    PassDriverDelayStage.J.refDly PassDriverDelayStage.J.refDly_tileSet PassDriverDelayStage.J.refDly_pos
    run.mode run.parity (stationState run column) (run.word.bits[column.val]'column.isLt)
    (decide (column.val+1=run.word.bits.length))
  rw [DelayStructuralStationRoute.wholeStation_template] at h
  exact h
private def stationIndex (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column) : Fin (stationNative run column).length :=
  ⟨r.index.val,by
    have h:=r.index.isLt
    simpa only [source,SourcePiece.moves,List.length_map,stationNative,stationState] using h⟩
private theorem station_move (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column) :
    r.localMove=(Position.translate (columnOrigin run.word.bits.length column.val)
        ((stationNative run column)[(stationIndex run column r source).val]).1,
      DelayDepositFBoundary.dlyRenderedTile r.frame.turn
        ((stationNative run column)[(stationIndex run column r source).val]).2) := by
  unfold Occurrence.localMove
  simp only [source,SourcePiece.moves,List.getElem_map,stationNative,stationState,stationIndex]
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}
private theorem station_strip_mem_Blk (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column) :
    r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val)
      (DelayStructuralPassDriver.readGuard (run.word.bits[column.val]'column.isLt)))∈
        (AuthSource.outgoing r : AuthSource code hcode hseed).Blk ∧
    r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val)
      (DelayStructuralPassDriver.exitGuard (decide (column.val+1=run.word.bits.length))))∈
        (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  constructor
  all_goals
    unfold AuthSource.Blk
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    have hs : stage (AuthSource.outgoing r : AuthSource code hcode hseed)=
        some (.outgoing ⟨run.word,.delay run⟩ r.frame) := by
      simp only [stage,source,SourcePiece.context]
    rw [hs]
    change _∈(needs hcode hseed (.outgoing ⟨run.word,.delay run⟩ r.frame)).map Need.position
    unfold needs
  · apply List.mem_map.mpr
    refine ⟨⟨.read column.val (run.word.bits.get column),_⟩,?_,rfl⟩
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨column,List.mem_finRange column,?_⟩
    exact List.mem_cons_self
  · apply List.mem_map.mpr
    refine ⟨⟨.exit column.val (decide (column.val+1=run.word.bits.length)),_⟩,?_,rfl⟩
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨column,List.mem_finRange column,?_⟩
    exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem station_prefix_mem_Blk (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column)
    (q : Position 3) (member : q∈((stationNative run column).take r.index.val).map Prod.fst) :
    r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val) q)∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply R5StarOutReturnRegistration.prior_mem_Blk
  simp only [source]
  change _∈(((stationNative run column).map (fun m=>(Position.translate
    (columnOrigin run.word.bits.length column.val) m.1,delayTile r.frame.turn m.2))).take r.index.val).map _
  rw [←List.map_take,List.map_map]
  obtain ⟨m,hm,hq⟩:=List.mem_map.mp member
  exact List.mem_map.mpr ⟨m,hm,congrArg (fun q=>r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val) q)) hq⟩


open R5StarOutgoingPassWriters R5StarOutgoingStationChain
private theorem earlier_station_writer (T : Tower raw N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column)
    (earlier : Fin run.word.bits.length) (less : earlier.val<column.val)
    (index : Fin ((SourcePiece.delayStation run earlier).moves r.frame.turn).length) :
    ∃ (b : history.NonseedOccurrence) (hb : history.rank b≤history.rank a) (w : Occurrence),
      (T.1 b (lt_of_le_of_lt hb ha)).source=.outgoing w ∧
      w.source=.delayStation run earlier ∧ w.frame=r.frame ∧ w.index.val=index.val := by
  exact station_chain_writer T
    (R5StarDelayStripWriters.delayFamily (code:=code) (hcode:=hcode) (hseed:=hseed) run)
    column.val column rfl a ha r registered source earlier index.val (Or.inl ⟨less,index.isLt⟩)
private theorem earlier_station_last (run : DelayRun) (column : Fin run.word.bits.length)
    (j : Fin 4) :
    ∃i : Fin ((SourcePiece.delayStation run column).moves j).length,
      (((SourcePiece.delayStation run column).moves j).get i).1=
        Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 1 0) := by
  have last:=R5StarArmParents.delay_station_last run.mode run.parity
    (stationState run column) (run.word.bits[column.val]'column.isLt)
  have head:=R5StarArmParents.delay_station_head run.mode run.parity
    (stationState run column) (run.word.bits[column.val]'column.isLt)
  change (stationNative run column).head?=some _ at head
  have nonempty : stationNative run column≠[]:=by intro empty; rw [empty] at head; cases head
  have positive:=List.length_pos_of_ne_nil nonempty
  let i : Fin ((SourcePiece.delayStation run column).moves j).length :=
    ⟨(stationNative run column).length-1,by simpa only [SourcePiece.moves,List.length_map] using (show (stationNative run column).length-1<(stationNative run column).length by omega)⟩
  refine ⟨i,?_⟩
  have eq : (stationNative run column)[(stationNative run column).length-1]=
      (pos 31 1 0,DelayStructuralStation.forkTile run.mode run.parity
        (stationState run column) (run.word.bits[column.val]'column.isLt)) := by
    rw [List.getLast?_eq_getElem?] at last
    simpa only [List.getElem?_eq_getElem (show (stationNative run column).length-1<(stationNative run column).length by omega),Option.some.injEq] using last
  simp only [SourcePiece.moves,List.get_eq_getElem,List.getElem_map,i]
  change (Position.translate (columnOrigin run.word.bits.length column.val)
    ((stationNative run column)[(stationNative run column).length-1]).1)=_
  rw [eq]


private theorem changed_lo_no_exit (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : PhysicalMove 3 Label)
    (member : x∈(if p==.odd then DelayStructuralReturn.oddLoTail mu p s b
      else DelayStructuralReturn.evenLoTail mu p s b)) :
    DelayStructuralExitReceivers.NoExitWire
      (DelayStructuralStation.changedLoTile mu p s b x.1 x.2) := by
  cases p with
  | even =>
    simp only [show (Parity.even==Parity.odd)=false from rfl,Bool.false_eq_true,ite_false,
      DelayStructuralReturn.evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals
      intro e g exit face
      rcases e with ⟨axis,sign⟩
      fin_cases axis <;> cases sign <;>
        simp [DelayStructuralStation.changedLoTile,DelayStructuralStore.tile2,
          xm,xp,ym,yp,zm,zp,pos] at face
      all_goals subst g; simp [DelayStructuralExitReceivers.isExitWire] at exit
  | odd =>
    simp only [show (Parity.odd==Parity.odd)=true from rfl,ite_true,
      DelayStructuralReturn.oddLoTail,List.mem_singleton] at member
    subst x
    intro e g exit face
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [DelayStructuralStation.changedLoTile,DelayStructuralStore.tile2,
        xm,xp,ym,yp,zm,zp,pos] at face
    all_goals subst g; simp [DelayStructuralExitReceivers.isExitWire] at exit
private theorem return_piece_no_exit (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : PhysicalMove 3 Label) (member : x∈DelayStructuralStation.nativeReturnPiece mu p s b) :
    DelayStructuralExitReceivers.NoExitWire x.2 := by
  simp only [DelayStructuralStation.nativeReturnPiece,List.mem_append] at member
  rcases member with path | tail
  · exact DelayStructuralExitReceivers.noExitWire_nativeReturnPath mu p s b x path
  · obtain ⟨m,hm,rfl⟩:=List.mem_map.mp tail
    exact changed_lo_no_exit mu p s b m hm
private theorem reader_exit_face (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (role : DelayStructuralReader.Role) (e : Direction 3) (g : Label)
    (exit : DelayStructuralExitReceivers.isExitWire g=true)
    (face : DelayStructuralReader.readerTile mu p s b role e=some g) :
    role=.lu ∧ e=zm := by
  cases role <;> simp only [DelayStructuralReader.readerTile] at face
  all_goals split_ifs at face <;> cases face <;> simp_all [DelayStructuralExitReceivers.isExitWire]
private theorem guide_no_exit (mu : Mode) (p : Parity) (s : DState) (i : Fin 63) :
    DelayStructuralExitReceivers.NoExitWire (DelayStructuralGuide.guideTile mu p s i) := by
  intro e g exit face
  simp only [DelayStructuralGuide.guideTile] at face
  split_ifs at face <;> cases face <;> simp_all [DelayStructuralExitReceivers.isExitWire]

/-- Before the actual fork, the only exit-wire face is the first reader's
assigned input. In particular no hidden reset or LO3 output is discarded. -/
private theorem station_prefix_exit (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label)
    (member : m∈DelayStructuralStation.nativeStationPiece mu p s b++
      DelayStructuralGuide.guidePiece mu p (delta s b).2)
    (e : Direction 3) (g : Label) (exit : DelayStructuralExitReceivers.isExitWire g=true)
    (face : m.2 e=some g) : m.1=pos (-1) 1 1 ∧ e=zm := by
  simp only [DelayStructuralStation.nativeStationPiece,List.mem_append] at member
  rcases member with ((reader | store) | ret) | guide
  · obtain ⟨role,_,eq⟩:=List.mem_map.mp reader
    have tile : DelayStructuralReader.readerTile mu p s b role=m.2:=congrArg Prod.snd eq
    obtain ⟨rfl,he⟩:=reader_exit_face mu p s b role e g exit ((congrFun tile e).trans face)
    exact ⟨(congrArg Prod.fst eq).symm,he⟩
  · exact False.elim (DelayStructuralExitReceivers.noExitWire_nativeStorePiece mu p s b m store e g exit face)
  · exact False.elim (return_piece_no_exit mu p s b m ret e g exit face)
  · obtain ⟨i,_,eq⟩:=List.mem_map.mp guide
    have tile : DelayStructuralGuide.guideTile mu p (delta s b).2 i=m.2:=congrArg Prod.snd eq
    exact False.elim (guide_no_exit mu p (delta s b).2 i e g exit ((congrFun tile e).trans face))


private theorem station_choice_none (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column) : r.choice=none := by
  have h:=r.choice_eq
  have hf : r.source.choiceReached r.index.val=false := by
    generalize r.index.val=k
    rw [source];rfl
  rw [hf] at h
  cases hc : r.choice with
  | none => rfl
  | some v => rw [hc] at h;cases h
private theorem station_serial_target (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column) (ref : EntryRef)
    (more : r.index.val+1<(stationNative run column).length) :
    ∃after : Occurrence,SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.frame=r.frame ∧ after.predecessorLocal=r.localMove.1 ∧
      after.index.val=r.index.val+1 ∧ after.source=r.source := by
  have bound : r.index.val+1<(r.source.moves r.frame.turn).length := by
    simpa only [source,SourcePiece.moves,List.length_map] using more
  let after : Occurrence:=⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,
    ⟨r.index.val+1,bound⟩,none,by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  refine ⟨after,SourceGraph.serial r after rfl rfl rfl ?_,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
  · exact R5StarOutReturnRegistration.choiceStep_of_eq r after
      (by change none=r.choice;rw [station_choice_none run column r source])
  · change (if h : r.index.val+1=0 then _ else _)=_
    rw [dif_neg (by omega)]
    rfl
private theorem station_nonexit_wire (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (member : m∈DelayStructuralStation.stationPiece mu p s b)
    (e : Direction 3) (g : Label) (face : m.2 e=some g)
    (notExit : DelayStructuralExitReceivers.isExitWire g≠true) :
    StationWire g ∧ NotLaunch g := by
  have forbid:=DelayStructuralStationExclusion.noForbidden_stationPiece mu p s b m member
  have wire : StationWire g := by
    cases g with
    | north mu port | guide mu p state port => trivial
    | resetStart mu p key => exact False.elim (notExit rfl)
    | west w => exact False.elim (forbid e (.west w) face)
    | route mu p k port => exact False.elim (forbid e (.route mu p k port) face)
    | gate mu p => exact False.elim (forbid e (.gate mu p) face)
    | excursion mu p k port => exact False.elim (forbid e (.excursion mu p k port) face)
  refine ⟨wire,?_⟩
  intro nu q state equal
  apply notExit
  rw [equal]
  rfl
private theorem frame_place_injective (f : NativeFrame) : Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (QT.rhoPow f.turn.val)
  exact add_left_cancel h
private theorem input_of_neighbor (r : Occurrence) (e : Direction 3)
    (h : nbr r.position e=r.predecessorPosition) : r.inputFace=e := by
  let d:=(OwnedFrame.turnJ r.frame.turn).symm e
  have hd : r.frame.direction d=e := by
    change (OwnedFrame.turnJ r.frame.turn) ((OwnedFrame.turnJ r.frame.turn).symm e)=e
    exact Equiv.apply_symm_apply _ _
  have localEdge : nbr r.localMove.1 d=r.predecessorLocal := by
    apply frame_place_injective r.frame
    rw [←R5StarKeyedReturnContact.place_nbr]
    change nbr (r.frame.place r.localMove.1) (r.frame.direction d)=r.frame.place r.predecessorLocal
    rw [hd]
    exact h
  change r.frame.direction (PassDriverSelect.routeDirection r.localMove.1 r.predecessorLocal)=e
  rw [R5StarOrientationSelectInput.routeDirection_eq_of_nbr _ _ _ localEdge]
  exact hd


private theorem station_strip_parent_mem_Blk (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column) :
    r.frame.place (pos (-1) 1 0)∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have hs : stage (AuthSource.outgoing r : AuthSource code hcode hseed)=
      some (.outgoing r.source.context r.frame) := rfl
  rw [hs]
  change _∈(needs hcode hseed (.outgoing r.source.context r.frame)).map Need.position
  unfold needs
  refine List.mem_map.mpr ⟨⟨.parent,r.frame.place (pos (-1) 1 0)⟩,?_,rfl⟩
  simp [strip]
private theorem station_producer_not_birth (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column)
    (fresh : (history.placement c).position∉(AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (position : r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val)
      (pos (-1) 1 0))=(history.placement c).position) : False := by
  by_cases zero : column.val=0
  · have origin:=R5StarFupLinks.columnOrigin_eq column.isLt
    have place : Position.translate (columnOrigin run.word.bits.length column.val) (pos (-1) 1 0)=
        pos (-1) 1 0 := by
      rw [origin,zero]
      funext axis
      fin_cases axis <;> simp [Position.translate_apply,pos]
    rw [place] at position
    exact fresh (position ▸ station_strip_parent_mem_Blk run column r source)
  · let previous : Fin run.word.bits.length:=⟨column.val-1,by omega⟩
    have less : previous.val<column.val := by dsimp [previous];omega
    obtain ⟨index,hi⟩:=earlier_station_last run previous r.frame.turn
    obtain ⟨b,hb,w,hw,ws,wf,wi⟩:=earlier_station_writer T a ha r registered run column source previous less index
    have writer:=writer_position w (.delayStation run previous) r.frame index ws wf wi
    rw [hi] at writer
    have same : Position.translate (columnOrigin run.word.bits.length previous.val) (pos 31 1 0)=
        Position.translate (columnOrigin run.word.bits.length column.val) (pos (-1) 1 0) := by
      rw [R5StarFupLinks.columnOrigin_eq previous.isLt,R5StarFupLinks.columnOrigin_eq column.isLt]
      have values : (column.val : Int)=(previous.val : Int)+1 := by dsimp [previous];omega
      funext axis
      fin_cases axis <;> simp [Position.translate_apply,pos] <;> omega
    rw [same] at writer
    have node:=(T.1 b (lt_of_le_of_lt hb ha)).node_eq
    rw [hw] at node
    have earlier : (history.placement b).position=w.position:=(congrArg Prod.fst node).symm
    exact R5StarSelectReturnRegistration.not_earlier_cell c b (by omega)
      (earlier.trans (writer.trans position))
private theorem station_occupied_not_birth (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column)
    (fresh : (history.placement c).position∉(AuthSource.outgoing r : AuthSource code hcode hseed).Blk)
    (q : Position 3)
    (member : q∈DelayStructuralIndexedRoute.occupiedAfter
      (DelayStructuralStationRoute.stationInitial run.mode run.parity (stationState run column)
        (run.word.bits[column.val]'column.isLt) (decide (column.val+1=run.word.bits.length)))
      ((stationNative run column).take r.index.val))
    (position : r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val) q)=
      (history.placement c).position) : False := by
  rw [DelayStructuralIndexedRoute.mem_occupiedAfter] at member
  rcases member with initial | earlier
  · simp only [DelayStructuralStationRoute.stationInitial,DelayStructuralPassDriver.driver,
      Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at initial
    rcases initial with (read | exit) | producer
    · subst q
      exact fresh (position ▸ (station_strip_mem_Blk run column r source).1)
    · subst q
      exact fresh (position ▸ (station_strip_mem_Blk (code:=code) (hcode:=hcode) (hseed:=hseed) run column r source).2)
    · subst q
      exact station_producer_not_birth T c hc a ha r registered run column source fresh position
  · exact fresh (position ▸ station_prefix_mem_Blk run column r source q earlier)


private theorem translated_nbr (v q : Position 3) (d : Direction 3) :
    nbr (Position.translate v q) d=Position.translate v (nbr q d) := by
  funext axis
  simp only [nbr,Position.translate_apply]
  omega
private theorem native_incoming (parent child : PhysicalTile 3 Label) (d : Direction 3) (g : Label)
    (owned : child∈DelayStructuralInventory.delayFamily.stock)
    (sender : parent d=some g) (receiver : child d.opposite=some g) :
    child∈incomingTiles PassDriverDelayStage.J.refDly parent d := by
  apply mem_incomingTiles.mpr
  refine ⟨owned,?_⟩
  change 0<PassDriverDelayStage.J.unitGlue.bond (child d.opposite) (parent d)
  rw [receiver,sender,GluePhysics.bond_same]
  exact Nat.one_pos
private theorem raw_station_internal_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column)
    (more : r.index.val+1<(stationNative run column).length) :
    ∃after : Occurrence,SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩:=R5StarInteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a<N:=hc ▸ ha
  have reg : (T.1 a haN).source=.outgoing r:=registered
  let m : PhysicalMove 3 Label:=(stationNative run column)[r.index.val]'(by omega)
  let next : PhysicalMove 3 Label:=(stationNative run column)[r.index.val+1]'more
  let A:=DelayStructuralStationRoute.stationInitial run.mode run.parity (stationState run column)
    (run.word.bits[column.val]'column.isLt) (decide (column.val+1=run.word.bits.length))
  let B:=DelayStructuralIndexedRoute.occupiedAfter A ((stationNative run column).take r.index.val)
  obtain ⟨out,step⟩:=route_step_at PassDriverDelayStage.J.refDly
    (canonicalIndex PassDriverDelayStage.J.refDly.tileSet) r.index.val A
    (stationNative run column) (station_route run column) more
  change LocalStepOK PassDriverDelayStage.J.refDly (canonicalIndex PassDriverDelayStage.J.refDly.tileSet)
    B ⟨m,out,next⟩ at step
  let e:=(raw.parent c).direction.opposite
  let d:=((FrameAction.standard String).rotDir r.frame.turn).symm e
  have he : e=(FrameAction.standard String).rotDir r.frame.turn d:=
    (Equiv.apply_symm_apply _ _).symm
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength R5Platform.glue.interactionLaw r.tile (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=R5StarOrientationProjection.positive_faces _ _ _ positive
  have move:=station_move run column r source
  change r.localMove=(Position.translate (columnOrigin run.word.bits.length column.val) m.1,
    DelayDepositFBoundary.dlyRenderedTile r.frame.turn m.2) at move
  have world : r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val)
      (nbr m.1 d))=(history.placement c).position := by
    rw [←translated_nbr,←R5StarKeyedReturnContact.place_nbr]
    change nbr (r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val) m.1))
      ((FrameAction.standard String).rotDir r.frame.turn d)=_
    rw [←he,position,Occurrence.position,move]
  change r.localMove.2 e=some label at face
  rw [move] at face
  simp only [Prod.snd,DelayDepositFBoundary.dlyRenderedTile_face,he,Equiv.symm_apply_apply] at face
  obtain ⟨g,nativeFace,spelled⟩:=Option.map_eq_some_iff.mp face
  have notExit : DelayStructuralExitReceivers.isExitWire g≠true := by
    intro exit
    let pre:=DelayStructuralStation.nativeStationPiece run.mode run.parity (stationState run column)
      (run.word.bits[column.val]'column.isLt)++
      DelayStructuralGuide.guidePiece run.mode run.parity (delta (stationState run column)
        (run.word.bits[column.val]'column.isLt)).2
    have length : (stationNative run column).length=pre.length+1 := by
      simp only [stationNative,DelayStructuralStation.stationPiece,pre,List.length_append,List.length_singleton]
    have bound : r.index.val<pre.length:=by omega
    have member : m∈pre := by
      dsimp only [m]
      have shape : stationNative run column=pre++[(pos 31 1 0,
          DelayStructuralStation.forkTile run.mode run.parity (stationState run column)
            (run.word.bits[column.val]'column.isLt))] := rfl
      simpa only [shape,List.getElem_append_left bound] using
        (List.getElem_mem bound : pre[r.index.val]∈pre)
    obtain ⟨atFirst,back⟩:=station_prefix_exit run.mode run.parity (stationState run column)
      (run.word.bits[column.val]'column.isLt) m member d g exit nativeFace
    have producer : nbr m.1 d=pos (-1) 1 0 :=
      (congrArg₂ nbr atFirst back).trans (by decide +kernel)
    rw [producer] at world
    exact station_producer_not_birth T c hc a haN r reg run column source fresh world
  have member : m∈stationNative run column:=List.getElem_mem (by omega)
  obtain ⟨wire,launch⟩:=station_nonexit_wire run.mode run.parity (stationState run column)
    (run.word.bits[column.val]'column.isLt) m member d g nativeFace notExit
  have opposite : (FrameAction.standard String).rotDir r.frame.turn d.opposite=e.opposite := by
    rw [he]
    exact OwnedFrame.turnJ_opp _ _
  have actualFibre : (history.placement c).tile∈DelayDepositRepairStock.starInventory.fibre
      ((FrameAction.standard String).rotDir r.frame.turn d.opposite)
      (some (DelayDepositRepairLabels.boundaryRendered g r.frame.turn)) := by
    rw [opposite,spelled]
    exact Inventory.mem_fibre.mpr ⟨stock,recv⟩
  obtain ⟨u,hu,rendered⟩:=(star_station_fibre g wire launch r.frame.turn d.opposite _).mp actualFibre
  obtain ⟨nativeStock,nativeRecv⟩:=Family.mem_fibre.mp hu
  have incoming:=native_incoming m.2 u d g nativeStock nativeFace nativeRecv
  have selected : d=out := by
    by_contra different
    rcases step.2.2.2 d different with blocked | empty
    · exact station_occupied_not_birth T c hc a haN r reg run column source fresh _ blocked world
    · rw [←indexedIncoming_eq_incomingTiles PassDriverDelayStage.J.refDly
        (canonicalIndex PassDriverDelayStage.J.refDly.tileSet)
        (canonicalIndex_checkB PassDriverDelayStage.J.refDly.tileSet),empty] at incoming
      exact Finset.notMem_empty _ incoming
  have nextTile : u=next.2 := by
    rw [selected,←indexedIncoming_eq_incomingTiles PassDriverDelayStage.J.refDly
      (canonicalIndex PassDriverDelayStage.J.refDly.tileSet)
      (canonicalIndex_checkB PassDriverDelayStage.J.refDly.tileSet),step.2.2.1] at incoming
    exact Finset.mem_singleton.mp incoming
  obtain ⟨after,graph,href,hpar,none,frame,pred,index,same⟩:=
    station_serial_target run column r source (.birth (history.rank c)) more
  have afterMove:=station_move run column after (same.trans source)
  have data : after.localMove=(Position.translate (columnOrigin run.word.bits.length column.val) next.1,
      DelayDepositFBoundary.dlyRenderedTile r.frame.turn next.2) := by
    simpa only [stationIndex,index,frame] using afterMove
  have edge : nbr r.position e=after.position := by
    change nbr (r.frame.place r.localMove.1) e=after.frame.place after.localMove.1
    rw [move,data,frame,he]
    change nbr (r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val) m.1))
      (OwnedFrame.turnJ r.frame.turn d)=r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val) next.1)
    rw [R5StarKeyedReturnContact.place_nbr,translated_nbr,selected,step.1]
  have predecessor : after.predecessorPosition=r.position := by
    change after.frame.place after.predecessorLocal=r.frame.place r.localMove.1
    rw [frame,pred]
  have input : after.inputFace=e.opposite := input_of_neighbor after e.opposite
    (by rw [predecessor,←edge];exact nbr_nbr_opposite _ _)
  have child : (history.placement c).tile=after.tile := by
    change _=after.localMove.2
    rw [data,←nextTile]
    exact rendered.symm
  refine ⟨after,⟨graph,hpar,predecessor.symm,?_,?_⟩,href,hpar,none,
    Prod.ext (position.trans edge) child⟩
  · rw [input,←edge];exact nbr_nbr_opposite _ _
  · refine ⟨label,?_,?_⟩
    · rw [input,←child];exact recv
    · rw [input,Direction.opposite_opposite]
      change r.localMove.2 e=some label
      rw [move]
      simp only [Prod.snd,DelayDepositFBoundary.dlyRenderedTile_face,he,Equiv.symm_apply_apply,
        nativeFace,Option.map_some]
      exact congrArg some spelled

private theorem station_final_move (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.localMove=(Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 1 0),
      DelayDepositFBoundary.dlyRenderedTile r.frame.turn
        (DelayStructuralStation.forkTile run.mode run.parity (stationState run column)
          (run.word.bits[column.val]'column.isLt))) := by
  have bound : r.index.val<(stationNative run column).length := (stationIndex run column r source).isLt
  have length : r.index.val+1=(stationNative run column).length := by
    simpa only [source,SourcePiece.moves,List.length_map] using last
  have h:=R5StarArmParents.delay_station_last run.mode run.parity (stationState run column)
    (run.word.bits[column.val]'column.isLt)
  rw [List.getLast?_eq_getElem?] at h
  have index : (stationNative run column).length-1=r.index.val:=by omega
  change (stationNative run column)[(stationNative run column).length-1]?=some _ at h
  rw [index,List.getElem?_eq_getElem bound] at h
  have move:=station_move run column r source
  simpa only [stationIndex,Option.some.inj h] using move

private theorem station_fork_back_block (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val) (pos 30 1 0))∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply station_prefix_mem_Blk run column r source
  let pre:=DelayStructuralStation.nativeStationPiece run.mode run.parity (stationState run column)
    (run.word.bits[column.val]'column.isLt)++
    DelayStructuralGuide.guidePiece run.mode run.parity (delta (stationState run column)
      (run.word.bits[column.val]'column.isLt)).2
  have shape : stationNative run column=pre++[(pos 31 1 0,
      DelayStructuralStation.forkTile run.mode run.parity (stationState run column)
        (run.word.bits[column.val]'column.isLt))] := rfl
  have length : r.index.val=pre.length := by
    have h : r.index.val+1=(stationNative run column).length := by
      simpa only [source,SourcePiece.moves,List.length_map] using last
    rw [shape,List.length_append,List.length_singleton] at h
    omega
  rw [shape,length,List.take_append,List.take_length,Nat.sub_self,List.take_zero,List.append_nil]
  apply List.mem_map.mpr
  refine ⟨(pos 30 1 0,DelayStructuralGuide.guideTile run.mode run.parity
    (delta (stationState run column) (run.word.bits[column.val]'column.isLt)).2 62),?_,rfl⟩
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨(62 : Fin 63),List.mem_finRange _,?_⟩
  have point : FanStructuralGuide.thisPoint 62=(30,1,0):=by decide +kernel
  simp only [point]

private theorem local_head_of_placed (f : NativeFrame) (xs : List StringMove) (m : StringMove)
    (head : (R5StarDeliveryMoves.placed f xs).head?=some (f.place m.1,m.2)) : xs.head?=some m := by
  simp only [R5StarDeliveryMoves.placed,List.head?_map] at head
  cases h : xs.head? with
  | none => rw [h] at head;cases head
  | some x =>
    rw [h,Option.map_some,Option.some.injEq] at head
    injection head with hp ht
    exact congrArg some (Prod.ext (frame_place_injective f hp) ht)

private theorem station_join_target (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column) (ref : EntryRef)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length)
    (piece : SourcePiece) (context : piece.context=r.source.context)
    (noChoice : piece.choiceReached 0=false)
    (join : PieceJoin r.source piece) (m : StringMove)
    (head : (piece.moves r.frame.turn).head?=some m)
    (producer : piece.producer=r.localMove.1) :
    ∃after : Occurrence,SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.frame=r.frame ∧ after.predecessorPosition=r.position ∧ after.localMove=m := by
  have positive : 0<(piece.moves r.frame.turn).length := by
    cases h : piece.moves r.frame.turn with
    | nil => rw [h] at head;cases head
    | cons x xs => simp
  let after : Occurrence:=⟨ref,r.ref,piece,r.frame,by
      unfold SourcePiece.FrameCompatible;rw [context];exact r.frame_eq,
    by rw [context];exact r.nonemptyWord,⟨0,positive⟩,none,noChoice.symm⟩
  have data : after.localMove=m := by
    change (piece.moves r.frame.turn)[0]'positive=m
    rw [List.head?_eq_getElem?] at head
    exact Option.some.inj ((List.getElem?_eq_getElem positive).symm.trans head)
  refine ⟨after,SourceGraph.join r after join rfl last rfl ?_,rfl,rfl,rfl,rfl,?_,data⟩
  · unfold JoinChoice
    rw [source]
    cases piece <;> exact (station_choice_none run column r source).symm
  · change r.frame.place piece.producer=r.frame.place r.localMove.1
    rw [producer]

private theorem station_join_finish (c : history.NonseedOccurrence) (r after : Occurrence)
    (graph : SourceGraph r after) (href : after.ref=.birth (history.rank c))
    (hpar : after.parent=r.ref) (hchoice : after.choice=none)
    (pred : after.predecessorPosition=r.position) (e : Direction 3)
    (position : (history.placement c).position=nbr r.position e)
    (edge : nbr r.position e=after.position)
    (label : String) (output : r.tile e=some label)
    (recv : (history.placement c).tile e.opposite=some label)
    (child : (history.placement c).tile=after.tile) :
    ∃after : Occurrence,SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have input : after.inputFace=e.opposite:=input_of_neighbor after e.opposite
    (by rw [pred,←edge];exact nbr_nbr_opposite _ _)
  refine ⟨after,⟨graph,hpar,pred.symm,?_,?_⟩,href,hpar,hchoice,Prod.ext (position.trans edge) child⟩
  · rw [input,←edge];exact nbr_nbr_opposite _ _
  · refine ⟨label,?_,?_⟩
    · rw [input,←child];exact recv
    · rw [input,Direction.opposite_opposite];exact output

private theorem column_step (run : DelayRun) (column next : Fin run.word.bits.length)
    (succ : next.val=column.val+1) :
    stationState run next=(delta (stationState run column) (run.word.bits[column.val]'column.isLt)).2 := by
  have h:=R5StarArmParents.engine_stateAt_next (.delay run.initial) run.word.bits column.val column.isLt
  simpa only [stationState,succ,Engine.delta,Engine.State] using h
private theorem column_final (run : DelayRun) (column : Fin run.word.bits.length)
    (final : column.val+1=run.word.bits.length) :
    run.finalState=(delta (stationState run column) (run.word.bits[column.val]'column.isLt)).2 :=
  R5StarArmParents.engine_finalState_last (.delay run.initial) run.word.bits column.val column.isLt final

private theorem column_origin_next (L : Nat) (c d : Fin L) (next : d.val=c.val+1) :
    Position.translate (columnOrigin L c.val) (pos 31 1 1)=
      Position.translate (columnOrigin L d.val) (pos (-1) 1 1) := by
  rw [R5StarFupLinks.columnOrigin_eq c.isLt,R5StarFupLinks.columnOrigin_eq d.isLt]
  funext axis
  fin_cases axis <;> simp [Position.translate_apply,pos,next] <;> omega
private theorem column_origin_last (L : Nat) (c : Fin L) (last : c.val+1=L) :
    columnOrigin L c.val=columnOrigin L (L-1) := by congr 1;omega

private theorem idle_head_local (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (f : NativeFrame) (positive : 0<run.word.bits.length) :
    ((SourcePiece.delayIdle run phase key).moves f.turn).head?=some
      (Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1)) (pos 31 2 0),
        DelayDepositFBoundary.dlyRenderedTile f.turn
          (DelayStructuralPassDriver.headTile run.mode run.parity run.finalState)) := by
  have live : run.key.live=true:=by rw [key];rfl
  have hp:=R5StarArmParents.delay_prefix_head run.mode run.parity run.key live 31 0
  have tile : DelayStructuralPassDriver.headTile run.mode run.parity run.finalState=
      DelayStructuralRoutePrefix.prefixTile run.mode run.parity run.key 31 0
        (DelayStructuralRouteEntry.firstIndex 31 0 run.key live) := by
    unfold DelayStructuralPassDriver.headTile
    change (((DelayStructuralRoutePrefix.prefixPiece run.mode run.parity run.key 31 0).head?).map Prod.snd).getD _ = _
    rw [hp]
    rfl
  have h:=R5StarArmParents.delayIdle_head run phase key f
  have origin : pos (-1+32*(run.word.bits.length : Int)) 2 0=
      Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1)) (pos 31 2 0) := by
    rw [R5StarFupLinks.columnOrigin_eq (by omega)]
    funext axis
    fin_cases axis <;> simp [Position.translate_apply,pos] <;> omega
  apply local_head_of_placed f
  rw [tile]
  -- The indexed prefix tile is translation invariant; the source head keeps its full tile.
  have shifted : DelayStructuralRoutePrefix.prefixTile run.mode run.parity (.idle phase)
      (-1+32*(run.word.bits.length : Int)) 0
      (DelayStructuralRouteEntry.firstIndex (-1+32*(run.word.bits.length : Int)) 0 (.idle phase) rfl)=
      DelayStructuralRoutePrefix.prefixTile run.mode run.parity run.key 31 0
        (DelayStructuralRouteEntry.firstIndex 31 0 run.key live) := by
    have shifted:=DelayStructuralRouteTranslate.prefixTile_eq run.mode run.parity run.key
      (-1+32*(run.word.bits.length : Int))
      (DelayStructuralRouteEntry.firstIndex (-1+32*(run.word.bits.length : Int)) 0 run.key live)
    have keys : (⟨.idle phase,rfl⟩ : {k : DKey // k.live=true})=⟨run.key,live⟩ :=
      Subtype.ext key.symm
    have same:=congrArg (fun k : {k : DKey // k.live=true}=>
      DelayStructuralRoutePrefix.prefixTile run.mode run.parity k.val
        (-1+32*(run.word.bits.length : Int)) 0
        (DelayStructuralRouteEntry.firstIndex (-1+32*(run.word.bits.length : Int)) 0 k.val k.property)) keys
    exact same.trans shifted
  dsimp only at h
  rw [origin,shifted] at h
  exact h

private theorem new_head_local (run : DelayRun)
    (dep : ∃ph b first final,run.key=.deposit ph b first final) (f : NativeFrame) :
    ((SourcePiece.delayNew run dep).moves f.turn).head?=some
      (Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1)) (pos 31 2 0),
        DelayDepositRepairStock.newTile (depositParams run dep) f.turn
          (DelayDepositRepairInternal.firstIndex (depositParams run dep))) := by
  apply local_head_of_placed f
  have h:=R5StarArmParents.delayNew_head run dep f
  have point : DelayStructuralRoutePrefix.point (DelayDepositRepairStock.newPoints (depositParams run dep))
      (DelayDepositRepairInternal.firstIndex (depositParams run dep))=(31,2,0) := by
    obtain ⟨rest,eq⟩:=DelayDepositRepairStock.newPoints_start (depositParams run dep)
    simp only [DelayStructuralRoutePrefix.point,DelayDepositRepairInternal.firstIndex,eq,List.getElem_cons_zero]
  simpa only [point,DelayStructuralStageGeometry.pointPosition] using h

private theorem raw_station_final_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃after : Occurrence,SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩:=R5StarInteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a<N:=hc ▸ ha
  have reg : (T.1 a haN).source=.outgoing r:=registered
  let e:=(raw.parent c).direction.opposite
  let d:=((FrameAction.standard String).rotDir r.frame.turn).symm e
  have he : e=(FrameAction.standard String).rotDir r.frame.turn d:=
    (Equiv.apply_symm_apply _ _).symm
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength R5Platform.glue.interactionLaw r.tile (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=R5StarOrientationProjection.positive_faces _ _ _ positive
  have move:=station_final_move run column r source last
  have output : r.tile e=some label:=face
  change r.localMove.2 e=some label at face
  rw [move] at face
  simp only [Prod.snd,DelayDepositFBoundary.dlyRenderedTile_face,he,Equiv.symm_apply_apply] at face
  obtain ⟨g,nativeFace,spelled⟩:=Option.map_eq_some_iff.mp face
  have world : r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val)
      (nbr (pos 31 1 0) d))=(history.placement c).position := by
    rw [←translated_nbr,←R5StarKeyedReturnContact.place_nbr]
    change nbr (r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 1 0)))
      ((FrameAction.standard String).rotDir r.frame.turn d)=_
    rw [←he,position,Occurrence.position,move]
  have branches : (d=xm ∧ g=.guide run.mode run.parity
        (delta (stationState run column) (run.word.bits[column.val]'column.isLt)).2 .fork) ∨
      (d=zp ∧ g=.north run.mode (.lo run.parity
        (delta (stationState run column) (run.word.bits[column.val]'column.isLt)).2 3)) ∨
      (d=yp ∧ g=.resetStart run.mode run.parity (resetToken
        (delta (stationState run column) (run.word.bits[column.val]'column.isLt)).2)) := by
    simp only [DelayStructuralStation.forkTile] at nativeFace
    split_ifs at nativeFace with hx hz hy
    · exact Or.inl ⟨hx,(Option.some.inj nativeFace).symm⟩
    · exact Or.inr (Or.inl ⟨hz,(Option.some.inj nativeFace).symm⟩)
    · exact Or.inr (Or.inr ⟨hy,(Option.some.inj nativeFace).symm⟩)
  rcases branches with ⟨back,rfl⟩ | ⟨north,rfl⟩ | ⟨reset,rfl⟩
  · rw [back,show nbr (pos 31 1 0) xm=pos 30 1 0 by decide +kernel] at world
    exact False.elim (fresh (world ▸ station_fork_back_block T c hc a haN r reg run column source last))
  · by_cases final : column.val+1=run.word.bits.length
    · have blocked:=(station_strip_mem_Blk (code:=code) (hcode:=hcode) (hseed:=hseed) run column r source).2
      simp only [final,decide_true,DelayStructuralPassDriver.exitGuard,ite_true] at blocked
      rw [north,show nbr (pos 31 1 0) zp=pos 31 1 1 by decide +kernel] at world
      exact False.elim (fresh (world ▸ blocked))
    · let next : Fin run.word.bits.length:=⟨column.val+1,by have:=column.isLt;omega⟩
      have state:=column_step run column next rfl
      let piece : SourcePiece:=.delayStation run next
      let m : StringMove:=(Position.translate (columnOrigin run.word.bits.length next.val) (pos (-1) 1 1),
        DelayDepositFBoundary.dlyRenderedTile r.frame.turn
          (DelayStructuralReader.readerTile run.mode run.parity (stationState run next)
            (run.word.bits[next.val]'next.isLt) .lu))
      have head : (piece.moves r.frame.turn).head?=some m := by
        change Option.map (fun x : PhysicalMove 3 Label=>
          (Position.translate (columnOrigin run.word.bits.length next.val) x.1,
            delayTile r.frame.turn x.2)) (stationNative run next).head?=some m
        rw [R5StarArmParents.delay_station_head]
        rfl
      have prod : piece.producer=r.localMove.1 := by
        rw [move]
        change Position.translate (columnOrigin run.word.bits.length next.val) (pos (-1) 1 0)=
          Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 1 0)
        rw [R5StarFupLinks.columnOrigin_eq next.isLt,R5StarFupLinks.columnOrigin_eq column.isLt]
        funext axis
        fin_cases axis <;> simp [Position.translate_apply,pos,next] <;> omega
      obtain ⟨after,graph,href,hpar,none,frame,pred,data⟩:=station_join_target run column r source
        (.birth (history.rank c)) last piece (by rw [source];rfl) rfl
        (by rw [source];exact PieceJoin.delayNext run column next rfl) m head prod
      have edge : nbr r.position e=after.position := by
        change nbr (r.frame.place r.localMove.1) e=after.frame.place after.localMove.1
        rw [move,data,frame,he,north]
        change nbr (r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 1 0)))
          (OwnedFrame.turnJ r.frame.turn zp)=r.frame.place m.1
        rw [R5StarKeyedReturnContact.place_nbr,translated_nbr,
          show nbr (pos 31 1 0) zp=pos 31 1 1 by decide +kernel,column_origin_next _ column next rfl]
      have child : (history.placement c).tile=after.tile := by
        have member:=Inventory.mem_fibre.mpr ⟨stock,recv⟩
        rw [←spelled,he,north] at member
        simp only [DelayDepositRepairContacts.frame_zp] at member
        change (history.placement c).tile∈DelayDepositRepairStock.starInventory.fibre zm
          (some (DelayDepositRepairLabels.boundaryRendered (.north run.mode (.lo run.parity
            (delta (stationState run column) (run.word.bits[column.val]'column.isLt)).2 3)) r.frame.turn)) at member
        rw [R5StarDelayTailRegistration.star_lo3_fibre] at member
        have eq:=Finset.mem_singleton.mp member
        change _=after.localMove.2
        rw [data]
        dsimp only [m]
        rw [state]
        exact eq
      exact station_join_finish c r after graph href hpar none pred e position edge label output recv child
  · by_cases final : column.val+1=run.word.bits.length
    · have state:=column_final run column final
      rw [←state] at spelled
      have prodColumn : columnOrigin run.word.bits.length column.val=
          columnOrigin run.word.bits.length (run.word.bits.length-1):=column_origin_last _ column final
      have producer : Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1))
          (pos 31 1 0)=r.localMove.1 := by rw [move,←prodColumn]
      have edgeAt : nbr r.position e=r.frame.place
          (Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1)) (pos 31 2 0)) := by
        change nbr (r.frame.place r.localMove.1) e=_
        rw [move,he,reset]
        change nbr (r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 1 0)))
          (OwnedFrame.turnJ r.frame.turn yp)=_
        rw [R5StarKeyedReturnContact.place_nbr,translated_nbr,
          show nbr (pos 31 1 0) yp=pos 31 2 0 by decide +kernel,prodColumn]
      have member : (history.placement c).tile∈DelayDepositRepairStock.starInventory.fibre
          ((FrameAction.standard String).rotDir r.frame.turn ym)
          (some (DelayDepositRepairLabels.boundaryRendered
            (.resetStart run.mode run.parity (resetToken run.finalState)) r.frame.turn)) := by
        rw [spelled,show ((FrameAction.standard String).rotDir r.frame.turn ym)=e.opposite from by
          rw [he,reset];exact OwnedFrame.turnJ_opp r.frame.turn yp]
        exact Inventory.mem_fibre.mpr ⟨stock,recv⟩
      cases key : run.key with
      | dormant =>
        have token : resetToken run.finalState=.dormant run.finalState := by
          unfold resetToken
          change (match run.key with | .dormant=>ResetToken.dormant run.finalState | k=>ResetToken.live k)=_
          rw [key]
        rw [token] at member
        rw [DelayDepositBoundaryEncoding.boundary_reset] at member
        change (history.placement c).tile∈DelayDepositRepairStock.starInventory.fibre _
          (some (DelayDepositP5Boundary.framedQuery (.reset run.mode run.parity (.dormant run.finalState)) r.frame.turn)) at member
        rw [DelayDepositRepairFibres.dormant_reset_empty] at member
        exact False.elim (Finset.notMem_empty _ member)
      | idle phase =>
        let piece : SourcePiece:=.delayIdle run phase key
        let m : StringMove:=(Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1)) (pos 31 2 0),
          DelayDepositFBoundary.dlyRenderedTile r.frame.turn
            (DelayStructuralPassDriver.headTile run.mode run.parity run.finalState))
        have head : (piece.moves r.frame.turn).head?=some m:=
          idle_head_local run phase key r.frame (by have:=column.isLt;omega)
        obtain ⟨after,graph,href,hpar,none,frame,pred,data⟩:=station_join_target run column r source
          (.birth (history.rank c)) last piece (by rw [source];rfl) rfl
          (by rw [source];exact PieceJoin.delayIdle run column final phase key) m head producer
        have live : run.key.live=true:=by rw [key];rfl
        rw [DelayStructuralRouteEntry.resetToken_live _ live] at member
        rw [DelayDepositBoundaryEncoding.boundary_reset] at member
        change (history.placement c).tile∈DelayDepositRepairStock.starInventory.fibre _
          (some (DelayDepositP5Boundary.framedQuery (.reset run.mode run.parity (.live run.key)) r.frame.turn)) at member
        unfold DelayRun.key at member
        rw [DelayDepositRepairFibres.idle_reset_fibre r.frame.turn run.mode run.parity run.finalState phase key] at member
        have child : (history.placement c).tile=after.tile := by
          change _=after.localMove.2
          rw [data]
          exact Finset.mem_singleton.mp member
        have edge : nbr r.position e=after.position := by
          change _=after.frame.place after.localMove.1
          rw [data,frame]
          exact edgeAt
        exact station_join_finish c r after graph href hpar none pred e position edge label output recv child
      | deposit ph bit first lastBit =>
        let dep : ∃ph b first final,run.key=.deposit ph b first final:=⟨ph,bit,first,lastBit,key⟩
        let piece : SourcePiece:=.delayNew run dep
        let m : StringMove:=(Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1)) (pos 31 2 0),
          DelayDepositRepairStock.newTile (depositParams run dep) r.frame.turn
            (DelayDepositRepairInternal.firstIndex (depositParams run dep)))
        have head : (piece.moves r.frame.turn).head?=some m:=new_head_local run dep r.frame
        obtain ⟨after,graph,href,hpar,none,frame,pred,data⟩:=station_join_target run column r source
          (.birth (history.rank c)) last piece (by rw [source];rfl) rfl
          (by rw [source];exact PieceJoin.delayNew run column final dep) m head producer
        have live : run.key.live=true:=by rw [key];rfl
        rw [DelayStructuralRouteEntry.resetToken_live _ live] at member
        rw [DelayDepositBoundaryEncoding.boundary_reset] at member
        change (history.placement c).tile∈DelayDepositRepairStock.starInventory.fibre _
          (some (DelayDepositP5Boundary.framedQuery (.reset (depositParams run dep).1 (depositParams run dep).2.1
            (.live (DelayDepositRepairStock.key (depositParams run dep)))) r.frame.turn)) at member
        rw [DelayDepositRepairFibres.deposit_reset_fibre] at member
        have child : (history.placement c).tile=after.tile := by
          change _=after.localMove.2
          rw [data]
          exact Finset.mem_singleton.mp member
        have edge : nbr r.position e=after.position := by
          change _=after.frame.place after.localMove.1
          rw [data,frame]
          exact edgeAt
        exact station_join_finish c r after graph href hpar none pred e position edge label output recv child
    · have blocked:=(station_strip_mem_Blk (code:=code) (hcode:=hcode) (hseed:=hseed) run column r source).2
      simp only [final,decide_false,DelayStructuralPassDriver.exitGuard,ite_false] at blocked
      rw [reset,show nbr (pos 31 1 0) yp=pos 31 2 0 by decide +kernel] at world
      exact False.elim (fresh (world ▸ blocked))

/-- Complete registration at every ordinal and column of the original
DELAY source station, including all actual final-fork continuations. -/
theorem raw_delay_station_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column) :
    ∃after : Occurrence,SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  by_cases more : r.index.val+1<(stationNative run column).length
  · exact raw_station_internal_node T c hc a ha parent r registered run column source more
  · have length : (r.source.moves r.frame.turn).length=(stationNative run column).length := by
      simp only [source,SourcePiece.moves,List.length_map,stationNative,stationState]
    have last : r.index.val+1=(r.source.moves r.frame.turn).length:=by have:=r.index.isLt;omega
    exact raw_station_final_node T c hc a ha parent r registered run column source last

/-- Original raw DELAY-station parent admission; every occupancy and full
receiver fact is produced from its source and strict earlier Tower. -/
theorem raw_delay_station_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,href,hparent,none,node⟩:=
    raw_delay_station_node T c hc a ha parent r registered run column source
  have binding:=(prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.outgoing after) node.symm
    (outgoing_none_bound after c href none) trivial ?_ ?_ ?_
  · change after.parent=.birth (history.rank a)
    exact hparent.trans binding.1
  · rw [registered];exact AuthSourceEdge.outgoing r after successor
  · intro d hd;cases hd


end
end Tile.Section4.Round3.R5StarDelayStationRegistration
#check @Tile.Section4.Round3.R5StarDelayStationRegistration.dly_preimage
#check @Tile.Section4.Round3.R5StarDelayStationRegistration.dly_fibre
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.dly_preimage
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.dly_fibre
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.has_Y

#check @Tile.Section4.Round3.R5StarDelayStationRegistration.catalog_empty
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.query_head
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.catalog_empty

#check @Tile.Section4.Round3.R5StarDelayStationRegistration.q6e_empty
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.q6e_empty

#check @Tile.Section4.Round3.R5StarDelayStationRegistration.z10b_empty
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.z10b_empty

#check @Tile.Section4.Round3.R5StarDelayStationRegistration.trv_empty
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.trv_empty

#check @Tile.Section4.Round3.R5StarDelayStationRegistration.tdm_empty
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.tdm_empty

#check @Tile.Section4.Round3.R5StarDelayStationRegistration.removed_no_station
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.removed_no_station

#check @Tile.Section4.Round3.R5StarDelayStationRegistration.new_station_empty
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.new_station_empty

#check @Tile.Section4.Round3.R5StarDelayStationRegistration.star_station_fibre
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.star_station_fibre

#check @Tile.Section4.Round3.R5StarDelayStationRegistration.station_route
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.station_route

#check @Tile.Section4.Round3.R5StarDelayStationRegistration.station_move
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.station_move

#check @Tile.Section4.Round3.R5StarDelayStationRegistration.station_strip_mem_Blk
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.station_strip_mem_Blk

#check @Tile.Section4.Round3.R5StarDelayStationRegistration.station_prefix_mem_Blk
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.station_prefix_mem_Blk

#check @Tile.Section4.Round3.R5StarDelayStationRegistration.raw_station_internal_node
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.raw_station_internal_node

#check @Tile.Section4.Round3.R5StarDelayStationRegistration.raw_delay_station_node
#check @Tile.Section4.Round3.R5StarDelayStationRegistration.raw_delay_station_admitted
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.raw_station_final_node
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.raw_delay_station_node
#print axioms Tile.Section4.Round3.R5StarDelayStationRegistration.raw_delay_station_admitted
