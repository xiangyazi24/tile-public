/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarArmConsistent
import Tile.Section4.Round3.R5StarTravelAdjacentConsistent
import Tile.Section4.Round3.R5StarShearBoundaryConsistent

/-! Actual adjacent distinct TRAVEL legs retain their root's written-word
coupling. Position transport preserves the two original full moves and uses
neither equality of word metadata nor a new outgoing handoff assumption. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarArmAdjacentConsistent
open Tile.ATAM Tile.Geometry
open Tile.Section4.U4
open Tile.Checker.TreeStock (pos)
open R5StarOutgoingSource (SourcePiece StringMove WordVersion RunContext RunKind NativeFrame Engine)
open R5StarOutgoingSource.Dispatch (Root)
open R5StarOutgoingEnvelope (At fr cK mk0 wTrv)
open R5StarOutgoingLegs (segAt legAt len)
open R5StarTravelWord (stageVal stageWord chainVals slot)
open R5TravelRouteOK (modeAt)
open FanStructuralWord (chainId)

private theorem place_inj (f : NativeFrame) : Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (QT.rhoPow f.turn.val)
  exact add_left_cancel h

private theorem shift_shift (f : NativeFrame) (a b : Position 3) :
    (f.shift a).shift b = f.shift (a+b) :=
  congrArg (fun origin => (⟨origin,f.turn⟩ : NativeFrame))
    (R5StarPredSeams.frame_shift_place f a b)

private theorem fr_shift_to (n : Nat) (root : Root) (bay : Fin 3)
    (s idx i j : Nat) (hdz : (legAt n bay idx).dz = 0) :
    (fr n root bay s idx i).shift (pos 0 (17*((j:Int)-i)) 0) =
      fr n root bay s idx j := by
  have h := R5StarOutgoingFrames.legFrame_advance n
    (Paper.GridLayout.slice.embed root.word.sender) s (legAt n bay idx)
    (i:Int) ((j:Int)-i)
  have hi : (i:Int)+((j:Int)-i) = j := by ring
  simpa only [fr,hdz,zero_mul,hi] using h

/-- Native frame difference across an actual TRAVEL-to-TRAVEL interface,
with arbitrary original pass indices. -/
private theorem travel_frames
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame}
    (hseg : segAt bay idx = .trv stage)
    (hnextseg : segAt bay (idx+1) = .trv (stage+1))
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s (idx+1) j Q.context g) :
    g = f.shift (pos 0 (17*((stageVal n (chainId bay) stage:Int)+1+j-i)) 0) := by
  obtain ⟨_,hhi,hdz⟩ := R5StarOutgoingLegs.trv_leg n bay hA.1 hseg
  obtain ⟨_,_,hdz'⟩ := R5StarOutgoingLegs.trv_leg n bay hB.1 hnextseg
  have h0 := fr_shift_to n root bay s idx i (stageVal n (chainId bay) stage) hdz
  have h1 := R5StarOutgoingEnvelope.seam' n root bay s hB.1
    (R5StarOutgoingEnvelope.not_dly_trv hseg) hhi hdz
  have h2 := fr_shift_to n root bay s (idx+1) 0 j hdz'
  rw [R5StarArmConsistent.at_frame_eq hA,R5StarArmConsistent.at_frame_eq hB]
  calc
    fr n root bay s (idx+1) j =
        (fr n root bay s (idx+1) 0).shift (pos 0 (17*(j:Int)) 0) := by
      simpa only [Nat.cast_zero,sub_zero] using h2.symm
    _ = ((fr n root bay s idx (stageVal n (chainId bay) stage)).shift (pos 0 17 0)).shift
        (pos 0 (17*(j:Int)) 0) := by rw [h1]
    _ = (((fr n root bay s idx i).shift
        (pos 0 (17*((stageVal n (chainId bay) stage:Int)-i)) 0)).shift (pos 0 17 0)).shift
        (pos 0 (17*(j:Int)) 0) := by rw [h0]
    _ = (fr n root bay s idx i).shift
        (pos 0 (17*((stageVal n (chainId bay) stage:Int)+1+j-i)) 0) := by
      rw [shift_shift,shift_shift]
      congr 1
      funext d
      fin_cases d <;> simp [pos] <;> ring

private theorem travel_source_mem (P : SourcePiece) (w : WordVersion)
    (p : DelayStructuralControl.Parity) (mode : TravelTrvR5Key.Mode)
    (hc : P.context = ⟨w,.travel p mode⟩) (turn : Fin 4)
    (a : StringMove) (ha : a ∈ P.moves turn) :
    a ∈ (R5StarArmPasses.travelPieces w p mode).flatMap fun P => P.moves turn := by
  classical
  cases P
  case travelStation w0 p0 mode0 c =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.travel.injEq] at hc
    obtain ⟨rfl,rfl,rfl⟩ := hc
    apply List.mem_flatMap.mpr
    refine ⟨.travelStation w0 p0 mode0 c,?_,ha⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩)
  case travelRoute w0 p0 mode0 key live =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.travel.injEq] at hc
    obtain ⟨rfl,rfl,rfl⟩ := hc
    have hex : ∃ key, TravelTrvR5Control.finalKey (Engine.finalState (.travel mode0) w0.bits) =
        some (.live key) := ⟨key,live⟩
    have hchoice : hex.choose = key :=
      TravelTrvR5Control.FinalKey.live.inj (Option.some.inj (hex.choose_spec.symm.trans live))
    apply List.mem_flatMap.mpr
    refine ⟨.travelRoute w0 p0 mode0 key live,?_,ha⟩
    simp only [R5StarArmPasses.travelPieces,dif_pos hex,List.mem_append,List.mem_singleton,hchoice]
    exact Or.inr trivial
  all_goals simp [SourcePiece.context] at hc

/-- Original same-root At witnesses supply the output bits, parity and
frames needed by the checked four-way native TRAVEL geometry. This covers
all three adjacent distinct TRAVEL-leg interfaces without metadata equality. -/
theorem adjacent_travel_legs_source_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hseg : segAt bay idx = .trv stage)
    (hnextseg : segAt bay (idx+1) = .trv (stage+1))
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s (idx+1) j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  have hclA := hA.2.2.2.2
  have hclB := hB.2.2.2.2
  rw [hseg] at hclA
  rw [hnextseg] at hclB
  obtain ⟨_,hi,⟨p,hkind⟩,hbits⟩ := hclA
  obtain ⟨_,hj,⟨p',hkind'⟩,hbits'⟩ := hclB
  have hframe := travel_frames hseg hnextseg hA hB
  intro he
  rw [hframe,R5StarPredSeams.frame_shift_place] at he
  have hp := place_inj f he
  have boxA := (R5StarArmConsistent.at_source_local_box hA ha).2
  have boxB := (R5StarArmConsistent.at_source_local_box hB hb).2
  rw [hseg] at boxA
  rw [hnextseg] at boxB
  change R5ChainFootprint.stdBox n (R5StarOutgoingFrames.ptOf a.1) at boxA
  change R5ChainFootprint.stdBox n (R5StarOutgoingFrames.ptOf b.1) at boxB
  have hy := congrFun hp (1 : Fin 3)
  simp [pos] at hy
  have hfinal : i = stageVal n (chainId bay) stage ∧ j=0 := by
    have haY := boxA.2.2.1
    have haY' := boxA.2.2.2.1
    have hbY := boxB.2.2.1
    have hbY' := boxB.2.2.2.1
    change -1 ≤ a.1 1 at haY
    change a.1 1 ≤ 25 at haY'
    change -1 ≤ b.1 1 at hbY
    change b.1 1 ≤ 25 at hbY'
    constructor <;> omega
  obtain ⟨rfl,rfl⟩ := hfinal
  have hparA := hA.2.2.2.1
  have hparB := hB.2.2.2.1
  rw [hkind] at hparA
  rw [hkind'] at hparB
  change p.toBool = _ at hparA
  change p'.toBool = _ at hparB
  rw [R5StarOutgoingEnvelope.phi_succ_trv hA.1 hseg] at hparB
  have hpar : p'=p.flip := by
    have ht : p'.toBool = p.flip.toBool := by
      rw [R5StarOutgoingEnvelope.toBool_flip']
      exact hparB.trans (R5StarOutgoingEnvelope.bit_flip hparA).symm
    cases p <;> cases p' <;> cases ht <;> rfl
  subst p'
  have hprogram : stage+1 < (chainVals n (chainId bay)).length ∧
      R5TravelRouteOK.prog (slot (chainId bay) stage+1) = some .n := by
    obtain ⟨_,hn⟩ := R5StarOutgoingLegs.next_trv n bay hA.1 hseg
    rcases hn with ⟨hlen,hpk⟩ | ⟨_,hsn,_⟩
    · rcases hpk with ⟨hpk,hsn⟩ | ⟨hpk,hsn⟩ | ⟨hpk,hsn⟩
      · exact ⟨hlen,hpk⟩
      · rw [hnextseg] at hsn; cases hsn
      · rw [hnextseg] at hsn; cases hsn
    · rw [hnextseg] at hsn; cases hsn
  have hout := (R5StarTravelWord.travel_exit (cK root bay) (mk0 root bay) n
    (chainId bay) stage hprogram.1 .n hprogram.2 rfl).1
  have hcouple : Q.context.word.bits = Engine.output
      (.travel (modeAt (stageVal n (chainId bay) stage) (stageVal n (chainId bay) stage)))
      P.context.word.bits := by
    rw [hbits,hbits']
    exact hout.symm
  have hctxA : P.context = ⟨P.context.word,.travel p
      (modeAt (stageVal n (chainId bay) stage) (stageVal n (chainId bay) stage))⟩ :=
    congrArg (fun k => RunContext.mk P.context.word k) hkind
  have hctxB : Q.context = ⟨Q.context.word,.travel p.flip
      (modeAt (stageVal n (chainId bay) (stage+1)) 0)⟩ :=
    congrArg (fun k => RunContext.mk Q.context.word k) hkind'
  have hturn : g.turn=f.turn := by rw [hframe]; rfl
  have ha' := travel_source_mem P P.context.word p _ hctxA f.turn a ha
  have hb' := travel_source_mem Q Q.context.word p.flip _ hctxB f.turn b
    (by simpa only [hturn] using hb)
  apply R5StarTravelAdjacentConsistent.travel_written_next_bits_local_ne
    P.context.word Q.context.word p _ _ f.turn
    (by rw [hA.2.2.1]; exact R5StarOutgoingEnvelope.two_le_L n)
    hcouple a b ha' hb'
  simpa [pos] using hp


private theorem fr_shift_any (n : Nat) (root : Root) (bay : Fin 3)
    (s idx i j : Nat) :
    (fr n root bay s idx i).shift
      (pos 0 (17*((j:Int)-i)) ((legAt n bay idx).dz*((j:Int)-i))) =
        fr n root bay s idx j := by
  have h := R5StarOutgoingFrames.legFrame_advance n
    (Paper.GridLayout.slice.embed root.word.sender) s (legAt n bay idx)
    (i:Int) ((j:Int)-i)
  have hi : (i:Int)+((j:Int)-i)=j := by ring
  simpa only [fr,hi] using h

/-- Frame transport keeps the successor leg's actual internal shear;
only after collision narrowing will its first index be zero. -/
private theorem travel_successor_frames
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame}
    (hseg : segAt bay idx = .trv stage)
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s (idx+1) j Q.context g) :
    g = f.shift (pos 0 (17*((stageVal n (chainId bay) stage:Int)+1+j-i))
      ((legAt n bay (idx+1)).dz*j)) := by
  obtain ⟨_,hhi,hdz⟩ := R5StarOutgoingLegs.trv_leg n bay hA.1 hseg
  have h0 := fr_shift_to n root bay s idx i (stageVal n (chainId bay) stage) hdz
  have h1 := R5StarOutgoingEnvelope.seam' n root bay s hB.1
    (R5StarOutgoingEnvelope.not_dly_trv hseg) hhi hdz
  have h2 := fr_shift_any n root bay s (idx+1) 0 j
  rw [R5StarArmConsistent.at_frame_eq hA,R5StarArmConsistent.at_frame_eq hB]
  calc
    fr n root bay s (idx+1) j = (fr n root bay s (idx+1) 0).shift
        (pos 0 (17*(j:Int)) ((legAt n bay (idx+1)).dz*j)) := by
      simpa only [Nat.cast_zero,sub_zero] using h2.symm
    _ = ((fr n root bay s idx (stageVal n (chainId bay) stage)).shift (pos 0 17 0)).shift
        (pos 0 (17*(j:Int)) ((legAt n bay (idx+1)).dz*j)) := by rw [h1]
    _ = (((fr n root bay s idx i).shift
        (pos 0 (17*((stageVal n (chainId bay) stage:Int)-i)) 0)).shift (pos 0 17 0)).shift
        (pos 0 (17*(j:Int)) ((legAt n bay (idx+1)).dz*j)) := by rw [h0]
    _ = (fr n root bay s idx i).shift _ := by
      rw [shift_shift,shift_shift]
      congr 1
      funext d
      fin_cases d <;> simp [pos] <;> ring

private theorem travel_successor_narrow
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hseg : segAt bay idx = .trv stage)
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s (idx+1) j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb0 : -1 ≤ b.1 1) (hb1 : b.1 1 ≤ 25)
    (he : f.place a.1=g.place b.1) :
    i=stageVal n (chainId bay) stage ∧ j=0 ∧ g=f.shift (pos 0 17 0) := by
  have hf := travel_successor_frames hseg hA hB
  rw [hf,R5StarPredSeams.frame_shift_place] at he
  have hp := place_inj f he
  have hy := congrFun hp (1:Fin 3)
  simp [pos] at hy
  have hc := hA.2.2.2.2
  rw [hseg] at hc
  have hi := hc.2.1
  have box := (R5StarArmConsistent.at_source_local_box hA ha).2
  rw [hseg] at box
  change R5ChainFootprint.stdBox n (R5StarOutgoingFrames.ptOf a.1) at box
  have ha0 := box.2.2.1
  have ha1 := box.2.2.2.1
  change -1 ≤ a.1 1 at ha0
  change a.1 1 ≤ 25 at ha1
  have hh : i=stageVal n (chainId bay) stage ∧ j=0 := by constructor <;> omega
  refine ⟨hh.1,hh.2,?_⟩
  simpa only [hh.1,hh.2,Nat.cast_zero,mul_zero,add_zero,add_sub_cancel_left,mul_one] using hf

private theorem tdn_source_mem (P : SourcePiece) (w : WordVersion)
    (j : TdnStructuralCore.Pass) (p : Bool) (hc : P.context=⟨w,.tdn j p⟩)
    (turn : Fin 4) (a : StringMove) (ha : a ∈ P.moves turn) :
    a ∈ (R5StarArmPasses.passPieces ⟨w,.tdn j p⟩).flatMap (fun P => P.moves turn) := by
  cases P
  case tdnStation w0 j0 p0 c =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.tdn.injEq] at hc
    obtain ⟨rfl,rfl,rfl⟩ := hc
    exact List.mem_flatMap.mpr ⟨_,List.mem_append_left _
      (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩),ha⟩
  case tdnRoute w0 j0 p0 =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.tdn.injEq] at hc
    obtain ⟨rfl,rfl,rfl⟩ := hc
    exact List.mem_flatMap.mpr ⟨_,List.mem_append_right _ (List.mem_singleton_self _),ha⟩
  all_goals simp [SourcePiece.context] at hc

private theorem tdm_source_mem (P : SourcePiece) (w : WordVersion)
    (j : TdmStructuralCore.Pass) (mu p : Bool) (hc : P.context=⟨w,.tdm j mu p⟩)
    (turn : Fin 4) (a : StringMove) (ha : a ∈ P.moves turn) :
    a ∈ (R5StarArmPasses.passPieces ⟨w,.tdm j mu p⟩).flatMap (fun P => P.moves turn) := by
  cases P
  case tdmStation w0 j0 mu0 p0 c =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.tdm.injEq] at hc
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hc
    exact List.mem_flatMap.mpr ⟨_,List.mem_append_left _
      (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩),ha⟩
  case tdmRoute w0 j0 mu0 p0 =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.tdm.injEq] at hc
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hc
    exact List.mem_flatMap.mpr ⟨_,List.mem_append_right _ (List.mem_singleton_self _),ha⟩
  all_goals simp [SourcePiece.context] at hc

/-- All three original final TRAVEL-to-TDN interfaces. Canonical content
is used only by the source's final output theorem; metadata stay separate. -/
theorem travel_tdn_legs_source_ne
    {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid} {root : Root}
    {bay : Fin 3} {s idx i j stage : Nat} {P Q : SourcePiece}
    {f g : NativeFrame} {a b : StringMove}
    (hc : R5StarDispatchAnchor.CanonicalRoot code hcode root)
    (hseg : segAt bay idx=.trv stage) (hnextseg : segAt bay (idx+1)=.tdn)
    (hA : At code.tiles.length root bay s idx i P.context f)
    (hB : At code.tiles.length root bay s (idx+1) j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  intro he
  have boxB := (R5StarArmConsistent.at_source_local_box hB hb).2
  rw [hnextseg] at boxB
  obtain ⟨rfl,rfl,hframe⟩ := travel_successor_narrow hseg hA hB ha
    boxB.2.2.1 boxB.2.2.2.1 he
  have hclA := hA.2.2.2.2
  have hclB := hB.2.2.2.2
  rw [hseg] at hclA
  rw [hnextseg] at hclB
  obtain ⟨_,_,⟨p,hkind⟩,hbits⟩ := hclA
  obtain ⟨_,hj,pN,hkind',hbits'⟩ := hclB
  have hparA := hA.2.2.2.1
  have hparB := hB.2.2.2.1
  rw [hkind] at hparA
  rw [hkind'] at hparB
  change p.toBool=_ at hparA
  change pN=_ at hparB
  rw [R5StarOutgoingEnvelope.phi_succ_trv hA.1 hseg] at hparB
  have hpar : pN=p.flip.toBool := by
    rw [R5StarOutgoingEnvelope.toBool_flip']
    exact hparB.trans (R5StarOutgoingEnvelope.bit_flip hparA).symm
  rw [hpar] at hkind'
  have hlast : stage+1=(chainVals code.tiles.length (chainId bay)).length ∧
      ∃ pk, R5TravelRouteOK.prog (slot (chainId bay) stage+1)=some pk ∧ pk.isTdn=true := by
    obtain ⟨_,hn⟩ := R5StarOutgoingLegs.next_trv code.tiles.length bay hA.1 hseg
    rcases hn with ⟨_,hn⟩ | ⟨hlen,_,pk,hpk,ht,_⟩
    · rcases hn with ⟨_,hs⟩ | ⟨_,hs⟩ | ⟨_,hs⟩ <;> rw [hnextseg] at hs <;> cases hs
    · exact ⟨hlen,pk,hpk,ht⟩
  obtain ⟨pk,hpk,ht⟩ := hlast.2
  have hout := (R5StarTravelWord.travel_last (cK root bay) (mk0 root bay)
    code.tiles.length (chainId bay) stage (R5StarOutgoingEnvelope.canonical_cb hc)
    hlast.1 pk hpk ht).1
  have hcouple : Q.context.word.bits=Engine.output
      (.travel (modeAt (stageVal code.tiles.length (chainId bay) stage)
        (stageVal code.tiles.length (chainId bay) stage))) P.context.word.bits := by
    rw [hbits,hbits']
    exact hout.symm
  have hctxA : P.context=⟨P.context.word,.travel p _⟩ :=
    congrArg (fun k => RunContext.mk P.context.word k) hkind
  have hctxB : Q.context=⟨Q.context.word,.tdn ⟨_,hj⟩ p.flip.toBool⟩ :=
    congrArg (fun k => RunContext.mk Q.context.word k) hkind'
  have hturn : g.turn=f.turn := by rw [hframe]; rfl
  have ha' := travel_source_mem P P.context.word p _ hctxA f.turn a ha
  have hb' := tdn_source_mem Q Q.context.word _ _ hctxB f.turn b (by simpa only [hturn] using hb)
  apply R5StarShearBoundaryConsistent.travel_tdn_bits_local_ne P.context.word Q.context.word p _ _
    f.turn (by rw [hA.2.2.1]; exact R5StarOutgoingEnvelope.two_le_L _) hcouple a b ha' hb'
  rw [hframe,R5StarPredSeams.frame_shift_place] at he
  exact place_inj f he

/-- The original bay-2 TRAVEL stage-1 to TDM stage-2 interface. The
actual rooted clauses produce mode, pass, word and parity without a new premise. -/
theorem travel_tdm_legs_source_ne
    {n : Nat} {root : Root} {s i j : Nat} {P Q : SourcePiece}
    {f g : NativeFrame} {a b : StringMove}
    (hA : At n root 2 s 4 i P.context f)
    (hB : At n root 2 s 5 j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  have hseg : segAt 2 4=.trv 1 := rfl
  have hnextseg : segAt 2 5=.tdm 2 := rfl
  intro he
  have boxB := (R5StarArmConsistent.at_source_local_box hB hb).2
  rw [hnextseg] at boxB
  obtain ⟨rfl,rfl,hframe⟩ := travel_successor_narrow hseg hA hB ha
    boxB.2.2.1 boxB.2.2.2.1 he
  have hclA := hA.2.2.2.2
  have hclB := hB.2.2.2.2
  rw [hseg] at hclA
  rw [hnextseg] at hclB
  obtain ⟨_,_,⟨p,hkind⟩,hbits⟩ := hclA
  obtain ⟨_,hj,pN,hkind',hbits'⟩ := hclB
  have hparA := hA.2.2.2.1
  have hparB := hB.2.2.2.1
  rw [hkind] at hparA
  rw [hkind'] at hparB
  change p.toBool=_ at hparA
  change pN=_ at hparB
  rw [R5StarOutgoingEnvelope.phi_succ_trv hA.1 hseg] at hparB
  have hpar : pN=p.flip.toBool := by
    rw [R5StarOutgoingEnvelope.toBool_flip']
    exact hparB.trans (R5StarOutgoingEnvelope.bit_flip hparA).symm
  rw [hpar] at hkind'
  have hout := (R5StarTravelWord.travel_exit (cK root 2) (mk0 root 2) n
    (chainId 2) 1 (by simp [chainVals,chainId,ScaleR5.counters]) .tdm rfl rfl).1
  have hcouple : Q.context.word.bits=Engine.output
      (.travel (modeAt (stageVal n (chainId 2) 1) (stageVal n (chainId 2) 1)))
      P.context.word.bits := by
    rw [hbits,hbits']
    exact hout.symm
  have hctxA : P.context=⟨P.context.word,.travel p _⟩ :=
    congrArg (fun k => RunContext.mk P.context.word k) hkind
  have hctxB : Q.context=⟨Q.context.word,.tdm ⟨_,hj⟩ false p.flip.toBool⟩ :=
    congrArg (fun k => RunContext.mk Q.context.word k) hkind'
  have hturn : g.turn=f.turn := by rw [hframe]; rfl
  have ha' := travel_source_mem P P.context.word p _ hctxA f.turn a ha
  have hb' := tdm_source_mem Q Q.context.word _ _ _ hctxB f.turn b (by simpa only [hturn] using hb)
  apply R5StarShearBoundaryConsistent.travel_tdm_bits_local_ne P.context.word Q.context.word p _ _ _
    f.turn (by rw [hA.2.2.1]; exact R5StarOutgoingEnvelope.two_le_L _) hcouple a b ha' hb'
  rw [hframe,R5StarPredSeams.frame_shift_place] at he
  exact place_inj f he


private theorem lift_travel_frames
    {n : Nat} {root : Root} {bay : Fin 3} {s i j : Nat}
    {P Q : SourcePiece} {f g : NativeFrame}
    (hA : At n root bay s 1 i P.context f)
    (hB : At n root bay s 2 j Q.context g) :
    g=f.shift (pos 0 (17*(3+(j:Int)-i)) (7*(3-(i:Int)))) := by
  have hseg := R5StarOutgoingLegs.seg_one bay
  obtain ⟨_,hhi,hdz⟩ := R5StarOutgoingLegs.lift_leg n bay hA.1 hseg
  obtain ⟨_,_,hdz'⟩ := R5StarOutgoingLegs.trv_leg n bay hB.1
    (R5StarOutgoingLegs.seg_two bay)
  have h0 := fr_shift_any n root bay s 1 i 2
  have h1 := R5StarOutgoingEnvelope.seam' n root bay s hB.1
    (R5StarOutgoingEnvelope.not_dly_lift hseg) hhi hdz
  have h2 := fr_shift_to n root bay s 2 0 j hdz'
  rw [R5StarArmConsistent.at_frame_eq hA,R5StarArmConsistent.at_frame_eq hB]
  calc
    fr n root bay s 2 j = (fr n root bay s 2 0).shift (pos 0 (17*(j:Int)) 0) := by
      simpa only [Nat.cast_zero,sub_zero] using h2.symm
    _ = ((fr n root bay s 1 2).shift (pos 0 17 7)).shift (pos 0 (17*(j:Int)) 0) := by rw [h1]
    _ = (((fr n root bay s 1 i).shift (pos 0 (17*(2-(i:Int))) (7*(2-(i:Int))))).shift
        (pos 0 17 7)).shift (pos 0 (17*(j:Int)) 0) := by
      rw [←h0,hdz]
      simp only [Nat.cast_ofNat]
    _ = (fr n root bay s 1 i).shift _ := by
      rw [shift_shift,shift_shift]
      congr 1
      funext d
      fin_cases d <;> simp [pos] <;> ring

private theorem copy_source_move (P : SourcePiece) (p : DelayStructuralControl.Parity)
    (hk : P.context.kind=.copy p 1 false) (turn : Fin 4) (a : StringMove)
    (ha : a ∈ P.moves turn) : a ∈ (SourcePiece.copy P.context.word p 1 false).moves turn := by
  cases P
  case copy w0 p0 j0 mu0 =>
    simp only [SourcePiece.context,RunKind.copy.injEq] at hk
    obtain ⟨rfl,rfl,rfl⟩ := hk
    exact ha
  all_goals simp [SourcePiece.context] at hk

/-- The three original LIFT-leg exits are actual COPY1 sources. The
canonical root supplies only the first TRAVEL bit list; all final/first,
parity and +17/+7 frame data are derived from the two original At witnesses. -/
theorem lift_travel_legs_source_ne
    {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid} {root : Root}
    {bay : Fin 3} {s i j : Nat} {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hc : R5StarDispatchAnchor.CanonicalRoot code hcode root)
    (hA : At code.tiles.length root bay s 1 i P.context f)
    (hB : At code.tiles.length root bay s 2 j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  have hseg := R5StarOutgoingLegs.seg_one bay
  have hnextseg := R5StarOutgoingLegs.seg_two bay
  have hf := lift_travel_frames hA hB
  intro he
  rw [hf,R5StarPredSeams.frame_shift_place] at he
  have hp := place_inj f he
  have hy := congrFun hp (1:Fin 3)
  simp [pos] at hy
  have hclA := hA.2.2.2.2
  rw [hseg] at hclA
  have hi : i ≤ 2 := by
    rcases hclA.2 with ⟨hi,_,_⟩ | ⟨hi,_,_⟩ | ⟨hi,_,_⟩ <;> omega
  have boxA := (R5StarArmConsistent.at_source_local_box hA ha).2
  have boxB := (R5StarArmConsistent.at_source_local_box hB hb).2
  rw [hseg] at boxA
  rw [hnextseg] at boxB
  have hay0 := boxA.2.2.1
  have hay1 := boxA.2.2.2.1
  have hby0 := boxB.2.2.1
  have hby1 := boxB.2.2.2.1
  change -1 ≤ a.1 1 at hay0
  change a.1 1 ≤ 25 at hay1
  change -1 ≤ b.1 1 at hby0
  change b.1 1 ≤ 25 at hby1
  have hfinal : i=2 ∧ j=0 := by constructor <;> omega
  obtain ⟨rfl,rfl⟩ := hfinal
  have hframe : g=f.shift (pos 0 17 7) := by simpa using hf
  have hkindbits : (∃ p, P.context.kind=.copy p 1 false) ∧
      P.context.word.bits=R5StarOutgoingEnvelope.wLift root bay := by
    rcases hclA.2 with ⟨hi,_,_⟩ | ⟨hi,_,_⟩ | ⟨_,hk,hbits⟩
    · omega
    · omega
    · exact ⟨hk,hbits⟩
  obtain ⟨⟨p,hkind⟩,hbits⟩ := hkindbits
  have hclB := hB.2.2.2.2
  rw [hnextseg] at hclB
  obtain ⟨_,_,⟨p',hkind'⟩,hbits'⟩ := hclB
  have hparA := hA.2.2.2.1
  have hparB := hB.2.2.2.1
  rw [hkind] at hparA
  rw [hkind'] at hparB
  change p.toBool=_ at hparA
  change p'.toBool=_ at hparB
  norm_num only [R5StarOutgoingEnvelope.phi_one,R5StarOutgoingEnvelope.phi_two] at hparA hparB
  have hpar : p'=p.flip := by
    have ht : p'.toBool=p.flip.toBool := by
      rw [R5StarOutgoingEnvelope.toBool_flip']
      exact hparB.trans (R5StarOutgoingEnvelope.bit_flip hparA).symm
    cases p <;> cases p' <;> cases ht <;> rfl
  subst p'
  have hcouple : Q.context.word.bits=P.context.word.bits := by
    rw [hbits,hbits']
    exact R5StarTravelWord.stageWord_first (cK root bay) (mk0 root bay)
      code.tiles.length (chainId bay) (R5StarOutgoingEnvelope.canonical_cb hc)
  have hctxB : Q.context=⟨Q.context.word,.travel p.flip _⟩ :=
    congrArg (fun k => RunContext.mk Q.context.word k) hkind'
  have hturn : g.turn=f.turn := by rw [hframe]; rfl
  have ha' := copy_source_move P p hkind f.turn a ha
  have hb' := travel_source_mem Q Q.context.word p.flip _ hctxB f.turn b
    (by simpa only [hturn] using hb)
  apply R5StarShearBoundaryConsistent.copy1_travel_bits_local_ne P.context.word Q.context.word p _
    f.turn (by rw [hA.2.2.1]; exact R5StarOutgoingEnvelope.two_le_L _) hcouple a b ha' hb'
  simpa using hp

#check lift_travel_legs_source_ne
#print axioms lift_travel_legs_source_ne
#check travel_tdn_legs_source_ne
#check travel_tdm_legs_source_ne
#print axioms travel_tdn_legs_source_ne
#print axioms travel_tdm_legs_source_ne
#check adjacent_travel_legs_source_ne
#print axioms adjacent_travel_legs_source_ne
end Tile.Section4.Round3.R5StarArmAdjacentConsistent
