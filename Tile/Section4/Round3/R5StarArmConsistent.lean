/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTravelTightZ
import Tile.Section4.Round3.R5StarArmSerial
import Tile.Section4.Round3.R5StarCbpLevel
import Tile.Section4.Round3.R5StarColoredOneStep
import Tile.Section4.Round3.R5StarOutLiftConsistent
import Tile.Section4.Round3.R5StarOutConsistent
import Tile.Section4.Round3.R5StarTravelConsistent
import Tile.Section4.Round3.R5StarTdmTdnConsistent
import Tile.Section4.Round3.R5StarDelayCrossConsistent

/-! Source-faithful positional reduction for one actual outgoing arm.
The checked box witness concerns bounding rectangles only; it does not
claim that either displayed box point occurs in an emitted source list.
The actual At component extracts local boxes/frames and bounds same-leg gaps.
Nonadjacent legs use the corrected fixed layout and the tighter source z bound
for the sole intersecting rectangle pair. Full arm consistency still requires
the remaining same/adjacent-leg source comparisons.
The repaired DELAY box keeps its +20 east extent and y minimum -15.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarArmConsistent
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarOutgoingSource (NativeFrame SourcePiece StringMove RunContext RunKind DelayRun)
open R5StarOutgoingSource.Dispatch (Root)
open R5StarOutgoingLegs (Seg segAt legAt)
open R5StarOutgoingEnvelope (At fr)
open R5StarOutgoingFrames (ptOf legFrame)

/-- Exact old pass index for a collision of two broad standard rectangles. -/
def rectangleOldPass (n : Nat) : Int := RetentionR5Home.hz n - R5ChainFootprint.Rz n - 1
def rectangleOldPoint (n : Nat) : ScaleR5.Pt := (32 * RetentionR5Home.Lz n,5,-8)
def rectangleNewPoint (n : Nat) : ScaleR5.Pt := (32 * RetentionR5Home.Lz n,5,13)

private theorem rectangle_old_place (n : Nat) :
    (legAt n (2 : Fin 3) 2).place (rectangleOldPass n) (rectangleOldPoint n) =
      ((-17,-17,34) : ScaleR5.Pt) := by
  ext <;> simp [legAt,R5StarOutgoingLegs.chainLegAt,R5StarOutgoingLegs.chainOf,
    R5ChainFootprint.chain3,rectangleOldPass,rectangleOldPoint,R5ChainFootprint.yF,
    ScaleR5.px,RetentionR5Home.Leg.place,ScaleR5.rot,ScaleR5.rot1] <;> ring

private theorem rectangle_new_place (n : Nat) :
    (legAt n (2 : Fin 3) 9).place 6 (rectangleNewPoint n) =
      ((-17,-17,34) : ScaleR5.Pt) := by
  ext <;> simp [legAt,R5StarOutgoingLegs.chainLegAt,R5StarOutgoingLegs.chainOf,
    R5ChainFootprint.chain3,R5ChainFootprint.T33,rectangleNewPoint,
    RetentionR5Home.Leg.place,ScaleR5.rot,ScaleR5.rot1] <;> ring

/-- A symbolic counterexample to universal separation of nonadjacent
LEG RECTANGLES. It asserts neither membership in source moves nor any
collision between actual arm tiles. Actual legs2/9 are already separated
by R5StarTravelTightZ.at_leg2_leg9_disjoint using their tighter source z band. -/
theorem nonadjacent_standard_rectangles_overlap (n : Nat) :
    2+2 ≤ (9 : Nat) ∧ 9 < R5StarOutgoingLegs.len (2 : Fin 3) ∧
    R5ChainFootprint.stdBox n (rectangleOldPoint n) ∧
    R5ChainFootprint.stdBox n (rectangleNewPoint n) ∧
    (legAt n (2 : Fin 3) 2).lo ≤ rectangleOldPass n ∧
    rectangleOldPass n ≤ (legAt n (2 : Fin 3) 2).hi ∧
    (legAt n (2 : Fin 3) 9).lo ≤ (6 : Int) ∧
    (6 : Int) ≤ (legAt n (2 : Fin 3) 9).hi ∧
    (legAt n (2 : Fin 3) 2).place (rectangleOldPass n) (rectangleOldPoint n) =
      ((-17,-17,34) : ScaleR5.Pt) ∧
    (legAt n (2 : Fin 3) 9).place 6 (rectangleNewPoint n) =
      ((-17,-17,34) : ScaleR5.Pt) := by
  have hp := R5ChainFootprint.params n
  refine ⟨by decide,by decide,?_,?_,?_,?_,?_,?_,rectangle_old_place n,rectangle_new_place n⟩
  · simp only [R5ChainFootprint.stdBox,rectangleOldPoint]
    omega
  · simp only [R5ChainFootprint.stdBox,rectangleNewPoint]
    omega
  all_goals
    simp only [legAt,R5StarOutgoingLegs.chainLegAt,R5StarOutgoingLegs.chainOf,
      R5ChainFootprint.chain3,rectangleOldPass,List.getD_cons_zero,List.getD_cons_succ]
    omega

#check @nonadjacent_standard_rectangles_overlap
#print axioms nonadjacent_standard_rectangles_overlap

/-- The exact two checked source envelopes, before placement. -/
def LocalBox (n : Nat) (seg : Seg) (u : ScaleR5.Pt) : Prop :=
  match seg with
  | .dly _ => R5StarDelayCube.dlyBoxR n u
  | _ => R5ChainFootprint.stdBox n u

/-- The actual invariant fixes the native frame, including DELAY's
original entry frame and generation, without any occurrence metadata. -/
theorem at_frame_eq {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : RunContext} {f : NativeFrame} (hA : At n root bay s idx i ctx f) :
    f = fr n root bay s idx i := by
  obtain ⟨hidx,-,-,-,hcl⟩ := hA
  cases hseg : segAt bay idx with
  | out => rw [hseg] at hcl; exact hcl.2.1
  | lift => rw [hseg] at hcl; exact hcl.1
  | trv j => rw [hseg] at hcl; exact hcl.1
  | tdm j => rw [hseg] at hcl; exact hcl.1
  | tdn => rw [hseg] at hcl; exact hcl.1
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run,hctx,hf,hF,hg,-,-,-⟩ := hcl
    obtain ⟨-,hdz,-⟩ := R5StarOutgoingLegs.dly_leg n bay hidx hseg
    have hF0 : run.entryFrame = legFrame n
        (Paper.GridLayout.slice.embed root.word.sender) s (legAt n bay idx) 0 := by
      rw [hF]
      unfold fr
      simp
    rw [hf,R5StarOutgoingFrames.delay_frame n run hF0 hdz,hg]
    rfl

/-- Extract the installed source box directly from the same branch proof
as o_envelope. No box or liveness assumption is exposed to its caller. -/
theorem at_source_local_box {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hA : At n root bay s idx i P.context f) (ha : a ∈ P.moves f.turn) :
    f = fr n root bay s idx i ∧ LocalBox n (segAt bay idx) (ptOf a.1) := by
  refine ⟨at_frame_eq hA,?_⟩
  obtain ⟨hidx,-,hlen,-,hcl⟩ := hA
  have hL : 1 ≤ P.context.word.bits.length := by
    rw [hlen]
    have := R5StarOutgoingEnvelope.two_le_L n
    omega
  have hstd : (∀ run, P.context.kind ≠ .delay run) →
      R5ChainFootprint.stdBox n (ptOf a.1) := by
    intro hk
    have hb := R5StarOutgoingEnvelope.std_piece_box P hk hL f.turn ha
    rw [hlen] at hb
    exact hb
  cases hseg : segAt bay idx with
  | out =>
    rw [hseg] at hcl
    change R5ChainFootprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    rw [hcl.2.2.1] at hk
    cases hk
  | lift =>
    rw [hseg] at hcl
    change R5ChainFootprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    rcases hcl.2 with ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ <;>
      rw [hp] at hk <;> cases hk
  | trv j =>
    rw [hseg] at hcl
    change R5ChainFootprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    obtain ⟨-,-,⟨p,hp⟩,-⟩ := hcl
    rw [hp] at hk
    cases hk
  | tdm j =>
    rw [hseg] at hcl
    change R5ChainFootprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    obtain ⟨-,hi,p,hp,-⟩ := hcl
    rw [hp] at hk
    cases hk
  | tdn =>
    rw [hseg] at hcl
    change R5ChainFootprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    obtain ⟨-,hi,p,hp,-⟩ := hcl
    rw [hp] at hk
    cases hk
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run,hctx,-,-,-,-,-,-⟩ := hcl
    have hk : P.context.kind = .delay run := by rw [hctx]
    have hrl : run.word.bits.length = ScaleR5.wordLengthR5 n := by rw [←hlen,hctx]
    have hb := R5StarDelayCube.delay_moves_box P run hk
      (by rw [hrl]; have := R5StarOutgoingEnvelope.two_le_L n; omega) f.turn ha
    rw [hrl] at hb
    change R5StarDelayCube.dlyBoxR n (ptOf a.1)
    exact hb

/-- Source rotations are injective, via the checked native quarter turn. -/
theorem rot_injective (s : Nat) : Function.Injective (fun u : ScaleR5.Pt => ScaleR5.rot u s) := by
  intro u v he
  have hv := congrArg RetentionR5Home.vec he
  rw [R5StarOutgoingFrames.vec_rot,R5StarOutgoingFrames.vec_rot] at hv
  have hw := QuarterTurn.rotatePosition_injective (QT.rhoPow (s%4)) hv
  have hp := congrArg ptOf hw
  rcases u with ⟨ux,uy,uz⟩
  rcases v with ⟨vx,vy,vz⟩
  simpa [ptOf,RetentionR5Home.vec] using hp

/-- Same-leg collisions preserve the exact unrotated 17-pitch y equation. -/
theorem same_leg_y_eq (leg : RetentionR5Home.Leg) (i j : Int) (u v : ScaleR5.Pt)
    (he : leg.place i u = leg.place j v) :
    leg.y + 17*i + u.2.1 = leg.y + 17*j + v.2.1 := by
  change leg.T + ScaleR5.rot (leg.ox+u.1,leg.y+17*i+u.2.1,leg.z+leg.dz*i+u.2.2) leg.j =
    leg.T + ScaleR5.rot (leg.ox+v.1,leg.y+17*j+v.2.1,leg.z+leg.dz*j+v.2.2) leg.j at he
  have hl := rot_injective leg.j (add_left_cancel he)
  exact congrArg (fun q : ScaleR5.Pt => q.2.1) hl

/-- The exact actual frame translates source-site equality to equality of
leg cells in their common sender block. Both original full moves stay inputs. -/
theorem at_site_eq_leg {n : Nat} {root : Root} {bay : Fin 3} {s idx i idx' j : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx' j Q.context g)
    (he : f.place a.1 = g.place b.1) :
    (legAt n bay idx).place (i:Int) (ptOf a.1) =
      (legAt n bay idx').place (j:Int) (ptOf b.1) := by
  rw [at_frame_eq hA,at_frame_eq hB] at he
  unfold fr at he
  rw [R5StarOutgoingFrames.legFrame_place,R5StarOutgoingFrames.legFrame_place] at he
  exact rot_injective s (R5OutWindowGate.place_inj he)

/-- Largest pass gap not already excluded by a single original local box. -/
def passGap : Seg → Nat | .dly _ => 2 | _ => 1

/-- An actual same-leg meeting has pass gap at most one, or at most two
for DELAY. This does not assert separation between distinct legs. -/
theorem at_same_leg_collision_gap {n : Nat} {root : Root} {bay : Fin 3} {s idx i j : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn)
    (he : f.place a.1 = g.place b.1) :
    i ≤ j + passGap (segAt bay idx) ∧ j ≤ i + passGap (segAt bay idx) := by
  have hu := (at_source_local_box hA ha).2
  have hv := (at_source_local_box hB hb).2
  have hy := same_leg_y_eq (legAt n bay idx) (i:Int) (j:Int)
    (ptOf a.1) (ptOf b.1) (at_site_eq_leg hA hB he)
  cases hs : segAt bay idx <;>
    simp only [hs,LocalBox,passGap,R5ChainFootprint.stdBox,R5StarDelayCube.dlyBoxR] at hu hv ⊢ <;>
    omega

/-- The original iterator's natural pass rank; no alternate schedule. -/
def passRank (n idx i : Nat) : Nat := idx * R5StarArmPasses.passBound n + i

theorem adv_rank_strict (n idx i idx' j : Nat)
    (hi : i < R5StarArmPasses.passBound n) (h : R5StarArmPasses.Adv idx i idx' j) :
    passRank n idx i < passRank n idx' j := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [passRank,Nat.add_mul,Nat.one_mul,zero_add,add_zero] <;> omega

theorem at_adv_rank_strict {n : Nat} {root : Root} {bay : Fin 3} {s idx i idx' j : Nat}
    {ctx : RunContext} {f : NativeFrame} (hA : At n root bay s idx i ctx f)
    (h : R5StarArmPasses.Adv idx i idx' j) : passRank n idx i < passRank n idx' j :=
  adv_rank_strict n idx i idx' j (R5StarArmPasses.at_lt hA) h


/-- Every one of the seven actual pass families has unique placed sites.
No live key is added: liftPieces retains its own existing choice or is empty. -/
theorem pass_at_positions_nodup {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (ctx : RunContext) (f : NativeFrame) (hA : At n root bay s idx i ctx f) :
    (((R5StarArmPasses.passPieces ctx).flatMap fun P =>
      R5StarDeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup := by
  obtain ⟨w,k⟩ := ctx
  cases k with
  | out side odd => exact R5StarOutConsistent.out_pass_placed_positions_nodup w side odd f
  | lift1 p =>
    change (((R5StarArmPasses.liftPieces w p).flatMap fun P =>
      R5StarDeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup
    unfold R5StarArmPasses.liftPieces
    split_ifs with hk
    · simpa only [List.flatMap_singleton] using
        R5StarLiftCopyConsistent.lift1_placed_positions_nodup w p hk.choose hk.choose_spec f
          (R5StarArmParents.at_bits_nonempty hA)
    · simp only [List.flatMap_nil,List.map_nil,List.nodup_nil]
  | copy p pass mode =>
    simpa only [R5StarArmPasses.passPieces,List.flatMap_singleton] using
      R5StarLiftCopyConsistent.copy_placed_positions_nodup w p pass mode f
        (R5StarArmParents.at_bits_nonempty hA)
  | travel p mode =>
    simpa only [R5StarArmPasses.passPieces,R5StarDeliveryMoves.placed,List.map_flatMap,
      List.flatMap_map,List.map_map,Function.comp_def] using
      R5StarTravelConsistent.travel_placed_positions_nodup w p mode f
  | delay run =>
    have he := R5StarArmPasses.at_delay hA run rfl
    have hw : w = run.word := congrArg RunContext.word he
    subst w
    exact R5StarDelayCrossConsistent.delay_at_positions_nodup run f hA
  | tdm j mode p => exact R5StarTdmTdnConsistent.tdm_at_positions_nodup w j mode p f hA
  | tdn j p => exact R5StarTdmTdnConsistent.tdn_at_positions_nodup w j p f hA

/-- Two actual arm moves have one common side and literal source witnesses.
The choice of side is made once by arm_at, preserving coherence between
both frames; no tile or source piece is replaced by a geometric proxy. -/
theorem arm_moves_source_pair
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
    {root : Root} (hanchor : R5StarDispatchAnchor.AnchoredRoot code hcode hseed root)
    (hcanon : R5StarDispatchAnchor.CanonicalRoot code hcode root)
    (bay : Fin 3) (fork : R5StarOutgoingSource.EntryRef)
    {m m' : R5StarDeliveryLinks.Move}
    (hm : m ∈ R5StarArmPasses.armMoves root bay fork)
    (hm' : m' ∈ R5StarArmPasses.armMoves root bay fork) :
    ∃ (s idx i idx' j : Nat) (P Q : SourcePiece) (f g : NativeFrame) (a b : StringMove),
      root.frame.turn.val = s%4 ∧
      (P,f) ∈ R5StarArmPasses.arm root bay fork ∧
      (Q,g) ∈ R5StarArmPasses.arm root bay fork ∧
      At code.tiles.length root bay s idx i P.context f ∧
      At code.tiles.length root bay s idx' j Q.context g ∧
      a ∈ P.moves f.turn ∧ b ∈ Q.moves g.turn ∧
      f = fr code.tiles.length root bay s idx i ∧
      g = fr code.tiles.length root bay s idx' j ∧
      LocalBox code.tiles.length (segAt bay idx) (ptOf a.1) ∧
      LocalBox code.tiles.length (segAt bay idx') (ptOf b.1) ∧
      m = (f.place a.1,a.2) ∧ m' = (g.place b.1,b.2) := by
  obtain ⟨s,hs,hat⟩ := R5StarArmPasses.arm_at hanchor hcanon bay fork
  unfold R5StarArmPasses.armMoves at hm hm'
  obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨y,hy,hm'⟩ := List.mem_flatMap.mp hm'
  unfold R5StarDeliveryMoves.placed at hm hm'
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm'
  obtain ⟨idx,i,hA⟩ := hat x hx
  obtain ⟨idx',j,hB⟩ := hat y hy
  obtain ⟨hf,hboxa⟩ := at_source_local_box hA ha
  obtain ⟨hg,hboxb⟩ := at_source_local_box hB hb
  exact ⟨s,idx,i,idx',j,x.1,y.1,x.2,y.2,a,b,hs,hx,hy,hA,hB,ha,hb,
    hf,hg,hboxa,hboxb,rfl,rfl⟩

#check @pass_at_positions_nodup
#print axioms pass_at_positions_nodup
#check @arm_moves_source_pair
#print axioms arm_moves_source_pair

#check @at_source_local_box
#print axioms at_source_local_box
#check @at_site_eq_leg
#print axioms at_site_eq_leg
#check @at_same_leg_collision_gap
#print axioms at_same_leg_collision_gap
#check @at_adv_rank_strict
#print axioms at_adv_rank_strict

/-- The original per-leg clause bounds the pass index in its actual leg.
DELAY retains its original word and last-generation bound. -/
theorem at_pass_le_hi {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : RunContext} {f : NativeFrame} (hA : At n root bay s idx i ctx f) :
    (i : Int) ≤ (legAt n bay idx).hi := by
  obtain ⟨hidx,-,hlen,-,hcl⟩ := hA
  cases hseg : segAt bay idx with
  | out =>
    rw [hseg] at hcl
    rw [(R5StarOutgoingLegs.out_leg n bay hidx hseg).2.1]
    have hi0 : i = 0 := hcl.1
    omega
  | lift =>
    rw [hseg] at hcl
    rw [(R5StarOutgoingLegs.lift_leg n bay hidx hseg).2.1]
    rcases hcl.2 with ⟨rfl,-⟩ | ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> norm_num
  | trv j =>
    rw [hseg] at hcl
    rw [(R5StarOutgoingLegs.trv_leg n bay hidx hseg).2.1]
    exact_mod_cast hcl.2.1
  | tdm j =>
    rw [hseg] at hcl
    rw [(R5StarOutgoingLegs.tdm_leg n bay hidx hseg).1]
    obtain ⟨-,hi,-⟩ := hcl
    omega
  | tdn =>
    rw [hseg] at hcl
    rw [(R5StarOutgoingLegs.tdn_leg n bay hidx hseg).2.1]
    obtain ⟨-,hi,-⟩ := hcl
    omega
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run,hctx,-,-,hg,-,-,hG⟩ := hcl
    rw [(R5StarOutgoingLegs.dly_leg n bay hidx hseg).1]
    have holen : run.original.bits.length = ScaleR5.wordLengthR5 n := by
      rw [hctx] at hlen
      change (DelayStructuralWord.stageRow run.original.bits run.generation).length = _ at hlen
      rwa [DelayStructuralWord.stageRow_length] at hlen
    have hlast := R5ChainDelayBox.lastPass_eq_dlyLast (w := run.original.bits) n holen
    have hG' : (run.generation : Int) ≤ (R5StarDelayGeneration.lastGeneration run.original.bits : Int) := by
      exact_mod_cast hG
    rw [←hg]
    exact hG'.trans (le_of_eq hlast)

/- The original chain0 literal layout; all pass indices remain symbolic. -/
private theorem far_rect_chain0 (n : Nat) (a b : Nat) (i j : Int)
    (u v : ScaleR5.Pt) (hb : b < R5StarOutgoingLegs.len (0 : Fin 3))
    (hab : a + 2 ≤ b) (hex : ¬((0 : Fin 3) = (2 : Fin 3) ∧ a = 2 ∧ b = 9))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (0 : Fin 3) a).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (0 : Fin 3) b).hi)
    (hu : LocalBox n (segAt (0 : Fin 3) a) u) (hv : LocalBox n (segAt (0 : Fin 3) b) v) :
    (legAt n (0 : Fin 3) a).place i u ≠ (legAt n (0 : Fin 3) b).place j v := by
  have hp := R5ChainFootprint.params n
  have hD := R5ChainFootprint.dlyLast_le n
  have ha : a < b := by omega
  intro he
  have hx := congrArg (fun q : ScaleR5.Pt => q.1) he
  have hy := congrArg (fun q : ScaleR5.Pt => q.2.1) he
  simp only [R5StarOutgoingLegs.len,R5StarOutgoingLegs.segs,
      List.length_cons,List.length_nil] at hb <;>
    interval_cases b <;> interval_cases a <;> try omega
  all_goals
    simp only [LocalBox,segAt,R5StarOutgoingLegs.segs,legAt,
      R5StarOutgoingLegs.chainLegAt,R5StarOutgoingLegs.chainOf,
      R5ChainFootprint.chain0,R5ChainFootprint.chain1,R5ChainFootprint.chain3,
      List.getD_cons_zero,List.getD_cons_succ,
      R5ChainFootprint.stdBox,R5StarDelayCube.dlyBoxR,
      RetentionR5Home.Leg.place,ScaleR5.rot,ScaleR5.rot1,
      R5ChainFootprint.T1,R5ChainFootprint.T31,R5ChainFootprint.T32,
      R5ChainFootprint.T33,R5ChainFootprint.yF,ScaleR5.px,
      Fin.isValue,Nat.reduceMod,Function.iterate_succ,Function.iterate_zero,
      Function.comp_apply,id_eq,Prod.fst_add,Prod.snd_add] at hu hv hi hj hx hy
    omega

/- The original chain1 literal layout; all pass indices remain symbolic. -/
private theorem far_rect_chain1 (n : Nat) (a b : Nat) (i j : Int)
    (u v : ScaleR5.Pt) (hb : b < R5StarOutgoingLegs.len (1 : Fin 3))
    (hab : a + 2 ≤ b) (hex : ¬((1 : Fin 3) = (2 : Fin 3) ∧ a = 2 ∧ b = 9))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (1 : Fin 3) a).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (1 : Fin 3) b).hi)
    (hu : LocalBox n (segAt (1 : Fin 3) a) u) (hv : LocalBox n (segAt (1 : Fin 3) b) v) :
    (legAt n (1 : Fin 3) a).place i u ≠ (legAt n (1 : Fin 3) b).place j v := by
  have hp := R5ChainFootprint.params n
  have hD := R5ChainFootprint.dlyLast_le n
  have ha : a < b := by omega
  intro he
  have hx := congrArg (fun q : ScaleR5.Pt => q.1) he
  have hy := congrArg (fun q : ScaleR5.Pt => q.2.1) he
  simp only [R5StarOutgoingLegs.len,R5StarOutgoingLegs.segs,
      List.length_cons,List.length_nil] at hb <;>
    interval_cases b <;> interval_cases a <;> try omega
  all_goals
    simp only [LocalBox,segAt,R5StarOutgoingLegs.segs,legAt,
      R5StarOutgoingLegs.chainLegAt,R5StarOutgoingLegs.chainOf,
      R5ChainFootprint.chain0,R5ChainFootprint.chain1,R5ChainFootprint.chain3,
      List.getD_cons_zero,List.getD_cons_succ,
      R5ChainFootprint.stdBox,R5StarDelayCube.dlyBoxR,
      RetentionR5Home.Leg.place,ScaleR5.rot,ScaleR5.rot1,
      R5ChainFootprint.T1,R5ChainFootprint.T31,R5ChainFootprint.T32,
      R5ChainFootprint.T33,R5ChainFootprint.yF,ScaleR5.px,
      Fin.isValue,Nat.reduceMod,Function.iterate_succ,Function.iterate_zero,
      Function.comp_apply,id_eq,Prod.fst_add,Prod.snd_add] at hu hv hi hj hx hy
    omega

/- The original chain3 literal layout; all pass indices remain symbolic. -/
private theorem far_rect_chain3 (n : Nat) (a b : Nat) (i j : Int)
    (u v : ScaleR5.Pt) (hb : b < R5StarOutgoingLegs.len (2 : Fin 3))
    (hab : a + 2 ≤ b) (hex : ¬((2 : Fin 3) = (2 : Fin 3) ∧ a = 2 ∧ b = 9))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n (2 : Fin 3) a).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n (2 : Fin 3) b).hi)
    (hu : LocalBox n (segAt (2 : Fin 3) a) u) (hv : LocalBox n (segAt (2 : Fin 3) b) v) :
    (legAt n (2 : Fin 3) a).place i u ≠ (legAt n (2 : Fin 3) b).place j v := by
  have hp := R5ChainFootprint.params n
  have hD := R5ChainFootprint.dlyLast_le n
  have ha : a < b := by omega
  intro he
  have hx := congrArg (fun q : ScaleR5.Pt => q.1) he
  have hy := congrArg (fun q : ScaleR5.Pt => q.2.1) he
  simp only [R5StarOutgoingLegs.len,R5StarOutgoingLegs.segs,
      List.length_cons,List.length_nil] at hb <;>
    interval_cases b <;> interval_cases a <;> try omega
  all_goals
    simp only [LocalBox,segAt,R5StarOutgoingLegs.segs,legAt,
      R5StarOutgoingLegs.chainLegAt,R5StarOutgoingLegs.chainOf,
      R5ChainFootprint.chain0,R5ChainFootprint.chain1,R5ChainFootprint.chain3,
      List.getD_cons_zero,List.getD_cons_succ,
      R5ChainFootprint.stdBox,R5StarDelayCube.dlyBoxR,
      RetentionR5Home.Leg.place,ScaleR5.rot,ScaleR5.rot1,
      R5ChainFootprint.T1,R5ChainFootprint.T31,R5ChainFootprint.T32,
      R5ChainFootprint.T33,R5ChainFootprint.yF,ScaleR5.px,
      Fin.isValue,Nat.reduceMod,Function.iterate_succ,Function.iterate_zero,
      Function.comp_apply,id_eq,Prod.fst_add,Prod.snd_add] at hu hv hi hj hx hy
    omega

/-- Corrected rectangle separation for the 75 fixed nonadjacent leg pairs.
The excluded bay2 legs2/9 have genuinely intersecting rectangles. Each
source chain is proved separately at default limits; no pass range is split. -/
theorem far_rect_ne (n : Nat) (bay : Fin 3) (a b : Nat) (i j : Int)
    (u v : ScaleR5.Pt) (hb : b < R5StarOutgoingLegs.len bay)
    (hab : a + 2 ≤ b) (hex : ¬(bay = (2 : Fin 3) ∧ a = 2 ∧ b = 9))
    (hi0 : 0 ≤ i) (hi : i ≤ (legAt n bay a).hi)
    (hj0 : 0 ≤ j) (hj : j ≤ (legAt n bay b).hi)
    (hu : LocalBox n (segAt bay a) u) (hv : LocalBox n (segAt bay b) v) :
    (legAt n bay a).place i u ≠ (legAt n bay b).place j v := by
  fin_cases bay
  · exact far_rect_chain0 n a b i j u v hb hab hex hi0 hi hj0 hj hu hv
  · exact far_rect_chain1 n a b i j u v hb hab hex hi0 hi hj0 hj hu hv
  · exact far_rect_chain3 n a b i j u v hb hab hex hi0 hi hj0 hj hu hv

/-- Any two actual source moves in nonadjacent legs of the same arm
have distinct placed sites. The sole rectangle exception is discharged
by the existing tight TRAVEL source bound, with the same moves/frames. -/
theorem nonadjacent_source_positions_disjoint
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i idx' j : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx' j Q.context g)
    (hgap : idx + 2 ≤ idx')
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  by_cases hex : bay = (2 : Fin 3) ∧ idx = 2 ∧ idx' = 9
  · obtain ⟨rfl,rfl,rfl⟩ := hex
    exact R5StarTravelTightZ.at_leg2_leg9_disjoint hA hB ha hb
  · intro he
    exact far_rect_ne n bay idx idx' (i:Int) (j:Int) (ptOf a.1) (ptOf b.1)
      hB.1 hgap hex (Nat.cast_nonneg _) (at_pass_le_hi hA)
      (Nat.cast_nonneg _) (at_pass_le_hi hB)
      (at_source_local_box hA ha).2 (at_source_local_box hB hb).2
      (at_site_eq_leg hA hB he)

#check @at_pass_le_hi
#print axioms at_pass_le_hi
#check @far_rect_ne
#print axioms far_rect_ne
#check @nonadjacent_source_positions_disjoint
#print axioms nonadjacent_source_positions_disjoint

end Tile.Section4.Round3.R5StarArmConsistent
