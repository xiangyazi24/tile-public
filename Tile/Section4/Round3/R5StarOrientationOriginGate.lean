/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationOrigin
import Tile.Section4.Round3.R5StarOddSlotReceiver
import Tile.Section4.Round3.R5StarEAvoid
import Tile.Section4.Round3.R5StarOrientationSelectKeyedClassifier

/-! The original tagged ORIGIN gate and its exact odd H.sel receiver.
The existing untagged BGATE has a different complete tile and even output;
no equality with that source is used. This block retains the original odd
LU child boundary, without asserting a law for all odd SELECT sources. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarOrientationOriginGate
open Tile.ATAM Tile.Geometry Tile.Checker Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open PassDriverSelect (Row Slot Label PTile Data Mode Kind evalSel)
open FamilySelectKeyedRouteStructural (xm xp ym yp zm zp)
open FamilySelectSpelling
open R5NativeSelectClassifier (renderSelect)
open R5OddAlignSourceInverse
open DelayDepositRepairStock (starInventory)

attribute [local irreducible] Inventory.stock Family.stock Data.stock Data.rows
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N

abbrev tile (j : Fin 4) := FamilyOriginE.gateTile j
abbrev input (j : Fin 4) := R5StarOrientationOrigin.gateIn j

theorem input_face (j : Fin 4) : tile j (input j)=some
    (FamilyOriginE.frameLabel j (FamilyOriginE.tag "c43-r1-RET:ret[D,gate]")) := by
  fin_cases j <;> rfl

theorem support (j : Fin 4) (e : Direction 3) (h : tile j e≠none) :
    e=input j ∨ e=zp := by
  revert e
  fin_cases j <;> apply Tile.Checker.TreeStock.Stock.dir_cases <;> decide

theorem hin (j : Fin 4) : (tile j (input j)).isSome=true := by rw [input_face];rfl

theorem hinOK (j : Fin 4) : ¬R5StarOrientationCone.PortFace (tile j) (input j) := by
  rintro ⟨h,-⟩
  fin_cases j <;> cases h

theorem member_U0 (j : Fin 4) : tile j∈R5Inventory.r5Inventory.stock := by
  apply Inventory.mem_stock.mpr
  refine ⟨.originGate j,?_⟩
  change FamilyOriginE.gateTile j∈(FamilyOriginE.gate j).stock
  simp only [FamilyOriginE.gate,Family.stock_ofList,List.mem_toFinset,List.mem_singleton]

theorem not_delete6 (j : Fin 4) : ¬P5ForkReplacementDesign.Delete6 (tile j) := by
  intro hd
  obtain ⟨k,p,_,he⟩:=(P5SeamRepair.delete6_iff _).mp hd
  have cover : DelayDepositRepairStock.PortCover (tile j):=⟨input j,zp,support j⟩
  rw [he] at cover
  exact DelayDepositRepairStock.not_cover_of_three _
    (DelayDepositRepairStock.oldFork_three k p) cover

theorem not_E (j : Fin 4) : tile j∉DelayDepositRepairStock.E := by
  intro he
  have h:=R5StarEAvoid.E_label_head (tile j) he (input j) _ (input_face j)
  have chars:=R5StarOrientationOrigin.wns_chars
    (R5StarOrientationOrigin.wns_frame j "c43-r1-RET:ret[D,gate]")
  rcases h with h | h | h | h | h
  all_goals first
    | (rw [chars.1] at h;cases h)
    | (rw [chars.2] at h;cases h)

theorem member_star (j : Fin 4) : tile j∈starInventory.stock := by
  apply DelayDepositRepairStock.old_mem_star
  · exact (P5SeamRepair.mem_r5InventorySeam_stock_iff _).mpr
      (Or.inl ⟨member_U0 j,not_delete6 j⟩)
  · exact not_E j

/-- The original source H.sel state, without enumerating rows or states. -/
def numeric (side : Fin 4) : PTile := (FamilySelect.oddData side).luTile 3

theorem numeric_face (side : Fin 4) : numeric side zm=some (5,[3]) := by
  let r:=(FamilySelect.oddData side).rowOf 3 false false
  have h:=odd_lu_zm side r
  change (FamilySelect.oddData side).tile (FamilySelect.oddData side).luKind r zm=_ at h
  rw [(odd_wf side).tile_lu r] at h
  exact h

theorem numeric_member (side : Fin 4) : numeric side∈(FamilySelect.oddData side).elbow.stock := by
  let D:=FamilySelect.oddData side
  have hs : 3<D.n := by fin_cases side <;> change 3<2904 <;> omega
  let r:=D.rowOf 3 false false
  have hr : r∈D.elbow.rows := by
    rw [CBPElbow.rows_elbow]
    exact (odd_wf side).rowOf_mem 3 hs false false
  have hx : (PassDriverSelect.pos (-1) 1 1,D.luKind,Mode.plain)∈D.elbow.slots r.b r.bp := by
    have h : (PassDriverSelect.pos (-1) 1 1,D.luKind,Mode.plain)∈
        (D.elbow.slots r.b r.bp).filter (fun x=> !separatedZmB x.2.1) := by
      rw [odd_launch_source_filter]
      exact List.mem_singleton_self _
    exact (List.mem_filter.mp h).1
  have h:=D.elbow.tile_mem_stock r hr _ hx
  change D.tile D.luKind r∈D.elbow.stock at h
  rw [(odd_wf side).tile_lu r] at h
  exact h

def label (side : Fin 4) : String := FrozenFrames.label (CBPElbow.cbpFrameIndex side)
  (spell side (true,(5,[3])))

theorem label_eq (side : Fin 4) : label side=
    "c43-r1-BF"++toString side.val++":north[north17[base,lo[o,o:kH.sel,3]]]"++
      FrozenFrames.suffix (CBPElbow.cbpFrameIndex side) := by
  unfold label
  rw [odd_launch_exact side 3 (by rw [SelectStoreSpelling.stationNames_size];omega),SelectStoreSpelling.stationNames_three]
  rfl

theorem digit (side : Fin 4) : R5SelExhaustion.DigitBF side (label side) := by
  refine ⟨":north[north17[base,lo[o,o:kH.sel,3]]]"++
    FrozenFrames.suffix (CBPElbow.cbpFrameIndex side),?_⟩
  rw [label_eq]
  simp only [R5SelExhaustion.bfStem,String.append_assoc]

private theorem char_append (s t : String) (n : Nat) (c : Char)
    (h : s.toList[n]?=some c) : (s++t).toList[n]?=some c := by
  rw [String.toList_append,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1,h]

theorem not_foreign (side : Fin 4) : ¬R5BFNamespaceCensus.ForeignBF zm (label side) := by
  rintro ⟨d,frame,tail,ht,he,hd⟩
  have hs : (label side).toList[40]?=some 's' := by
    rw [label_eq]
    apply char_append
    fin_cases side <;> rfl
  simp only [R5BFNamespaceCensus.bfTails,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (show zm≠zp by decide) (hd (by simp [R5BFNamespaceCensus.selTails]))
  · exact (show zm≠zp by decide) (hd (by simp [R5BFNamespaceCensus.selTails]))
  all_goals
    have ho : (label side).toList[40]?=some 'o' := by
      rw [he]
      apply char_append
      fin_cases d <;> rfl
    rw [hs] at ho
    cases ho

/-- Whole-stock ownership is obtained before any numeric inverse. -/
theorem owning (side : Fin 4) (u : PhysicalTile 3 String)
    (hu : u∈starInventory.stock) (hf : u zm=some (label side)) :
    u∈(FamilySelect.physicalFamily side).stock := by
  have hbf:=(digit side).BFNs
  have old:=R5StarStarTransfer.bfns_star_fibre_subset_seam zm (label side) hbf
    (Inventory.mem_fibre.mpr ⟨hu,hf⟩)
  have fibre:=P5SeamRepair.r5InventorySeam_fibre_eq zm (some (label side))
    (fun j p _ h=>P5SeamRepair.oldFork_face_not_BF j p zm (label side) h hbf)
    (fun j p _ h=>P5SeamRepair.seamFork_face_not_BF j p zm (label side) h hbf)
  rw [fibre] at old
  obtain ⟨stock,face⟩:=Inventory.mem_fibre.mp old
  obtain ⟨f,hf⟩:=Inventory.mem_stock.mp stock
  obtain ⟨i,hi⟩:=Family.mem_stock.mp hf
  by_cases own : ∃ k : Fin 4,f=.cbp k
  · obtain ⟨k,rfl⟩:=own
    have hc:=R5SelExhaustion.cbp_face_class R5CodebookPremisesProved.cbpCodebookNamespaced
      k i zm (label side) (by simpa only [hi] using face)
    rcases hc with h | h
    · have hk:=R5SelExhaustion.DigitBF.inj h (digit side)
      subst k
      simpa only [R5Inventory.r5Inventory,R5Inventory.PartialCatalog.finalInventory,
        R5Inventory.PartialCatalog.family,R5Inventory.partialCatalog,Option.get] using hf
    · exact (h.not_BFNs hbf).elim
  · have foreign:=R5BFNamespaceCensus.bf_census R5CodebookPremisesProved.q6eCodebookBF
      R5CodebookPremisesProved.retCodebookBF f (fun k hk=>own ⟨k,hk⟩) i zm (label side)
      (by simpa only [hi] using face) hbf
    exact (not_foreign side foreign).elim

/-- A numeric class-5 input in the original stock determines the entire LU.
The source filter includes the original five extras and four symbolic shapes. -/
theorem numeric_inverse (side : Fin 4) (u : PTile)
    (hu : u∈(FamilySelect.oddData side).elbow.stock) (hf : u zm=some (5,[3])) :
    u=numeric side := by
  rcases ((FamilySelect.oddData side).elbow.mem_stock u).mp hu with ⟨r,hr,x,hx,rfl⟩ | he
  · have keep : separatedZmB x.2.1=false := by
      change (x.2.1.face zm).map _=some (5,[3]) at hf
      obtain ⟨⟨c,A⟩,hc,he⟩:=Option.map_eq_some_iff.mp hf
      have eq : c=5:=congrArg Prod.fst he
      have sourceFace : x.2.1.face PassDriverSelect.zm=some (c,A) := by
        simpa only [PassDriverSelect.zm] using hc
      unfold separatedZmB
      rw [sourceFace,eq]
      dsimp only
      rw [odd_template_five]
      rfl
    have hm : x∈((FamilySelect.oddData side).elbow.slots r.b r.bp).filter
        (fun x=> !separatedZmB x.2.1) := List.mem_filter.mpr ⟨hx,show (!separatedZmB x.2.1)=true by rw [keep];rfl⟩
    rw [odd_launch_source_filter] at hm
    have kind:=congrArg (fun x : Slot=>x.2.1) (List.mem_singleton.mp hm)
    rw [kind] at hf ⊢
    have lu := odd_lu_zm side r
    change (FamilySelect.oddData side).elbow.tile (FamilySelect.oddData side).luKind r zm=some (5,[r.s]) at lu
    rw [lu] at hf
    have state : r.s=3:=by simpa only [Option.some.injEq,Prod.mk.injEq,List.cons.injEq,and_true,true_and] using hf
    change (FamilySelect.oddData side).tile (FamilySelect.oddData side).luKind r=_
    rw [(odd_wf side).tile_lu r,state]
    rfl
  · have hm : u∈(FamilySelect.oddData side).elbow.extras.filter
        (fun t=>(t PassDriverSelect.zm).isSome) := by
      apply List.mem_filter.mpr
      refine ⟨he,?_⟩
      change (u zm).isSome=true
      rw [hf]
      rfl
    rw [odd_extras_zm_filter] at hm
    exact (List.not_mem_nil hm).elim

/-- Only the original keyed launch port has the north constructor head. -/
private theorem keyed_launch_only (side : Fin 4) (parity : Bool)
    (key : FamilySelectKeyedRouteStructural.Key) (p : FamilySelectKeyedRouteStructural.Port)
    (h : FamilySelectKeyedRouteStructural.spell side parity key p=spell side (true,(5,[3]))) :
    p=.launch := by
  by_contra hn
  have foreign : R5BFNamespaceCensus.ForeignBF zp (label side) :=
    ⟨side,CBPElbow.cbpFrameIndex side,":north[north17[base,lo[o,o:kH.sel,3]]]",
      by simp [R5BFNamespaceCensus.bfTails],label_eq side,fun _=>rfl⟩
  have same : R5StarOrientationSelectKeyedClassifier.queryLabel side parity key p=label side :=
    congrArg (FrozenFrames.label (CBPElbow.cbpFrameIndex side)) h
  apply R5StarOrientationSelectKeyedClassifier.nonlaunch_not_foreign side parity key p hn zp
  rw [same]
  exact foreign

def child (side : Fin 4) : PhysicalTile 3 String :=renderSelect side true (numeric side)

theorem child_input (side : Fin 4) : child side zm=some (label side) := by
  unfold child renderSelect
  rw [FrozenFrames.tile_apply,R5StarOddAlignInventory.frame_zm,GlueLift.liftTile_apply,numeric_face]
  rfl

/-- Exact full-tile inverse at the original odd H.sel state. -/
theorem receiver (side : Fin 4) (u : PhysicalTile 3 String)
    (hu : u∈starInventory.stock) (hf : u zm=some (label side)) : u=child side := by
  have owned:=owning side u hu hf
  rcases R5NativeSelectClassifier.physical_source_inv side u owned with
    ⟨parity,v,hv,rfl⟩ | ⟨i,rfl⟩
  · unfold renderSelect at hf
    rw [FrozenFrames.tile_apply,R5StarOddAlignInventory.frame_zm,GlueLift.liftTile_apply] at hf
    simp only [Option.map_map] at hf
    obtain ⟨l,hl,he⟩:=Option.map_eq_some_iff.mp hf
    have eq :=FrozenFrames.label_injective (CBPElbow.cbpFrameIndex side) he
    cases parity with
    | false =>
      change v∈(FamilySelect.evenData side).stock at hv
      obtain ⟨hTe,hve⟩:=SelectStoreSpelling.stock_valid (FamilySelect.evenData side)
        (EvenAlignExclusion.even_stock_valid side) l ⟨v,hv,zm,hl⟩
      obtain ⟨hTo,hvo⟩:=R5StarOddSlotReceiver.stock_valid side _ (numeric_member side)
        zm (5,[3]) (numeric_face side)
      exact (R5StarOddSlotReceiver.even_odd_spell_ne side l (5,[3]) hTe hve hTo hvo eq).elim
    | true =>
      change v∈(FamilySelect.oddData side).elbow.stock at hv
      have same:=R5StarOddSlotReceiver.stock_spell_injective side (numeric side) v
        (numeric_member side) hv zm zm (5,[3]) l (numeric_face side) hl eq
      rw [same] at hl
      rw [numeric_inverse side v hv hl]
      rfl
  · rw [FrozenFrames.tile_apply,R5StarOddAlignInventory.frame_zm] at hf
    change ((FamilySelectKeyedRouteStructural.sourceTile side i) zm).map
      (FrozenFrames.label (CBPElbow.cbpFrameIndex side))=some (label side) at hf
    obtain ⟨l,hl,he⟩:=Option.map_eq_some_iff.mp hf
    have eq:=FrozenFrames.label_injective (CBPElbow.cbpFrameIndex side) he
    obtain ⟨port,hport,hspell⟩:=Option.map_eq_some_iff.mp hl
    have hp:=keyed_launch_only side i.parity i.key port (hspell.trans eq)
    subst port
    have bad:=FamilySelectKeyedRouteStructural.sourceFaces_portFace i.role zm .launch hport
    exact ((show zm≠zp by decide) bad).elim

theorem launch_face (j : Fin 4) : tile j zp=some (label (MacroSeedR5Lane.sideIdx j)) := by
  rw [label_eq]
  fin_cases j <;> rfl

/-- Whole-U* physical contact is the tagged input, or the complete original
odd H.sel LU on its actual input; no receiver source premise is carried. -/
theorem positive_contact (j : Fin 4) (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u∈starInventory.stock)
    (hp : 0<bondStrength R5Platform.glue.interactionLaw (tile j) u e) :
    e=input j ∨ (u=child (MacroSeedR5Lane.sideIdx j) ∧ e.opposite=zm) := by
  obtain ⟨l,hs,ht⟩:=R5StarOrientationProjection.positive_faces _ _ _ hp
  rcases support j e (by rw [hs];simp) with h | rfl
  · exact Or.inl h
  · have eq:=Option.some.inj (hs.symm.trans (launch_face j))
    rw [eq] at ht
    exact Or.inr ⟨receiver _ u hu ht,rfl⟩

end Tile.Section4.Round3.R5StarOrientationOriginGate

#print sig Tile.Section4.Round3.R5StarOrientationOriginGate.member_star
#print axioms Tile.Section4.Round3.R5StarOrientationOriginGate.member_star
#check @Tile.Section4.Round3.R5StarOrientationOriginGate.hinOK
#print axioms Tile.Section4.Round3.R5StarOrientationOriginGate.hinOK
#check @Tile.Section4.Round3.R5StarOrientationOriginGate.receiver
#print axioms Tile.Section4.Round3.R5StarOrientationOriginGate.receiver
#check @Tile.Section4.Round3.R5StarOrientationOriginGate.positive_contact
#print axioms Tile.Section4.Round3.R5StarOrientationOriginGate.positive_contact

