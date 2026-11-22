/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.Origin
import Tile.Construction.Odd.SlotReceiver
import Tile.Construction.Tower.EAvoid
import Tile.Construction.Orientation.SelectKeyedClassifier

/-! The original tagged ORIGIN gate and its exact odd H.sel receiver.
The existing untagged BGATE has a different complete tile and even output;
no equality with that source is used. This block retains the original odd
LU child boundary, without asserting a law for all odd SELECT sources. -/
set_option autoImplicit false
namespace Tile.Construction.Orientation.OriginGate
open Tile.ATAM Tile.Geometry Tile.Checker Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Select.Select (Row Slot Label PTile Data Mode Kind evalSel)
open Tile.Construction.Family.SelectKeyedRoute (xm xp ym yp zm zp)
open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Native.SelectClassifier (renderSelect)
open Tile.Construction.Odd.AlignSourceInverse
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

abbrev tile (j : Fin 4) := Tile.Construction.Family.OriginE.gateTile j
abbrev input (j : Fin 4) := Tile.Construction.Orientation.Origin.gateIn j

theorem input_face (j : Fin 4) : tile j (input j)=some
    (Tile.Construction.Family.OriginE.frameLabel j (Tile.Construction.Family.OriginE.tag
        "c43-r1-RET:ret[D,gate]")) := by
  fin_cases j <;> rfl

theorem support (j : Fin 4) (e : Direction 3) (h : tile j e≠none) :
    e=input j ∨ e=zp := by
  revert e
  fin_cases j <;> apply Tile.Checker.TreeStock.Stock.dir_cases <;> decide

theorem hin (j : Fin 4) : (tile j (input j)).isSome=true := by rw [input_face];rfl

theorem hinOK (j : Fin 4) : ¬Tile.Construction.Orientation.Cone.PortFace (tile j) (input j) := by
  rintro ⟨h,-⟩
  fin_cases j <;> cases h

theorem member_U0 (j : Fin 4) : tile j∈Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.originGate j,?_⟩
  change Tile.Construction.Family.OriginE.gateTile j∈(Tile.Construction.Family.OriginE.gate j).stock
  simp only [Tile.Construction.Family.OriginE.gate,Tile.Construction.Family.Family.stock_ofList,
      List.mem_toFinset,List.mem_singleton]

theorem not_delete6 (j : Fin 4) : ¬Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
    (tile j) := by
  intro hd
  obtain ⟨k,p,_,he⟩:=(Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hd
  have cover : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
      (tile j):=⟨input j,zp,support j⟩
  rw [he] at cover
  exact Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three k p) cover

theorem not_E (j : Fin 4) : tile j∉Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  intro he
  have h:=Tile.Construction.Tower.EAvoid.E_label_head (tile j) he (input j) _ (input_face j)
  have chars:=Tile.Construction.Orientation.Origin.wns_chars
    (Tile.Construction.Orientation.Origin.wns_frame j "c43-r1-RET:ret[D,gate]")
  rcases h with h | h | h | h | h
  all_goals first
    | (rw [chars.1] at h;cases h)
    | (rw [chars.2] at h;cases h)

theorem member_star (j : Fin 4) : tile j∈starInventory.stock := by
  apply Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star
  · exact (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).mpr
      (Or.inl ⟨member_U0 j,not_delete6 j⟩)
  · exact not_E j

/-- The original source H.sel state, without enumerating rows or states. -/
def numeric (side : Fin 4) : PTile := (Tile.Construction.Family.Select.oddData side).luTile 3

theorem numeric_face (side : Fin 4) : numeric side zm=some (5,[3]) := by
  let r:=(Tile.Construction.Family.Select.oddData side).rowOf 3 false false
  have h:=odd_lu_zm side r
  change (Tile.Construction.Family.Select.oddData side).tile
      (Tile.Construction.Family.Select.oddData side).luKind r zm=_ at h
  rw [(odd_wf side).tile_lu r] at h
  exact h

theorem numeric_member (side : Fin 4) : numeric side∈(Tile.Construction.Family.Select.oddData
    side).elbow.stock := by
  let D:=Tile.Construction.Family.Select.oddData side
  have hs : 3<D.n := by fin_cases side <;> change 3<2904 <;> omega
  let r:=D.rowOf 3 false false
  have hr : r∈D.elbow.rows := by
    rw [Tile.Construction.Passes.Cbp.Elbow.rows_elbow]
    exact (odd_wf side).rowOf_mem 3 hs false false
  have hx : (Tile.Construction.Select.Select.pos (-1) 1 1,D.luKind,Mode.plain)∈D.elbow.slots r.b
      r.bp := by
    have h : (Tile.Construction.Select.Select.pos (-1) 1 1,D.luKind,Mode.plain)∈
        (D.elbow.slots r.b r.bp).filter (fun x=> !separatedZmB x.2.1) := by
      rw [odd_launch_source_filter]
      exact List.mem_singleton_self _
    exact (List.mem_filter.mp h).1
  have h:=D.elbow.tile_mem_stock r hr _ hx
  change D.tile D.luKind r∈D.elbow.stock at h
  rw [(odd_wf side).tile_lu r] at h
  exact h

def label (side : Fin 4) : String := Tile.Construction.Frames.Frozen.label
    (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
  (spell side (true,(5,[3])))

theorem label_eq (side : Fin 4) : label side=
    "c43-r1-BF"++toString side.val++":north[north17[base,lo[o,o:kH.sel,3]]]"++
      Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) := by
  unfold label
  rw [odd_launch_exact side 3
      (by rw [Tile.Construction.Select.StoreSpelling.stationNames_size];omega),
      Tile.Construction.Select.StoreSpelling.stationNames_three]
  rfl

theorem digit (side : Fin 4) : Tile.Construction.Labels.SelExhaustion.DigitBF side
    (label side) := by
  refine ⟨":north[north17[base,lo[o,o:kH.sel,3]]]"++
    Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side),
        ?_⟩
  rw [label_eq]
  simp only [Tile.Construction.Labels.SelExhaustion.bfStem,String.append_assoc]

private theorem char_append (s t : String) (n : Nat) (c : Char)
    (h : s.toList[n]?=some c) : (s++t).toList[n]?=some c := by
  rw [String.toList_append,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1,h]

theorem not_foreign (side : Fin 4) : ¬Tile.Construction.Labels.BFNamespaceCensus.ForeignBF zm
    (label side) := by
  rintro ⟨d,frame,tail,ht,he,hd⟩
  have hs : (label side).toList[40]?=some 's' := by
    rw [label_eq]
    apply char_append
    fin_cases side <;> rfl
  simp only [Tile.Construction.Labels.BFNamespaceCensus.bfTails,List.mem_cons,List.not_mem_nil,
      or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (show zm≠zp by decide)
      (hd (by simp [Tile.Construction.Labels.BFNamespaceCensus.selTails]))
  · exact (show zm≠zp by decide)
      (hd (by simp [Tile.Construction.Labels.BFNamespaceCensus.selTails]))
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
    u∈(Tile.Construction.Family.Select.physicalFamily side).stock := by
  have hbf:=(digit side).BFNs
  have old:=Tile.Construction.Tower.StarTransfer.bfns_star_fibre_subset_seam zm (label side) hbf
    (Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu,hf⟩)
  have fibre:=Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq zm
      (some (label side))
    (fun j p _ h=>Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF j p zm (label side)
        h hbf)
    (fun j p _ h=>Tile.Construction.FrameZero.ApexSeamRepair.seamFork_face_not_BF j p zm
        (label side) h hbf)
  rw [fibre] at old
  obtain ⟨stock,face⟩:=Tile.Construction.Family.Inventory.mem_fibre.mp old
  obtain ⟨f,hf⟩:=Tile.Construction.Family.Inventory.mem_stock.mp stock
  obtain ⟨i,hi⟩:=Tile.Construction.Family.Family.mem_stock.mp hf
  by_cases own : ∃ k : Fin 4,f=.cbp k
  · obtain ⟨k,rfl⟩:=own
    have hc:=Tile.Construction.Labels.SelExhaustion.cbp_face_class
        Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced
      k i zm (label side) (by simpa only [hi] using face)
    rcases hc with h | h
    · have hk:=Tile.Construction.Labels.SelExhaustion.DigitBF.inj h (digit side)
      subst k
      simpa only [Tile.Construction.Labels.Inventory.r5Inventory,
          Tile.Construction.Labels.Inventory.PartialCatalog.finalInventory,
        Tile.Construction.Labels.Inventory.PartialCatalog.family,
            Tile.Construction.Labels.Inventory.partialCatalog,Option.get] using hf
    · exact (h.not_BFNs hbf).elim
  · have foreign:=Tile.Construction.Labels.BFNamespaceCensus.bf_census
      Tile.Construction.Family.CodebookPremisesProved.q6eCodebookBF
      Tile.Construction.Family.CodebookPremisesProved.retCodebookBF f (fun k hk=>own ⟨k,hk⟩) i zm
          (label side)
      (by simpa only [hi] using face) hbf
    exact (not_foreign side foreign).elim

/-- A numeric class-5 input in the original stock determines the entire LU.
The source filter includes the original five extras and four symbolic shapes. -/
theorem numeric_inverse (side : Fin 4) (u : PTile)
    (hu : u∈(Tile.Construction.Family.Select.oddData side).elbow.stock) (hf : u zm=some (5,[3])) :
    u=numeric side := by
  rcases ((Tile.Construction.Family.Select.oddData side).elbow.mem_stock u).mp hu with
      ⟨r,hr,x,hx,rfl⟩ | he
  · have keep : separatedZmB x.2.1=false := by
      change (x.2.1.face zm).map _=some (5,[3]) at hf
      obtain ⟨⟨c,A⟩,hc,he⟩:=Option.map_eq_some_iff.mp hf
      have eq : c=5:=congrArg Prod.fst he
      have sourceFace : x.2.1.face Tile.Construction.Select.Select.zm=some (c,A) := by
        simpa only [Tile.Construction.Select.Select.zm] using hc
      unfold separatedZmB
      rw [sourceFace,eq]
      dsimp only
      rw [odd_template_five]
      rfl
    have hm : x∈((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp).filter
        (fun x=> !separatedZmB x.2.1) := List.mem_filter.mpr
            ⟨hx,show (!separatedZmB x.2.1)=true by rw [keep];rfl⟩
    rw [odd_launch_source_filter] at hm
    have kind:=congrArg (fun x : Slot=>x.2.1) (List.mem_singleton.mp hm)
    rw [kind] at hf ⊢
    have lu := odd_lu_zm side r
    change (Tile.Construction.Family.Select.oddData side).elbow.tile
        (Tile.Construction.Family.Select.oddData side).luKind r zm=some (5,[r.s]) at lu
    rw [lu] at hf
    have state : r.s=3:=by simpa only [Option.some.injEq,Prod.mk.injEq,List.cons.injEq,and_true,
        true_and] using hf
    change (Tile.Construction.Family.Select.oddData side).tile
        (Tile.Construction.Family.Select.oddData side).luKind r=_
    rw [(odd_wf side).tile_lu r,state]
    rfl
  · have hm : u∈(Tile.Construction.Family.Select.oddData side).elbow.extras.filter
        (fun t=>(t Tile.Construction.Select.Select.zm).isSome) := by
      apply List.mem_filter.mpr
      refine ⟨he,?_⟩
      change (u zm).isSome=true
      rw [hf]
      rfl
    rw [odd_extras_zm_filter] at hm
    exact (List.not_mem_nil hm).elim

/-- Only the original keyed launch port has the north constructor head. -/
private theorem keyed_launch_only (side : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (p : Tile.Construction.Family.SelectKeyedRoute.Port)
    (h : Tile.Construction.Family.SelectKeyedRoute.spell side parity key p=spell side
        (true,(5,[3]))) :
    p=.launch := by
  by_contra hn
  have foreign : Tile.Construction.Labels.BFNamespaceCensus.ForeignBF zp (label side) :=
    ⟨side,Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side,
        ":north[north17[base,lo[o,o:kH.sel,3]]]",
      by simp [Tile.Construction.Labels.BFNamespaceCensus.bfTails],label_eq side,fun _=>rfl⟩
  have same : Tile.Construction.Orientation.SelectKeyedClassifier.queryLabel side parity key p=label
      side :=
    congrArg
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)) h
  apply Tile.Construction.Orientation.SelectKeyedClassifier.nonlaunch_not_foreign side parity key p
      hn zp
  rw [same]
  exact foreign

def child (side : Fin 4) : PhysicalTile 3 String :=renderSelect side true (numeric side)

/-- Exact full-tile inverse at the original odd H.sel state. -/
theorem receiver (side : Fin 4) (u : PhysicalTile 3 String)
    (hu : u∈starInventory.stock) (hf : u zm=some (label side)) : u=child side := by
  have owned:=owning side u hu hf
  rcases Tile.Construction.Native.SelectClassifier.physical_source_inv side u owned with
    ⟨parity,v,hv,rfl⟩ | ⟨i,rfl⟩
  · unfold renderSelect at hf
    rw [Tile.Construction.Frames.Frozen.tile_apply,Tile.Construction.Odd.AlignInventory.frame_zm,
        GlueLift.liftTile_apply] at hf
    simp only [Option.map_map] at hf
    obtain ⟨l,hl,he⟩:=Option.map_eq_some_iff.mp hf
    have eq :=Tile.Construction.Frames.Frozen.label_injective
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) he
    cases parity with
    | false =>
      change v∈(Tile.Construction.Family.Select.evenData side).stock at hv
      obtain ⟨hTe,hve⟩:=Tile.Construction.Select.StoreSpelling.stock_valid
          (Tile.Construction.Family.Select.evenData side)
        (Tile.Construction.Passes.Out.EvenAlignExclusion.even_stock_valid side) l ⟨v,hv,zm,hl⟩
      obtain ⟨hTo,hvo⟩:=Tile.Construction.Odd.SlotReceiver.stock_valid side _ (numeric_member side)
        zm (5,[3]) (numeric_face side)
      exact (Tile.Construction.Odd.SlotReceiver.even_odd_spell_ne side l (5,[3]) hTe hve hTo hvo
          eq).elim
    | true =>
      change v∈(Tile.Construction.Family.Select.oddData side).elbow.stock at hv
      have same:=Tile.Construction.Odd.SlotReceiver.stock_spell_injective side (numeric side) v
        (numeric_member side) hv zm zm (5,[3]) l (numeric_face side) hl eq
      rw [same] at hl
      rw [numeric_inverse side v hv hl]
      rfl
  · rw [Tile.Construction.Frames.Frozen.tile_apply,Tile.Construction.Odd.AlignInventory.frame_zm]
      at hf
    change ((Tile.Construction.Family.SelectKeyedRoute.sourceTile side i) zm).map
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side))=some (label side) at hf
    obtain ⟨l,hl,he⟩:=Option.map_eq_some_iff.mp hf
    have eq:=Tile.Construction.Frames.Frozen.label_injective
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) he
    obtain ⟨port,hport,hspell⟩:=Option.map_eq_some_iff.mp hl
    have hp:=keyed_launch_only side i.parity i.key port (hspell.trans eq)
    subst port
    have bad:=Tile.Construction.Family.SelectKeyedRoute.sourceFaces_portFace i.role zm .launch hport
    exact ((show zm≠zp by decide) bad).elim

theorem launch_face (j : Fin 4) : tile j zp=some (label
    (Tile.Construction.Seed.MacroSeedLane.sideIdx j)) := by
  rw [label_eq]
  fin_cases j <;> rfl

/-- Whole-U* physical contact is the tagged input, or the complete original
odd H.sel LU on its actual input; no receiver source premise is carried. -/
theorem positive_contact (j : Fin 4) (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u∈starInventory.stock)
    (hp : 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tile j) u
        e) :
    e=input j ∨ (u=child (Tile.Construction.Seed.MacroSeedLane.sideIdx j) ∧ e.opposite=zm) := by
  obtain ⟨l,hs,ht⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ hp
  rcases support j e (by rw [hs];simp) with h | rfl
  · exact Or.inl h
  · have eq:=Option.some.inj (hs.symm.trans (launch_face j))
    rw [eq] at ht
    exact Or.inr ⟨receiver _ u hu ht,rfl⟩

end Tile.Construction.Orientation.OriginGate

#print sig Tile.Construction.Orientation.OriginGate.member_star
#print axioms Tile.Construction.Orientation.OriginGate.member_star
#check @Tile.Construction.Orientation.OriginGate.hinOK
#print axioms Tile.Construction.Orientation.OriginGate.hinOK
#check @Tile.Construction.Orientation.OriginGate.receiver
#print axioms Tile.Construction.Orientation.OriginGate.receiver
#check @Tile.Construction.Orientation.OriginGate.positive_contact
#print axioms Tile.Construction.Orientation.OriginGate.positive_contact

