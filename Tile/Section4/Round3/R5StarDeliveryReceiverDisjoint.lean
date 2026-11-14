/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarDeliveryPrefixCube
import Tile.Section4.Round3.R5StarDesiredTakeContinuation
import Tile.Section4.Round3.R5StarForeignIntakeQ6

/-! Static disjointness of a delivery prefix and its prospective receiver.
The outgoing occurrences below are constructed by arm geometry, without
actual registrations, materials or a future source history. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarDeliveryReceiverDisjoint
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarOutgoingSource
open R5StarOutgoingEnvelope R5StarOutgoingLegs R5StarForeignIntakeDisjoint
open R5StarFiniteEnvelope (InCube)
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A point in another block is outside the source cube. -/
theorem outside_source {ρ : Dispatch.Root} (c : ReceiverContext code)
    (hne : ρ.word.sender≠c.receiver) {p : Position 3} (hcube : InCube code c.receiver p) :
    blockIndex (ReprR5.blockScale code.tiles.length) p≠Paper.GridLayout.slice.embed ρ.word.sender := by
  intro h
  exact hne (R5StarRootOwnership.embed_injective (h.symm.trans hcube))

/-- The outgoing envelope excludes every strictly deep point in a foreign block. -/
theorem o_ne_deep {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (hO : O_at code hcode hseed ρ bay x) (c : ReceiverContext code)
    (hne : ρ.word.sender≠c.receiver) (hcube : InCube code c.receiver x.position)
    (hd : R5StarSeedInterior.Deep code.tiles.length x.position) : False := by
  have he := R5StarOutgoingEnvelope.o_envelope ⟨ρ,bay,hO⟩
  obtain ⟨-, -,s,hs,idx,i,hidx,hsend,hlen,hbit,hcl⟩ := hO
  have howner : x.owner=ρ.word.sender := hsend
  rw [howner] at he
  rcases he with hc | ⟨-,f,hblock,hdepth⟩
  · exact outside_source c hne hcube hc
  · have hh := hd f
    omega

/-- Static final-window localization. The explicit receiver-cube hypothesis
is essential; an arbitrary point c.place q need not be inside that cube. -/
theorem static_lane_window {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (c : ReceiverContext code) (hO : O_at code hcode hseed ρ bay x)
    (hne : ρ.word.sender≠c.receiver)
    (hedge : (ρ.word.sender,R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay)=
      R5ServiceInstallLayout.incoming c.receiver c.side)
    (hcube : InCube code c.receiver x.position) (q : Position 3)
    (hp : x.position=c.place q) (hy : -1≤q 1) :
    ∃ (s idx i : Nat) (site : RetentionR5Home.Site),
      At code.tiles.length ρ bay s idx i x.source.context x.frame ∧
      R5ChainCrossSplit.siteLeg code.tiles.length site=chainLegAt code.tiles.length bay idx ∧
      (RetentionR5Home.leg code.tiles.length site).lo≤(i : Int) ∧
      (i : Int)≤(RetentionR5Home.leg code.tiles.length site).hi ∧
      R5EvenTemplates.IsFinal site (i : Int) ∧
      x.position=RetentionR5Home.place code.tiles.length (Paper.GridLayout.slice.embed ρ.word.sender) s
        ((RetentionR5Home.leg code.tiles.length site).place (i : Int)
          (R5StarOutgoingFrames.ptOf x.localMove.1)) := by
  have hout := outside_source c hne hcube
  obtain ⟨s,idx,i,site,hs,hAt,hsite,hlo,hhi,hbox,hpos⟩ :=
    R5StarForeignIntakeGeometry.o_cross_window hO hout
  let sd : Fin 4 := ⟨s % 4,Nat.mod_lt _ (by norm_num)⟩
  have hsd : sd = CBPElbow.cbpFrameIndex ρ.side := by
    apply Fin.ext
    change s % 4 = _
    rw [← hs,ρ.frame_eq]
  have hf : RetentionR5Commit.face sd site = R5ServiceInstallLayout.opp c.side := by
    rw [crossFace_exit code.tiles.length bay
      (chainLegAt_mem_chainOf code.tiles.length bay hAt.1) hsite sd,hsd]
    exact congrArg Prod.snd hedge
  have hdBlock : Paper.GridLayout.slice.embed ρ.word.sender +
      RetentionR5Home.vec (RetentionR5Commit.dirOf (RetentionR5Commit.face sd site)) =
      Paper.GridLayout.slice.embed c.receiver := by
    have hface := crossFace_exit code.tiles.length bay
      (chainLegAt_mem_chainOf code.tiles.length bay hAt.1) hsite sd
    rw [hsd] at hface
    rw [hsd,hface,← R5ServiceInstallLayout.embed_destination
      (ρ.word.sender,R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay),
      hedge,(R5ServiceInstallLayout.destination_incoming _ _).1]
  have hnot : ¬ RetentionR5Commit.InCube (ReprR5.halfScale code.tiles.length)
      (ScaleR5.rot ((RetentionR5Home.leg code.tiles.length site).place (i : Int)
        (R5StarOutgoingFrames.ptOf x.localMove.1)) (s % 4)) := by
    intro hin
    apply hout
    rw [hpos,place_mod,RetentionR5Commit.place_eq_at]
    exact RetentionR5Commit.blockIndex_at _ _ hin
  have hpoint := hpos
  rw [place_mod,RetentionR5Commit.place_eq_at,
    RetentionR5Commit.at_recv code.tiles.length _ (RetentionR5Commit.face sd site),hdBlock] at hpoint
  have heq : RetentionR5Commit.recv (ScaleR5.scaleR5 code.tiles.length)
      (RetentionR5Commit.face sd site)
      (ScaleR5.rot ((RetentionR5Home.leg code.tiles.length site).place (i : Int)
        (R5StarOutgoingFrames.ptOf x.localMove.1)) (s % 4)) =
      R5LaneR5.lanePt code.tiles.length (R5ServiceInstallLayout.opp c.side) q := by
    apply R5StarIntakeBands.at_inj code.tiles.length (Paper.GridLayout.slice.embed c.receiver)
    exact hpoint.symm.trans (hp.trans (by
      unfold ReceiverContext.place R5LaneR5.laneCell
      rw [(R5ServiceInstallLayout.destination_incoming _ _).1]
      rfl))
  have hd : 113 ≤ RetentionR5Notch.depthOf (ReprR5.halfScale code.tiles.length)
      (RetentionR5Commit.face sd site)
      (RetentionR5Commit.recv (ScaleR5.scaleR5 code.tiles.length) (RetentionR5Commit.face sd site)
        (ScaleR5.rot ((RetentionR5Home.leg code.tiles.length site).place (i : Int)
          (R5StarOutgoingFrames.ptOf x.localMove.1)) sd.val)) := by
    rw [heq,hf,lane_depth]
    omega
  have hfin := (RetentionR5Notch.notch_is_tdn12 code.tiles.length sd site (i : Int)
    (R5StarOutgoingFrames.ptOf x.localMove.1) hlo hhi hbox hnot hd).1
  exact ⟨s,idx,i,site,hAt,hsite,hlo,hhi,hfin,hpos⟩

/-- Same-edge lane coincidences belong to the even final TDN pass. -/
theorem static_lane_final {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (c : ReceiverContext code) (hO : O_at code hcode hseed ρ bay x)
    (hne : ρ.word.sender≠c.receiver)
    (hedge : (ρ.word.sender,R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay)=
      R5ServiceInstallLayout.incoming c.receiver c.side)
    (hcube : InCube code c.receiver x.position) (q : Position 3)
    (hp : x.position=c.place q) (hy : -1≤q 1) : x.source.context.kind=.tdn 11 false := by
  obtain ⟨s,idx,i,site,hAt,hsite,-,-,hfin,-⟩ :=
    static_lane_window c hO hne hedge hcube q hp hy
  obtain ⟨hseg,hi⟩ := final_window_index code.tiles.length bay idx i site hAt.1 hsite hfin
  have hcl := hAt.2.2.2.2
  rw [hseg] at hcl
  obtain ⟨-,hpass,p,hkind,-⟩ := hcl
  have hpassEq : (⟨tdnOff bay+i,hpass⟩ : Fin 12) = 11 := Fin.ext hi
  rw [hpassEq] at hkind
  have he : x.source.context.kind = .tdn 11 p := hkind
  rw [tdn11_kind_parity hO he] at he
  exact he

/-- The exact parity-specific transit footprint follows from the static window. -/
theorem static_lane_transit {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (c : ReceiverContext code) (hO : O_at code hcode hseed ρ bay x)
    (hne : ρ.word.sender≠c.receiver)
    (hedge : (ρ.word.sender,R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay)=
      R5ServiceInstallLayout.incoming c.receiver c.side)
    (hcube : InCube code c.receiver x.position) (q : Position 3)
    (hp : x.position=c.place q) (hy : -1≤q 1) :
    RetentionR5Home.r5Transit code.tiles.length (R5EvenTemplates.evenTemplates code.tiles.length)
      (Paper.GridLayout.slice.embed ρ.word.sender) x.position := by
  obtain ⟨s,idx,i,site,hAt,hsite,hlo,hhi,hfin,hpos⟩ :=
    static_lane_window c hO hne hedge hcube q hp hy
  have hkind := static_lane_final c hO hne hedge hcube q hp hy
  have heven := final_tdn_even code.tiles.length x hkind hAt.2.2.1
  have htag : R5ChainCrossSiteKinds.siteTag site=.tdn := by
    rcases hfin with ⟨rfl,-⟩ | ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> rfl
  have hpass : R5StarOutgoingFrames.ptOf x.localMove.1 ∈
      (R5ChainCrossSplit.passTemplates code.tiles.length).cells site (i : Int) := by
    apply (R5ChainCrossSiteExact.passTemplates_cells_exact _ _ _ _).mpr
    rw [htag]
    exact R5NativeWritersFull.tdnEven_sub _ heven
  refine ⟨⟨⟨s%4,Nat.mod_lt _ (by norm_num)⟩,site,(i : Int),hlo,hhi,
    R5StarOutgoingFrames.ptOf x.localMove.1,⟨hpass,fun _ => heven⟩,?_⟩,
    outside_source c hne hcube⟩
  rw [place_mod] at hpos
  exact hpos

/-- Same-edge outgoing geometry misses every structural CHAIN position. -/
theorem static_chain_miss {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (c : ReceiverContext code) (hO : O_at code hcode hseed ρ bay x)
    (hne : ρ.word.sender≠c.receiver)
    (hedge : (ρ.word.sender,R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay)=
      R5ServiceInstallLayout.incoming c.receiver c.side)
    (index : Fin c.chainMoves.length)
    (hp : x.position=(ReceiverRole.move (hcode := hcode) (hseed := hseed)
      (context := c) (.chain index)).1) : False := by
  have hm := List.get_mem c.chainMoves index
  unfold ReceiverContext.chainMoves at hm
  obtain ⟨mv,hmv,heq⟩ := List.mem_map.mp hm
  have hq : (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.chain index)).1 =
      c.place mv.1 := by
    change (c.chainMoves.get index).1 = _
    unfold ReceiverContext.chainMoves
    exact congrArg Prod.fst heq.symm
  simp only [ReceiverContext.C,ReceiverContext.M,R5StarReceiverCube.receiverC_eq,
    R5StarReceiverCube.receiverM_eq] at hmv
  have hy := walk_y_ge_two code.tiles.length c.side mv hmv
  have hcube : InCube code c.receiver x.position := by
    rw [hp]
    exact R5StarReceiverCube.receiverCube c (.chain index)
  have htrans := static_lane_transit c hO hne hedge hcube mv.1 (hp.trans hq) (by omega)
  rw [hp] at htrans
  have hc : (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.chain index)).1 ∈
      R5ServiceModel.crossCells code.tiles.length (R5EvenTemplates.evenTemplates code.tiles.length) ρ.word.sender :=
    ⟨htrans,fun b => chain_not_port c index b⟩
  exact chain_not_cross c index ρ.word.sender (R5NativeWritersFull.even_cross_sub hc)

/-- A same-edge outgoing atom meeting Q6 is the even final TDN pass. -/
theorem static_q6_final {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (c : ReceiverContext code) (hO : O_at code hcode hseed ρ bay x)
    (hne : ρ.word.sender≠c.receiver)
    (hedge : (ρ.word.sender,R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay)=
      R5ServiceInstallLayout.incoming c.receiver c.side)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length)
    (hp : x.position=(ReceiverRole.move (hcode := hcode) (hseed := hseed)
      (context := c) (.q6 column index)).1) : x.source.context.kind=.tdn 11 false := by
  have hm := List.get_mem (c.q6Moves column) index
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,heq⟩ := List.mem_map.mp hm
  let q := Position.translate (stationOrigin PassDriverQ6ser.q6serDriver c.original.bits.length column.val) mv.1
  have hq : (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1 =
      c.place q := by
    change ((c.q6Moves column).get index).1 = _
    unfold ReceiverContext.q6Moves
    exact congrArg Prod.fst heq.symm
  have hb := R5StarReceiverCube.q6Piece_bounds c.original.bits c.word_eq c.fields.fields_length
    column.val column.isLt hmv
  have hc := (R5StarReceiverCube.q6_station_coords c.original.bits.length column.val column.isLt mv.1).2.1
  have hy : -1 ≤ q 1 := by
    change -1 ≤ Position.translate _ mv.1 1
    rw [hc]
    exact hb.2.1.1
  have hcube : InCube code c.receiver x.position := by
    rw [hp]
    exact R5StarReceiverCube.receiverCube c (.q6 column index)
  exact static_lane_final c hO hne hedge hcube q (hp.trans hq) hy

/-- Literal final-word equality excludes Q6, including all guards and ports. -/
theorem static_q6_miss {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (c : ReceiverContext code) (hO : O_at code hcode hseed ρ bay x)
    (hne : ρ.word.sender≠c.receiver)
    (hedge : (ρ.word.sender,R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay)=
      R5ServiceInstallLayout.incoming c.receiver c.side)
    (hword : c.original.bits=R5StarOutgoingEnvelope.wFin ρ bay)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length)
    (hp : x.position=(ReceiverRole.move (hcode := hcode) (hseed := hseed)
      (context := c) (.q6 column index)).1) : False := by
  have hk := static_q6_final c hO hne hedge column index hp
  have hw := (R5StarForeignIntakeQ6.tdn_word hO 11 false hk).trans hword.symm
  exact R5StarForeignIntakeQ6.same_word_q6_miss c x column index hk hw
    (R5StarForeignIntakeQ6.tdn_final_frame c hO hk hedge) hp

/-- Depth 130 relative to the receiver cube implies the strict depth-122
predicate used by the outgoing envelope. -/
theorem deep_of_deepIn (c : ReceiverContext code) (p : Position 3)
    (hc : InCube code c.receiver p)
    (hd : R5StarRootOwnership.DeepIn code.tiles.length (Paper.GridLayout.slice.embed c.receiver) p) :
    R5StarSeedInterior.Deep code.tiles.length p := by
  intro f
  rw [hc]
  have hh := hd f
  omega

/-- The only receiver roles outside the strict deep region are Q6 and CHAIN. -/
theorem receiver_deep_or_lane (c : ReceiverContext code) (r : ReceiverRole hcode hseed c) :
    (∃ column index,r=.q6 column index) ∨ (∃ index,r=.chain index) ∨
      R5StarSeedInterior.Deep code.tiles.length r.move.1 := by
  cases r with
  | q6 column index => exact Or.inl ⟨column,index,rfl⟩
  | chain index => exact Or.inr (Or.inl ⟨index,rfl⟩)
  | probe row index => exact Or.inr (Or.inr (deep_of_deepIn c _
      (R5StarReceiverCube.receiverCube c (.probe row index)) (probe_deep c row index)))
  | reset row index => exact Or.inr (Or.inr (deep_of_deepIn c _
      (R5StarReceiverCube.receiverCube c (.reset row index)) (reset_deep c row index)))
  | apex index => exact Or.inr (Or.inr (deep_of_deepIn c _
      (R5StarReceiverCube.receiverCube c (.apex index)) (apex_deep c index)))
  | claim =>
    apply Or.inr; apply Or.inr
    apply deep_of_deepIn c _ (R5StarReceiverCube.receiverCube c .claim)
    change R5StarRootOwnership.DeepIn code.tiles.length (Paper.GridLayout.slice.embed c.receiver)
      (c.centre hcode hseed)
    rw [R5StarReceiverCube.context_centre]
    exact R5StarRootOwnership.centre_deepIn code.tiles.length _
  | ret index => exact Or.inr (Or.inr (R5StarPreEntryDeep.ret_deep c index))
  | cd index => exact Or.inr (Or.inr (R5StarPreEntryDeep.cd_deep c index))

/-- An outgoing atom with the receiver's incoming edge and final word
misses every receiver role, without any registration of that receiver. -/
theorem static_receiver_miss {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (c : ReceiverContext code) (hO : O_at code hcode hseed ρ bay x)
    (hne : ρ.word.sender≠c.receiver)
    (hedge : (ρ.word.sender,R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay)=
      R5ServiceInstallLayout.incoming c.receiver c.side)
    (hword : c.original.bits=R5StarOutgoingEnvelope.wFin ρ bay)
    (r : ReceiverRole hcode hseed c) (hp : x.position=r.move.1) : False := by
  rcases receiver_deep_or_lane c r with ⟨column,index,rfl⟩ | ⟨index,rfl⟩ | hd
  · exact static_q6_miss c hO hne hedge hword column index hp
  · exact static_chain_miss c hO hne hedge index hp
  · apply o_ne_deep hO c hne
    · rw [hp]; exact R5StarReceiverCube.receiverCube c r
    · rw [hp]; exact hd


/-- The outgoing arm also misses SELECT prefix stations, which are strictly
inside the receiver's deep region. -/
theorem outgoing_desired_miss {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (c : ReceiverContext code) (hO : O_at code hcode hseed ρ bay x)
    (hne : ρ.word.sender≠c.receiver)
    (hedge : (ρ.word.sender,R5ServiceInstallLayout.exitSide (CBPElbow.cbpFrameIndex ρ.side) bay)=
      R5ServiceInstallLayout.incoming c.receiver c.side)
    (hword : c.original.bits=R5StarOutgoingEnvelope.wFin ρ bay)
    (take : SelectStationRole) (htake : R5StarCaseEntry.ScriptRole hcode hseed c take)
    (b : R5StarDesiredTakeContinuation.Move)
    (hb : b∈R5StarDesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed) c take) :
    x.position≠b.1 := by
  intro hp
  rw [R5StarDesiredTakeContinuation.desiredList_eq] at hb
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    exact static_receiver_miss c hO hne hedge hword r hp
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    have hn := R5StarDesiredTakeContinuation.chosen_roles_native c take htake r hr
    have hs : r.word.sender=c.receiver := by rw [hn.1]; rfl
    have hc := R5StarSelectCube.selectCube r ⟨c,hn⟩
    rw [hs] at hc
    apply o_ne_deep hO c hne
    · rw [hp]; exact hc
    · rw [hp]; exact R5StarSelectClearance.station_deep c r hn

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
variable {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

/-- The exact delivery prefix and the same prospective receiver's complete
TAKE continuation have disjoint positions. HEAD occurs only in the receiver
list. No future occurrence, material or ambient compatibility is assumed. -/
theorem positions_disjoint (sel : R5StarSourceSelection.SourceSelection cert x u)
    (bay : Fin 3) (fork futureGate futureHead : EntryRef) (futureVersion : Nat)
    (take : SelectStationRole) (htake : R5StarCaseEntry.ScriptRole hcode hseed
      (R5StarProspectiveReceiver.context sel bay futureGate futureHead futureVersion) take) :
    ∀ a ∈ R5StarDeliveryMoves.delivery sel bay ++ R5StarArmPasses.armMoves sel.root bay fork,
      ∀ b ∈ R5StarDesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed)
        (R5StarProspectiveReceiver.context sel bay futureGate futureHead futureVersion) take,
        a.1≠b.1 := by
  let c := R5StarProspectiveReceiver.context sel bay futureGate futureHead futureVersion
  have hne : sel.root.word.sender≠c.receiver :=
    (R5ServiceInstallLayout.destination_ne_source (R5StarProspectiveReceiver.edge sel bay)).symm
  have hedge : (sel.root.word.sender,R5ServiceInstallLayout.exitSide
      (CBPElbow.cbpFrameIndex sel.root.side) bay)=R5ServiceInstallLayout.incoming c.receiver c.side :=
    (R5ServiceInstallLayout.incoming_destination (R5StarProspectiveReceiver.edge sel bay)).symm
  have hword : c.original.bits=R5StarOutgoingEnvelope.wFin sel.root bay :=
    R5StarProspectiveReceiver.context_original_bits sel bay futureGate futureHead futureVersion
  intro a ha b hb hp
  rcases List.mem_append.mp ha with hd | ha
  · have hsource := R5StarDeliveryPrefixCube.delivery_source_cube sel bay a hd
    have hrecv := R5StarDesiredTakeContinuation.cube c take htake b hb
    have he : Paper.GridLayout.slice.embed sel.root.word.sender=Paper.GridLayout.slice.embed c.receiver :=
      hsource.symm.trans ((congrArg (blockIndex (ReprR5.blockScale code.tiles.length)) hp).trans hrecv)
    exact hne (R5StarRootOwnership.embed_injective he)
  · obtain ⟨z,hO,hpos,htile⟩ := R5StarArmGeometry.armMoves_O sel.anchored sel.canonical bay fork ha
    exact outgoing_desired_miss c hO hne hedge hword take htake b hb (hpos.trans hp)

/-- Position separation supplies the cross-list tile consistency required
when the exact delivery and receiver lists are concatenated. -/
theorem consistent (sel : R5StarSourceSelection.SourceSelection cert x u)
    (bay : Fin 3) (fork futureGate futureHead : EntryRef) (futureVersion : Nat)
    (take : SelectStationRole) (htake : R5StarCaseEntry.ScriptRole hcode hseed
      (R5StarProspectiveReceiver.context sel bay futureGate futureHead futureVersion) take) :
    ∀ a ∈ R5StarDeliveryMoves.delivery sel bay ++ R5StarArmPasses.armMoves sel.root bay fork,
      ∀ b ∈ R5StarDesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed)
        (R5StarProspectiveReceiver.context sel bay futureGate futureHead futureVersion) take,
        a.1=b.1 → a.2=b.2 := by
  intro a ha b hb hp
  exact False.elim (positions_disjoint sel bay fork futureGate futureHead futureVersion take htake a ha b hb hp)

#print axioms static_lane_window
#print axioms static_lane_final
#print axioms positions_disjoint
#print axioms consistent
end
end Tile.Section4.Round3.R5StarDeliveryReceiverDisjoint
