/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarForeignIntakeGeometry
import Tile.Section4.Round3.R5NativeWritersFull
import Tile.Section4.Round3.G10RealSlot8RouteOrder
import Tile.Section4.Round3.G10RealSlot8Station
import Tile.Section4.Round3.G10RealSlot8TraceGeometry
import Tile.Section4.Round3.R5StarSeedIntake

/-! Structural receiver positions and the checked native crossing geometry.
The CHAIN bridge below transports positions only. It preserves the actual
receiver script and does not identify structural and numeric full tiles. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarForeignIntakeDisjoint
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarOutgoingSource
open R5StarOutgoingEnvelope R5StarOutgoingLegs
noncomputable section
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every structural CHAIN position is in the original native chain lane. -/
theorem chain_lane (c : ReceiverContext code) (index : Fin c.chainMoves.length) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.chain index)).1 ∈
      R5NativeWriters.chainLane code.tiles.length c.receiver := by
  change (c.chainMoves.get index).1 ∈ _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ c.chainMoves, m = c.chainMoves.get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.chainMoves at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  simp only [ReceiverContext.C,ReceiverContext.M,R5StarReceiverCube.receiverC_eq,
    R5StarReceiverCube.receiverM_eq] at hmv
  have hpos : mv.1 ∈ (P5TDrivers.walkMovesS c.side
      (R5PayloadScale.r5C code.tiles.length) (R5PayloadScale.r5M code.tiles.length)).map Prod.fst :=
    List.mem_map_of_mem hmv
  rw [P5TSim.walkMovesS_pos] at hpos
  obtain ⟨mv',hmv',heq⟩ := List.mem_map.mp hpos
  obtain ⟨x,hx,hkey⟩ := P7RegionBounds.walk_key hmv'
  have hpt : mv.1 = R5LaneExtra.keyPos x.1 := by
    rw [← hkey,← heq]
    funext i
    fin_cases i <;> rfl
  refine ⟨R5ServiceInstallLayout.incoming c.receiver c.side,
    (R5ServiceInstallLayout.destination_incoming _ _).1,x,hx,?_⟩
  change c.place mv.1 = _
  rw [hpt]
  rfl

/-- The existing native receiver footprint contains the structural CHAIN positions. -/
theorem chain_recvOwn (c : ReceiverContext code) (index : Fin c.chainMoves.length) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.chain index)).1 ∈
      R5NativeWriters.recvOwn code.tiles.length c.receiver :=
  Or.inr (chain_lane c index)

/-- A structural CHAIN position is neither a gate nor a reader interface cell. -/
theorem chain_not_port (c : ReceiverContext code) (index : Fin c.chainMoves.length)
    (b : Position 2) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.chain index)).1 ∉
      R5ServiceInstallLayout.portOwn code.tiles.length b :=
  R5NativeWriters.recv_not_port code.tiles.length c.receiver b _ (chain_recvOwn c index)

/-- The full structural CHAIN script avoids exact crossing cells of every sender. -/
theorem chain_not_cross (c : ReceiverContext code) (index : Fin c.chainMoves.length)
    (b : Position 2) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.chain index)).1 ∉
      R5ServiceModel.crossCells code.tiles.length (R5ChainCrossSplit.passTemplates code.tiles.length) b := by
  intro hc
  exact R5NativeWriters.cross_not_recv code.tiles.length b c.receiver _ hc (chain_recvOwn c index)

/-- Final-pass even parity depends on the actual run context, so applies to
station cells as well as the terminal route. -/
theorem tdn11_kind_parity {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : R5StarOutgoingEnvelope.O_at code hcode hseed ρ bay x) {p : Bool}
    (hkind : x.source.context.kind = .tdn 11 p) : p = false := by
  obtain ⟨ha,hc,s,-,idx,i,hidx,-,-,hbit,hcl⟩ := h
  rw [hkind] at hbit
  simp only [R5StarOutgoingParity.runBit] at hbit
  cases hseg : segAt bay idx with
  | out =>
    rw [hseg] at hcl
    obtain ⟨-,-,hq,-⟩ := hcl
    rw [hkind] at hq
    cases hq
  | lift =>
    rw [hseg] at hcl
    rcases hcl.2 with ⟨-,⟨q,hq⟩,-⟩ | ⟨-,⟨q,hq⟩,-⟩ | ⟨-,⟨q,hq⟩,-⟩ <;>
      rw [hkind] at hq <;> cases hq
  | trv j => rw [hseg] at hcl; obtain ⟨-,-,⟨q,hq⟩,-⟩ := hcl; rw [hkind] at hq; cases hq
  | dly j => rw [hseg] at hcl; obtain ⟨run,hctx,-⟩ := hcl; rw [hctx] at hkind; cases hkind
  | tdm j => rw [hseg] at hcl; obtain ⟨-,h3,q,hq,-⟩ := hcl; rw [hkind] at hq; cases hq
  | tdn =>
    rw [hseg] at hcl
    obtain ⟨-,hoff,q,hq,-⟩ := hcl
    rw [hkind] at hq
    simp only [RunKind.tdn.injEq,Fin.mk.injEq] at hq
    obtain ⟨h11,rfl⟩ := hq
    obtain ⟨hlast,-,-⟩ := tdn_leg code.tiles.length bay hidx hseg
    have hidx' : idx = len bay - 1 := by omega
    have hi : i = 11 - tdnOff bay := by
      have he : (11 : Fin 12).val = tdnOff bay + i := congrArg Fin.val h11
      simp at he
      omega
    rw [hidx',hi,phi_last,R5StarOutgoingParity.fanParity_eq ρ (anchored_parity ha),
      canonical_n hc] at hbit
    rw [hbit]
    have hk : FanStructuralWord.chainId bay ∈ ScaleR5.chains := by
      rcases chainId_cases bay with h | h | h <;> simp [h,ScaleR5.chains]
    exact R5StarOutgoingParity.tdn11_parity_false _ _ _ 0 0 0 _ hk

/-- Exact depth of a structural lane cell on its selected incoming face. -/
theorem lane_depth (n : Nat) (side : Fin 4) (q : Position 3) :
    RetentionR5Notch.depthOf (ReprR5.halfScale n) side (R5LaneR5.lanePt n side q) = q 1 + 114 := by
  have hH := RetentionR5Home.halfScale_eq n
  fin_cases side <;>
    simp only [RetentionR5Notch.depthOf,R5LaneR5.lanePt,R5ServiceInstallLayout.rotSide,
      R5ServiceInstallLayout.gY] <;> rw [hH] <;> ring

/-- A final crossing window identifies the actual TDN pass number. -/
theorem final_window_index (n : Nat) (bay : Fin 3) (idx i : Nat) (site : RetentionR5Home.Site)
    (hidx : idx < len bay)
    (hsite : R5ChainCrossSplit.siteLeg n site = chainLegAt n bay idx)
    (hf : R5EvenTemplates.IsFinal site (i : Int)) : segAt bay idx = .tdn ∧ tdnOff bay + i = 11 := by
  rcases hf with ⟨rfl,hi⟩ | ⟨rfl,hi⟩ | ⟨rfl,hi⟩
  all_goals legcases bay idx hidx <;>
    first | exact ⟨by trivial,by simp [tdnOff]; omega⟩ | simp [R5ChainCrossSplit.siteLeg] at hsite

/-- The source column has its exact suffix index in the native station list. -/
theorem suffix_at (v : List Bool) (k : Nat) (hk : k < v.length) :
    ∃ m, (v[k]'hk,m) ∈ R5ChainTdmBox.sufStations v ∧ k+m+1=v.length := by
  induction v generalizing k with
  | nil => simp at hk
  | cons b v ih =>
    cases k with
    | zero => exact ⟨v.length,by simp [R5ChainTdmBox.sufStations],by simp⟩
    | succ k =>
      obtain ⟨m,hm,hlen⟩ := ih k (by simp only [List.length_cons] at hk; omega)
      exact ⟨m,List.mem_cons_of_mem _ hm,by simp only [List.length_cons]; omega⟩

/-- A positioned structural TDN station belongs to the original ordered
station geometry. The source bit and its column are retained exactly. -/
theorem tdn_station_cells (word : WordVersion) (j : Fin 12) (p b : Bool) (w : List Bool)
    (hw : word.bits=b::w) (column : Fin word.bits.length) (turn : Fin 4) (mv : StringMove)
    (hm : mv ∈ (SourcePiece.tdnStation
      word j p column).moves turn) :
    R5StarOutgoingFrames.ptOf mv.1 ∈ G10RealSlot8TraceGeometry.cells p b w := by
  rcases word with ⟨sender,anchor,job,version,bits⟩
  dsimp only at hw
  subst bits
  unfold SourcePiece.moves at hm
  obtain ⟨m,hm,he⟩ := List.mem_map.mp hm
  unfold shiftMoves at hm
  obtain ⟨loc,hl,heLoc⟩ := List.mem_map.mp hm
  have hpos := (congrArg Prod.fst he).symm.trans (congrArg Prod.fst heLoc).symm
  rw [hpos]
  have hc : R5Lift1J.P3 loc.1 ∈ PassDriverTdnKTables.stationCells p ((b::w)[column.val]) := by
    rw [R5TdnStructJ.srcStation_eq] at hl
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
    rw [← G10RealSlot8Station.station_cells]
    exact List.mem_map_of_mem hm
  obtain ⟨m,hm,hlen⟩ := suffix_at (b::w) column.val column.isLt
  have hshift : 32*((w.length : Int)-(m : Int))=32*(column.val : Int) := by
    simp only [List.length_cons] at hlen
    have hc : (column.val : Int)+(m : Int)=(w.length : Int) := by exact_mod_cast (by omega : column.val+m=w.length)
    omega
  unfold G10RealSlot8TraceGeometry.cells
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  unfold R5ChainTableEqsLiftPass.stationsOf
  apply List.mem_flatMap.mpr
  refine ⟨(_,m),hm,?_⟩
  unfold R5ChainTableEqsLift.sxL
  apply List.mem_map.mpr
  refine ⟨R5Lift1J.P3 loc.1,hc,?_⟩
  rw [hshift,R5StarDispatchCube.columnOrigin_coords _ _ column.isLt]
  change (loc.1 0+32*(column.val : Int),loc.1 1,loc.1 2) =
    (32*(column.val : Int)+loc.1 0,0+loc.1 1,0+loc.1 2)
  simp only [zero_add,add_comm]

/-- A structural TDN route belongs to the same exact native geometry. -/
theorem tdn_route_cells (word : WordVersion) (j : Fin 12) (p b : Bool) (w : List Bool)
    (hw : word.bits=b::w) (turn : Fin 4) (mv : StringMove)
    (hm : mv ∈ (SourcePiece.tdnRoute word j p).moves turn) :
    R5StarOutgoingFrames.ptOf mv.1 ∈ G10RealSlot8TraceGeometry.cells p b w := by
  unfold SourcePiece.moves at hm
  obtain ⟨m,hm,he⟩ := List.mem_map.mp hm
  rw [← congrArg Prod.fst he]
  rw [hw,List.length_cons] at hm
  have h := List.mem_map_of_mem (f := fun m => R5Lift1J.P3 m.1) hm
  rw [G10RealSlot8RouteOrder.route_cells _ p b w] at h
  simpa only [G10RealSlot8TraceGeometry.cells,List.mem_append,or_assoc,
    R5StarOutgoingFrames.ptOf,R5Lift1J.P3] using
    (Or.inr h : R5Lift1J.P3 m.1 ∈ R5ChainTableEqsLiftPass.stationsOf
      (PassDriverTdnKTables.stationCells p) w.length (b::w) ∨ _)

/-- Every TDN source atom is a cell of its exact native word trace. This
splits source constructors, with no enumeration of control states or stock. -/
theorem tdn_piece_cells (piece : SourcePiece) (turn : Fin 4) (mv : StringMove)
    (hm : mv ∈ piece.moves turn) (j : Fin 12) (p : Bool)
    (hkind : piece.context.kind=.tdn j p) (hne : piece.context.word.bits≠[]) :
    ∃ b w, piece.context.word.bits=b::w ∧
      R5StarOutgoingFrames.ptOf mv.1 ∈ G10RealSlot8TraceGeometry.cells p b w := by
  cases piece
  case tdnStation word pass parity column =>
    change RunKind.tdn pass parity=.tdn j p at hkind
    obtain ⟨rfl,rfl⟩ := RunKind.tdn.inj hkind
    change word.bits≠[] at hne
    change ∃ b w, word.bits=b::w ∧ _
    cases hw : word.bits with
    | nil => exact False.elim (hne hw)
    | cons b w => exact ⟨b,w,rfl,tdn_station_cells word pass parity b w hw column turn mv hm⟩
  case tdnRoute word pass parity =>
    change RunKind.tdn pass parity=.tdn j p at hkind
    obtain ⟨rfl,rfl⟩ := RunKind.tdn.inj hkind
    change word.bits≠[] at hne
    change ∃ b w, word.bits=b::w ∧ _
    cases hw : word.bits with
    | nil => exact False.elim (hne hw)
    | cons b w => exact ⟨b,w,rfl,tdn_route_cells word pass parity b w hw turn mv hm⟩
  all_goals simp only [SourcePiece.context] at hkind; cases hkind

/-- Actual final even TDN atoms belong to the checked parity-specific
native template; the native reference system affects no positions. -/
theorem final_tdn_even (n : Nat) (x : Occurrence)
    (hkind : x.source.context.kind=.tdn 11 false)
    (hlen : x.source.context.word.bits.length=ScaleR5.wordLengthR5 n) :
    R5StarOutgoingFrames.ptOf x.localMove.1 ∈ R5EvenTemplates.tdnEven n := by
  obtain ⟨b,w,hw,hc⟩ := tdn_piece_cells x.source x.frame.turn x.localMove
    (List.getElem_mem _) 11 false hkind x.nonemptyWord
  have hwlen : (w.length : Int)+1=RetentionR5Home.Lz n := by
    rw [hw,List.length_cons] at hlen
    unfold RetentionR5Home.Lz
    exact_mod_cast hlen
  rw [← G10RealSlot8TraceGeometry.original_cells 11
    R5NativeWritersFull.witnessSys false b w (0 : Position 3)] at hc
  obtain ⟨pl,hpl,heq⟩ := List.mem_map.mp hc
  exact ⟨11,R5NativeWritersFull.witnessSys,b,w,0,hwlen,pl,hpl,heq.symm⟩

/-- The actual structural Q6 role has an exact native odd geometry,
including its read bit. Guard and port cells are retained. -/
theorem q6_native_geometry (c : ReceiverContext code) (column : Fin c.original.bits.length)
    (index : Fin (c.q6Moves column).length) :
    ∃ g < 7, ∃ q ∈ R5ServiceSeam.qGeo true g,
      R5ServiceSeam.geoBit g=c.original.bits[column.val] ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1 =
        R5LaneR5.laneCell code.tiles.length (R5ServiceInstallLayout.incoming c.receiver c.side)
          (PassDriverChain.cp (column.val : Int) q) := by
  have hm := List.get_mem (c.q6Moves column) index
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,heq⟩ := List.mem_map.mp hm
  obtain ⟨S,hgeom⟩ := R5StarSeedIntake.q6_geom c.original.bits c.word_eq
    c.fields.fields_length column.val column.isLt hmv
  let q := ProbeRowReset.posCell mv.1
  have hgeo : q ∈ R5ServiceSeam.qGeo true (Q6serGen.qgeoOf S (c.original.bits.get column)) :=
    List.mem_map_of_mem hgeom
  refine ⟨Q6serGen.qgeoOf S (c.original.bits.get column),
    (R5ServiceSeam.geo_odd S _).1,q,hgeo,(R5ServiceSeam.geo_odd S _).2,?_⟩
  change ((c.q6Moves column).get index).1 = _
  unfold ReceiverContext.q6Moves
  rw [← congrArg Prod.fst heq]
  change c.place (Position.translate _ mv.1)=c.place (PassDriverChain.cp (column.val : Int) q)
  apply congrArg c.place
  obtain ⟨h0,h1,h2⟩ := R5StarReceiverCube.q6_station_coords c.original.bits.length column.val column.isLt mv.1
  obtain ⟨c0,c1,c2⟩ := R5ServiceSeam.cp_coords (column.val : Int) q
  apply PassDriverTdnKPass.pos_ext
  · rw [h0,c0]; change mv.1 0+_= _+mv.1 0; omega
  · rw [h1,c1]; rfl
  · rw [h2,c2]; rfl

/-- Every actual Q6 role is a native lane point, a literal read guard,
or an interface port; no branch is discarded. -/
theorem q6_classify (c : ReceiverContext code) (column : Fin c.original.bits.length)
    (index : Fin (c.q6Moves column).length) :
    let p := (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1
    p ∈ R5NativeWritersFull.q6Lane code.tiles.length c.receiver ∨
      p ∈ R5NativeWriters.handOwn code.tiles.length (R5ServiceInstallLayout.incoming c.receiver c.side) ∨
      ∃ b, p ∈ R5ServiceInstallLayout.portOwn code.tiles.length b := by
  dsimp only
  obtain ⟨g,hg,q,hq,hbit,hpos⟩ := q6_native_geometry c column index
  have hj : column.val<ScaleR5.wordLengthR5 code.tiles.length := by
    have hlen : c.original.bits.length=R5PayloadScale.r5C code.tiles.length+2 := by
      rw [c.word_eq,← R5StarReceiverCube.receiverC_eq]
      exact c.fields.full_length
    have hC := R5PayloadScale.r5C_add_two code.tiles.length
    have hc := column.isLt
    omega
  by_cases hguard : R5ServiceSeam.isGuard q=true
  · exact Or.inr (Or.inl ⟨column.val,hj,q,hguard,hpos⟩)
  · by_cases hport : ∃ b, (ReceiverRole.move (hcode := hcode) (hseed := hseed)
        (context := c) (.q6 column index)).1 ∈ R5ServiceInstallLayout.portOwn code.tiles.length b
    · exact Or.inr (Or.inr hport)
    · exact Or.inl ⟨R5ServiceInstallLayout.incoming c.receiver c.side,
        (R5ServiceInstallLayout.destination_incoming _ _).1,column.val,hj,g,hg,q,hq,
        by simpa using hguard,hpos,fun b hb => hport ⟨b,hb⟩⟩

/-- The coarse complete-chronology bounds suffice for depth 130 once the
actual row is at height 16. This is symbolic affine geometry in four faces. -/
theorem lane_high_deep (n : Nat) (c : ReceiverContext code) (q : Position 3)
    (hx : -100≤q 0 ∧ q 0≤32*RetentionR5Home.Lz n+60)
    (hy : 16≤q 1 ∧ q 1≤17*RetentionR5Home.hz n+100) :
    R5StarRootOwnership.DeepIn n (Paper.GridLayout.slice.embed c.receiver)
      (R5LaneR5.laneCell n (R5ServiceInstallLayout.incoming c.receiver c.side) q) := by
  intro f
  unfold R5LaneR5.laneCell
  rw [(R5ServiceInstallLayout.destination_incoming _ _).1,R5ServiceModel.centred_at]
  change 130≤RetentionR5Notch.depthOf (ReprR5.halfScale n) f
    (R5LaneR5.lanePt n (R5ServiceInstallLayout.opp c.side) q)
  obtain ⟨hH,hwidth,hL,hh⟩ := P7RegionOwned.scale_facts n
  rw [hH]
  generalize hs : R5ServiceInstallLayout.opp c.side = side
  fin_cases side <;> fin_cases f <;>
    simp only [R5LaneR5.lanePt,R5ServiceInstallLayout.opp,R5ServiceInstallLayout.rotSide,
      R5ServiceInstallLayout.gX,R5ServiceInstallLayout.gY,RetentionR5Notch.depthOf] <;> omega

/-- A source PROBE row is already at chain-frame height at least 16. -/
theorem probe_high (S : System 3 String) (side : Fin 4) (C M : Nat) (ds : List Bool)
    (k : Nat) (pl : S.Placement)
    (hpl : pl ∈ (P5TDrivers.rowDriverS side C M ds k).passSchedule S
      Q6StructuralProbeState.State.head (ProbeWord.probeWord (ProbeWord.rowWord ds k))) :
    16≤pl.position 1 := by
  have hp := List.mem_map_of_mem (f := fun pl => pl.position) hpl
  rw [P5TSchedule.rowSchedule_positions S PassDriverProbeInstance.probeSystem] at hp
  obtain ⟨pn,hpn,heq⟩ := List.mem_map.mp hp
  have hk := List.mem_map_of_mem (f := ProbeScheduleIdx.placementKey PassDriverProbeInstance.probeSystem) hpn
  rw [ProbeScheduleIdx.probePass_bridge] at hk
  obtain ⟨e,he,hkey⟩ := List.mem_map.mp hk
  have hy := R5LaneExtra.probePassIdx_yz _ _ _ _ e he
  have h1 : e.1.2.1=pn.position 1 := congrArg (fun m => m.1.2.1) hkey
  have hpos := congrArg (fun p : Position 3 => p 1) heq
  simp only [ProbeScheduleIdx.rowOffsetKey] at hy
  omega

/-- An actual reset is translated to a row at positive generation height. -/
theorem reset_high (S : System 3 String) (side : Fin 4) (C M : Nat) (ds : List Bool)
    (k : Nat) (pl : S.Placement)
    (hpl : pl ∈ P5TDrivers.resetScheduleAtS S (ProbeRowFrame.rowOffset C M ds k)
      side (ProbeRowFrame.rowParity k) (ProbeRowFrame.probeTail ds k).length) :
    16≤pl.position 1 := by
  have hp := List.mem_map_of_mem (f := fun pl => pl.position) hpl
  rw [P5TSim.resetScheduleAtS_positions S PassDriverProbeInstance.probeSystem] at hp
  obtain ⟨pn,hpn,heq⟩ := List.mem_map.mp hp
  have hk := List.mem_map_of_mem (f := ProbeScheduleIdx.placementKey PassDriverProbeInstance.probeSystem) hpn
  rw [ProbeScheduleIdx.resetAt_bridge] at hk
  obtain ⟨e,he,hkey⟩ := List.mem_map.mp hk
  unfold ProbeScheduleIdx.shiftEntries at he
  obtain ⟨inner,hinner,hshift⟩ := List.mem_map.mp he
  have hy := R5LaneExtra.resetIdx_yz _ _ inner hinner
  have h1 := congrArg (fun m => m.1.2.1) hkey
  rw [← hshift] at h1
  have hpos := congrArg (fun p : Position 3 => p 1) heq
  change (ProbeScheduleIdx.addKey (ProbeScheduleIdx.keyPos (ProbeRowFrame.rowOffset C M ds k)) inner.1).2.1 = pn.position 1 at h1
  rw [ProbeScheduleIdx.rowOffsetKey_eq] at h1
  simp only [ProbeScheduleIdx.addKey,ProbeScheduleIdx.rowOffsetKey] at h1
  omega

/-- Every APEX script cell is deep in its receiver's own block. -/
theorem apex_deep (c : ReceiverContext code) (index : Fin 55) :
    R5StarRootOwnership.DeepIn code.tiles.length (Paper.GridLayout.slice.embed c.receiver)
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.apex index)).1 := by
  rw [R5StarOwnIntakeRet.apex_lane]
  have hoff := R5ZoneTable.apexOff_bounds index
  obtain ⟨-, -,hL,hh⟩ := P7RegionOwned.scale_facts code.tiles.length
  apply lane_high_deep <;>
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> omega

/-- Every actual PROBE script cell is deep in its receiver block. -/
theorem probe_deep (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length) :
    R5StarRootOwnership.DeepIn code.tiles.length (Paper.GridLayout.slice.embed context.receiver)
        (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.probe row index)).1 := by
  show R5StarRootOwnership.DeepIn code.tiles.length (Paper.GridLayout.slice.embed context.receiver) ((context.probeMoves hcode hseed row).get index).1
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.probeMoves hcode hseed row,
      m = (context.probeMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.probeMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow : row.val < ProbeWord.val context.fields.ds + 1 := by
    have h := row.isLt
    simp only [ReceiverContext.height, R5StarReceiverCube.receiverHeight_eq] at h
    rw [context.probe_eq, R5StarReceiverCube.receiverProbe_eq, R5IntakeTailRuns.val_seedProbe]
    exact h
  have hhigh := probe_high (simulator code hcode hseed) context.side context.C context.M
    context.fields.ds row.val pl hpl
  have hmem : pl ∈ P5TSchedule.completeScheduleS (simulator code hcode hseed) context.side
      context.C context.M context.fields.ds :=
    R5StarReceiverCube.probe_mem_completeS _ _ _ _ _ row.val hrow pl hpl
  rw [show context.C = R5PayloadScale.r5C _ from R5StarReceiverCube.receiverC_eq _,
    show context.M = R5PayloadScale.r5M _ from R5StarReceiverCube.receiverM_eq _, context.probe_eq,
    R5StarReceiverCube.receiverProbe_eq] at hmem
  obtain ⟨hx,hy,hz⟩ := R5StarReceiverCube.completeS_bounds _ _ _ (List.mem_map_of_mem hmem)
  exact lane_high_deep code.tiles.length context pl.position hx ⟨hhigh,hy.2⟩


/-- Every actual RESET script cell is deep in its receiver block. -/
theorem reset_deep (context : ReceiverContext code) (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length) :
    R5StarRootOwnership.DeepIn code.tiles.length (Paper.GridLayout.slice.embed context.receiver)
        (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.reset row index)).1 := by
  show R5StarRootOwnership.DeepIn code.tiles.length (Paper.GridLayout.slice.embed context.receiver) ((context.resetMoves hcode hseed row).get index).1
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.resetMoves hcode hseed row,
      m = (context.resetMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.resetMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow := row.isLt
  simp only [ReceiverContext.C, ReceiverContext.M, R5StarReceiverCube.receiverC_eq, R5StarReceiverCube.receiverM_eq, context.probe_eq,
    R5StarReceiverCube.receiverProbe_eq] at hpl
  simp only [ReceiverContext.height, R5StarReceiverCube.receiverHeight_eq] at hrow
  rw [← R5IntakeTailRuns.val_seedProbe] at hrow
  have hhigh := reset_high (simulator code hcode hseed) context.side
    (R5PayloadScale.r5C code.tiles.length) (R5PayloadScale.r5M code.tiles.length)
    (MacroSeedR5Word.seedProbe code.tiles.length) row.val pl hpl
  have hmem := R5StarReceiverCube.reset_mem_completeS _ _ _ _ _ _ hrow pl hpl
  obtain ⟨hx,hy,hz⟩ := R5StarReceiverCube.completeS_bounds _ _ _ (List.mem_map_of_mem hmem)
  exact lane_high_deep code.tiles.length context pl.position hx ⟨hhigh,hy.2⟩


section ActualLane
variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials : SourceMaterial.AuthenticatedMaterials ancestry)
include materials

/-- The actual foreign crossing window at an intake lane point of height
at least -1 is one of the three final TDN windows. -/
theorem foreign_lane_window (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver) (hr : r ∈ R5StarCaseHeadNoClaim.intakeRoles hcode hseed c)
    (hp : (history.placement o).position = r.move.1)
    (q : Position 3) (hq : r.move.1 = c.place q) (hy : -1 ≤ q 1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    ∃ (s idx i : Nat) (site : RetentionR5Home.Site),
      At code.tiles.length ρ bay s idx i x.source.context x.frame ∧
      R5ChainCrossSplit.siteLeg code.tiles.length site=chainLegAt code.tiles.length bay idx ∧
      (RetentionR5Home.leg code.tiles.length site).lo≤(i : Int) ∧
      (i : Int)≤(RetentionR5Home.leg code.tiles.length site).hi ∧
      R5EvenTemplates.IsFinal site (i : Int) ∧
      x.position=RetentionR5Home.place code.tiles.length (Paper.GridLayout.slice.embed ρ.word.sender) s
        ((RetentionR5Home.leg code.tiles.length site).place (i : Int)
          (R5StarOutgoingFrames.ptOf x.localMove.1)) := by
  have hedge := R5StarForeignIntakeGeometry.foreign_edge ancestry materials o x hx c r hne hr hp hO
  have hout := R5StarForeignIntakeGeometry.foreign_outside ancestry o x hx c r hne hp hO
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
  have hn := (ancestry.registration o).node_eq
  rw [hx] at hn
  have hxpos : x.position = (history.placement o).position := congrArg Prod.fst hn
  have heq : RetentionR5Commit.recv (ScaleR5.scaleR5 code.tiles.length)
      (RetentionR5Commit.face sd site)
      (ScaleR5.rot ((RetentionR5Home.leg code.tiles.length site).place (i : Int)
        (R5StarOutgoingFrames.ptOf x.localMove.1)) (s % 4)) =
      R5LaneR5.lanePt code.tiles.length (R5ServiceInstallLayout.opp c.side) q := by
    apply R5StarIntakeBands.at_inj code.tiles.length (Paper.GridLayout.slice.embed c.receiver)
    exact hpoint.symm.trans (hxpos.trans (hp.trans (hq.trans (by
      unfold ReceiverContext.place R5LaneR5.laneCell
      rw [(R5ServiceInstallLayout.destination_incoming _ _).1]
      rfl))))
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

/-- At an intake lane point of height at least -1, a foreign crossing is
an even final TDN pass. The incoming edge is proved from the original setting. -/
theorem foreign_lane_final (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver) (hr : r ∈ R5StarCaseHeadNoClaim.intakeRoles hcode hseed c)
    (hp : (history.placement o).position = r.move.1)
    (q : Position 3) (hq : r.move.1 = c.place q) (hy : -1 ≤ q 1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    x.source.context.kind = .tdn 11 false := by
  obtain ⟨s,idx,i,site,hAt,hsite,-,-,hfin,-⟩ :=
    foreign_lane_window ancestry materials o x hx c r hne hr hp q hq hy hO
  obtain ⟨hseg,hi⟩ := final_window_index code.tiles.length bay idx i site hAt.1 hsite hfin
  have hcl := hAt.2.2.2.2
  rw [hseg] at hcl
  obtain ⟨-,hpass,p,hkind,-⟩ := hcl
  have hpassEq : (⟨tdnOff bay+i,hpass⟩ : Fin 12) = 11 := Fin.ext hi
  rw [hpassEq] at hkind
  have he : x.source.context.kind = .tdn 11 p := hkind
  rw [tdn11_kind_parity hO he] at he
  exact he

/-- The actual final TDN point lies in the exact parity-specific transit
footprint. Port membership is retained for the caller to classify. -/
theorem foreign_lane_transit (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver) (hr : r ∈ R5StarCaseHeadNoClaim.intakeRoles hcode hseed c)
    (hp : (history.placement o).position = r.move.1)
    (q : Position 3) (hq : r.move.1 = c.place q) (hy : -1 ≤ q 1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    RetentionR5Home.r5Transit code.tiles.length (R5EvenTemplates.evenTemplates code.tiles.length)
      (Paper.GridLayout.slice.embed ρ.word.sender) x.position := by
  obtain ⟨s,idx,i,site,hAt,hsite,hlo,hhi,hfin,hpos⟩ :=
    foreign_lane_window ancestry materials o x hx c r hne hr hp q hq hy hO
  have hkind := foreign_lane_final ancestry materials o x hx c r hne hr hp q hq hy hO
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
    R5StarForeignIntakeGeometry.foreign_outside ancestry o x hx c r hne hp hO⟩
  rw [place_mod] at hpos
  exact hpos

omit materials

/-- Every structural CHAIN move has its actual native chain key. -/
theorem walk_key_position (n : Nat) (side : Fin 4) (mv : R5StarOutgoingSource.StringMove)
    (hmv : mv ∈ P5TDrivers.walkMovesS side (R5PayloadScale.r5C n) (R5PayloadScale.r5M n)) :
    ∃ x ∈ ProbeScheduleIdx.chainIdx (R5PayloadScale.r5C n) (R5PayloadScale.r5M n),
      mv.1 = R5LaneExtra.keyPos x.1 := by
  have hpos : mv.1 ∈ (P5TDrivers.walkMovesS side
      (R5PayloadScale.r5C n) (R5PayloadScale.r5M n)).map Prod.fst := List.mem_map_of_mem hmv
  rw [P5TSim.walkMovesS_pos] at hpos
  obtain ⟨mv',hmv',heq⟩ := List.mem_map.mp hpos
  obtain ⟨x,hx,hkey⟩ := P7RegionBounds.walk_key hmv'
  refine ⟨x,hx,?_⟩
  rw [← hkey,← heq]
  funext i
  fin_cases i <;> rfl

/-- Every actual structural CHAIN point is above the first lane row. -/
theorem walk_y_ge_two (n : Nat) (side : Fin 4) (mv : R5StarOutgoingSource.StringMove)
    (hmv : mv ∈ P5TDrivers.walkMovesS side (R5PayloadScale.r5C n) (R5PayloadScale.r5M n)) :
    2 ≤ mv.1 1 := by
  obtain ⟨x,hx,hpos⟩ := walk_key_position n side mv hmv
  rw [hpos]
  exact (R5NativeWriters.chain_inBox hx).2

include materials

/-- Foreign material meeting a structural CHAIN site is an even final TDN pass. -/
theorem foreign_chain_final (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (index : Fin c.chainMoves.length)
    (hne : x.owner ≠ c.receiver)
    (hp : (history.placement o).position =
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.chain index)).1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    x.source.context.kind = .tdn 11 false := by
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
  exact foreign_lane_final ancestry materials o x hx c (.chain index) hne
    (R5StarCaseHeadNoClaim.mem_intakeRoles c _ trivial) hp mv.1 hq (by omega) hO

/-- An actual foreign outgoing atom cannot coincide with any structural
CHAIN script role, using exact source-template membership. -/
theorem foreign_chain_miss (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (index : Fin c.chainMoves.length)
    (hne : x.owner ≠ c.receiver)
    (hp : (history.placement o).position =
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.chain index)).1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    False := by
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
  have htrans := foreign_lane_transit ancestry materials o x hx c (.chain index) hne
    (R5StarCaseHeadNoClaim.mem_intakeRoles c _ trivial) hp mv.1 hq (by omega) hO
  have hn := (ancestry.registration o).node_eq
  rw [hx] at hn
  have hpoint : x.position=(ReceiverRole.move (hcode := hcode) (hseed := hseed)
      (context := c) (.chain index)).1 := (congrArg Prod.fst hn).trans hp
  rw [hpoint] at htrans
  have hc : (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.chain index)).1 ∈
      R5ServiceModel.crossCells code.tiles.length (R5EvenTemplates.evenTemplates code.tiles.length) ρ.word.sender :=
    ⟨htrans,fun b => chain_not_port c index b⟩
  exact chain_not_cross c index ρ.word.sender (R5NativeWritersFull.even_cross_sub hc)

/-- Foreign material meeting a structural Q6 site is an even final TDN pass. -/
theorem foreign_q6_final (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (column : Fin c.original.bits.length)
    (index : Fin (c.q6Moves column).length) (hne : x.owner ≠ c.receiver)
    (hp : (history.placement o).position =
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    x.source.context.kind = .tdn 11 false := by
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
  exact foreign_lane_final ancestry materials o x hx c (.q6 column index) hne
    (R5StarCaseHeadNoClaim.mem_intakeRoles c _ trivial) hp q hq hy hO

/-- A foreign coincidence with the actual Q6 script is confined to a
read guard or interface port. All ordinary Q6 positions are excluded. -/
theorem foreign_q6_interface (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (column : Fin c.original.bits.length)
    (index : Fin (c.q6Moves column).length) (hne : x.owner ≠ c.receiver)
    (hp : (history.placement o).position =
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1 ∈
      R5NativeWriters.handOwn code.tiles.length (R5ServiceInstallLayout.incoming c.receiver c.side) ∨
    ∃ b, (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1 ∈
      R5ServiceInstallLayout.portOwn code.tiles.length b := by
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
  have htrans := foreign_lane_transit ancestry materials o x hx c (.q6 column index) hne
    (R5StarCaseHeadNoClaim.mem_intakeRoles c _ trivial) hp q hq hy hO
  rcases q6_classify c column index with hlane | hinter
  · have hn := (ancestry.registration o).node_eq
    rw [hx] at hn
    have hpoint : x.position=(ReceiverRole.move (hcode := hcode) (hseed := hseed)
        (context := c) (.q6 column index)).1 := (congrArg Prod.fst hn).trans hp
    rw [hpoint] at htrans
    have hports : ∀ b, (ReceiverRole.move (hcode := hcode) (hseed := hseed)
        (context := c) (.q6 column index)).1 ∉ R5ServiceInstallLayout.portOwn code.tiles.length b := by
      obtain ⟨e,-,j,-,g,-,q,-,-,-,hports⟩ := hlane
      exact hports
    exact False.elim (R5NativeWritersFull.q6_not_cross code.tiles.length ⟨htrans,hports⟩ hlane)
  · exact hinter

/-- All actual foreign coincidences with the complete intake script are
Q6 interface cells. PROBE, resets and APEX are excluded by depth, CHAIN by
exact native crossing geometry, and claim by the actual outgoing envelope. -/
theorem foreign_intake_q6 (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source=.outgoing x) (c : ReceiverContext code)
    (hne : x.owner≠c.receiver) (r : ReceiverRole hcode hseed c)
    (hr : r ∈ R5StarCaseHeadNoClaim.intakeRoles hcode hseed c)
    (hp : (history.placement o).position=r.move.1) :
    ∃ (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length),
      r=.q6 column index ∧
      (r.move.1 ∈ R5NativeWriters.handOwn code.tiles.length
        (R5ServiceInstallLayout.incoming c.receiver c.side) ∨
       ∃ b, r.move.1 ∈ R5ServiceInstallLayout.portOwn code.tiles.length b) := by
  obtain ⟨ρ,bay,hO⟩ := R5StarForeignIntakeGeometry.registered_O_at ancestry o x hx
  have hi := R5StarIntakeBands.isIntake_of_mem c r hr
  cases r with
  | q6 column index => exact ⟨column,index,rfl,
      foreign_q6_interface ancestry materials o x hx c column index hne hp hO⟩
  | chain index => exact False.elim (foreign_chain_miss ancestry materials o x hx c index hne hp hO)
  | probe row index =>
      exact False.elim (R5StarForeignIntakeGeometry.foreign_not_deep ancestry materials o x hx c (.probe row index)
        hne hp (probe_deep c row index))
  | reset row index =>
      exact False.elim (R5StarForeignIntakeGeometry.foreign_not_deep ancestry materials o x hx c (.reset row index)
        hne hp (reset_deep c row index))
  | apex index =>
      exact False.elim (R5StarForeignIntakeGeometry.foreign_not_deep ancestry materials o x hx c (.apex index)
        hne hp (apex_deep c index))
  | claim =>
      exact False.elim (R5StarForeignIntakeGeometry.foreign_no_claim ancestry materials o x hx c .claim hne hp trivial)
  | ret index => exact hi.elim
  | cd index => exact hi.elim

end ActualLane

/-- Exact original-Setting localization of the remaining tile-equality
obligation: only an actual Q6 read guard or port can survive. -/
theorem foreign_intake_q6_setting :
    R5StarCaseHeadNoClaim.Setting code hcode hseed fun _ placements run _ ancestry c =>
      ∀ (o : (SourceHistory.finite placements run).NonseedOccurrence) (x : Occurrence),
        (ancestry.registration o).source=.outgoing x → x.owner≠c.receiver →
        ∀ r ∈ R5StarCaseHeadNoClaim.intakeRoles hcode hseed c,
          ((SourceHistory.finite placements run).placement o).position=r.move.1 →
          ∃ (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length),
            r=.q6 column index ∧
            (r.move.1 ∈ R5NativeWriters.handOwn code.tiles.length
              (R5ServiceInstallLayout.incoming c.receiver c.side) ∨
             ∃ b, r.move.1 ∈ R5ServiceInstallLayout.portOwn code.tiles.length b) := by
  intro st placements run raw ancestry materials child c role hreg hclaim hselect hund o x hx hne r hr hp
  exact foreign_intake_q6 ancestry materials o x hx c hne r hr hp

end
end Tile.Section4.Round3.R5StarForeignIntakeDisjoint

open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms chain_lane
open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms chain_not_port
open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms chain_not_cross

open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms tdn11_kind_parity

open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms foreign_lane_final

open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms foreign_chain_final
open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms foreign_q6_final

open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms tdn_station_cells
open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms tdn_route_cells

open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms final_tdn_even

open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms foreign_lane_transit

open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms foreign_chain_miss
open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms q6_classify

open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms foreign_q6_interface

open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms apex_deep
open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms probe_high
open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms reset_high

open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms probe_deep
open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms reset_deep

open Tile.Section4.Round3.R5StarForeignIntakeDisjoint in
#print axioms foreign_intake_q6_setting
