/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.DesiredTakeContinuation
import Tile.Construction.Labels.ForeignIntakeSeed
import Tile.Construction.Tower.Chronology
import Tile.Construction.Intake.ProspectiveWordCoupling

/-! Ambient census for a prospective receiver in an undecoded block.
No actual registration of that future receiver is assumed. Every occupied
site is classified using the certificate's actual finite or omega history. -/
set_option autoImplicit false
namespace Tile.Construction.Intake.ProspectiveReceiverAmbient
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Invariant.RootOwnership Tile.Construction.Seed.Interior
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- No actual registered source in the certificate is owned by an
undecoded block. This covers all five source families and both histories. -/
theorem owner_ne_undecoded (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y=none) (o : cert.history.NonseedOccurrence) :
    (cert.ancestry.registration o).source.owner≠y := by
  intro howner
  obtain ⟨t,ht⟩ := cert.owner_decoded o
  rw [howner,hy] at ht
  cases ht

/-- Every actual nonseed atom inside an undecoded block is a foreign
outgoing atom, with depth at most 122 from one crossed face. -/
theorem nonseed_in_undecoded (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y=none) (o : cert.history.NonseedOccurrence)
    (hc : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (cert.history.placement o).position=
      Tile.Construction.Encoding.GridLayout.slice.embed y) :
    ∃ x : Occurrence, (cert.ancestry.registration o).source=.outgoing x ∧ x.owner≠y ∧
      ∃ f : Fin 4, Tile.Construction.Native.RetentionNotch.depthOf
          (Tile.Construction.Model.Repr.halfScale code.tiles.length) f
        (Tile.Construction.Model.ServiceModel.centred code.tiles.length
            (Tile.Construction.Encoding.GridLayout.slice.embed y)
          (cert.history.placement o).position)≤122 := by
  have hne := owner_ne_undecoded cert y hy o
  have he := Tile.Construction.Tower.Sites.registrationEnvelope code hcode hseed G cert.history
    cert.raw cert.ancestry cert.materials o
  rcases he with hin | ⟨hout,f,hblock,hdepth⟩
  · rw [hc] at hin
    exact False.elim (hne (embed_injective hin.symm))
  · rw [hc] at hdepth
    cases hs : (cert.ancestry.registration o).source with
    | outgoing x =>
      refine ⟨x,rfl,?_,f,hdepth⟩
      simpa only [hs,AuthSource.owner] using hne
    | receiver c r => simp only [hs,IsOutgoingSource] at hout
    | selectStation r choice => simp only [hs,IsOutgoingSource] at hout
    | selectReturn r choice => simp only [hs,IsOutgoingSource] at hout
    | dispatch d => simp only [hs,IsOutgoingSource] at hout

/-- Exact occupied-site census in an undecoded block: literal seed, or a
registered foreign outgoing source. No future HEAD or receiver is introduced. -/
theorem occupied_census (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y=none) (p : Position 3) (t : TileType 3 (GluePort String))
    (hc : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        p=Tile.Construction.Encoding.GridLayout.slice.embed y)
    (hp : G.1 p=some t) :
    (simulator code hcode hseed).seed p=some t ∨
    ∃ (o : cert.history.NonseedOccurrence) (x : Occurrence),
      (cert.ancestry.registration o).source=.outgoing x ∧
      (cert.history.placement o).position=p ∧ (cert.history.placement o).tile=t ∧ x.owner≠y ∧
      ∃ f : Fin 4, Tile.Construction.Native.RetentionNotch.depthOf
          (Tile.Construction.Model.Repr.halfScale code.tiles.length) f
        (Tile.Construction.Model.ServiceModel.centred code.tiles.length
            (Tile.Construction.Encoding.GridLayout.slice.embed y) p)≤122 := by
  rcases final_seed_or_occurrence cert.history hp with hs | ⟨o,hpos,htile⟩
  · exact Or.inl hs
  · obtain ⟨x,hx,hne,f,hd⟩ := nonseed_in_undecoded cert y hy o (by rw [hpos]; exact hc)
    rw [hpos] at hd
    exact Or.inr ⟨o,x,hx,hpos,htile,hne,f,hd⟩

/-- Every deep cell of an undecoded block is vacant in the ambient state,
including states obtained by omega production. -/
theorem deep_vacant (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y=none) (p : Position 3)
    (hc : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        p=Tile.Construction.Encoding.GridLayout.slice.embed y)
    (hd : Deep code.tiles.length p) : G.1 p=none := by
  have hyR : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice G.1 y=none := by
    rw [cert.decode_eq]
    exact hy
  have hnotSeed := ne_origin_of_undecoded cert.history.producible hyR
  cases hp : G.1 p with
  | none => rfl
  | some t =>
    rcases occupied_census cert y hy p t hc hp with hs | ⟨o,x,hx,hpos,htile,hne,f,hdepth⟩
    · rw [seed_vacant_of_deep hnotSeed hc hd] at hs
      cases hs
    · have hdeep := hd f
      rw [hc] at hdeep
      omega

/-- Every prospective RET script site is ambient-vacant before this block
decodes. No actual RET or HEAD is required. -/
theorem ret_vacant (cert : LineageCertificate code hcode hseed G alpha)
    (c : ReceiverContext code) (hy : alpha.1 c.receiver=none)
    (index : Fin (c.retMoves hcode hseed).length) :
    G.1 (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.ret index)).1=none :=
  deep_vacant cert c.receiver hy _ (Tile.Construction.Intake.ReceiverCube.receiverCube c
      (.ret index))
    (Tile.Construction.Progress.PreEntryDeep.ret_deep c index)

/-- Every prospective C'/D' script site is ambient-vacant. -/
theorem cd_vacant (cert : LineageCertificate code hcode hseed G alpha)
    (c : ReceiverContext code) (hy : alpha.1 c.receiver=none)
    (index : Fin (c.cdMoves hcode hseed).length) :
    G.1 (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.cd index)).1=none :=
  deep_vacant cert c.receiver hy _ (Tile.Construction.Intake.ReceiverCube.receiverCube c
      (.cd index))
    (Tile.Construction.Progress.PreEntryDeep.cd_deep c index)

/-- Every even SELECT station anchored to the prospective context is
ambient-vacant, including the complete coherent prefix through TAKE. -/
theorem station_vacant (cert : LineageCertificate code hcode hseed G alpha)
    (c : ReceiverContext code) (hy : alpha.1 c.receiver=none) (r : SelectStationRole)
    (hr : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed c r) :
        G.1 r.position=none := by
  have hc := Tile.Construction.Select.Cube.selectCube r ⟨c,hr⟩
  have hs : r.word.sender=c.receiver := by rw [hr.1]; rfl
  rw [hs] at hc
  exact deep_vacant cert c.receiver hy r.position hc
      (Tile.Construction.Select.Clearance.station_deep c r hr)

/-- The initialized seed centre cannot be a registered claim in this
actual certificate history, whether finite or omega. -/
theorem claim_receiver_ne_seed (cert : LineageCertificate code hcode hseed G alpha)
    (o : cert.history.NonseedOccurrence) (c : ReceiverContext code)
    (hreg : (cert.ancestry.registration o).source=.receiver c .claim) :
    c.receiver≠(nativeSeedInput code hseed).origin := by
  intro heq
  obtain ⟨tile,hseedTile,-⟩ := Tile.Construction.Transport.SenderPrime.seed_centre (code := code)
      (hcode := hcode) (hseed := hseed)
  have hcenter : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center=
      Tile.Construction.Model.Repr.centerOff code.tiles.length := by
          rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl
  have hsite : Tile.Construction.Transport.WitnessTransport.cellPos
      (nativeSeedInput code hseed).origin
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center=c.centre hcode
          hseed := by
    rw [hcenter,Tile.Construction.Intake.ReceiverCube.context_centre,heq]
  have hn := (cert.ancestry.registration o).node_eq
  rw [hreg] at hn
  have hp : (cert.history.placement o).position=c.centre hcode hseed := (congrArg Prod.fst hn).symm
  have hnone := Tile.Construction.Tower.Sites.history_nonseed cert.history o
  rw [hp,← hsite,hseedTile] at hnone
  cases hnone

/-- An actual source selection is rooted outside the initialized seed
owner, without assuming its future dispatch root is already registered. -/
theorem selection_sender_ne_seed (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    sel.root.word.sender≠(nativeSeedInput code hseed).origin := by
  have hs : sel.role.word.sender=sel.root.word.sender := by
    rw [sel.word_eq]
    change sel.context.receiver=sel.root.word.sender
    exact sel.receiver_eq.trans sel.root_sender.symm
  have hsel : Tile.Construction.Progress.FiniteEnvelope.SelectPresent cert.ancestry
      sel.root.word.sender :=
    ⟨sel.take,Or.inl ⟨sel.role,sel.choice,sel.take_reg,hs⟩⟩
  obtain ⟨claim,c,hclaim,hreceiver⟩ :=
      Tile.Construction.Progress.OwnerDescent.selectPresent_claimPresent hsel
  intro hroot
  exact claim_receiver_ne_seed cert claim c hclaim (hreceiver.trans hroot)

/-- The literal seed misses every intake role of a prospective context
whose sender is outside the initialized seed block. -/
theorem seed_intake_vacant (cert : LineageCertificate code hcode hseed G alpha)
    (c : ReceiverContext code) (hy : alpha.1 c.receiver=none)
    (hsender : (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver
        c.side).1≠(nativeSeedInput code hseed).origin)
    (r : ReceiverRole hcode hseed c)
        (hr : r ∈ Tile.Construction.Progress.CaseHeadNoClaim.intakeRoles hcode hseed c) :
    (simulator code hcode hseed).seed r.move.1=none := by
  have hyR : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice G.1 c.receiver=none := by
    rw [cert.decode_eq]; exact hy
  have hb := ne_origin_of_undecoded cert.history.producible hyR
  have hi := Tile.Construction.Intake.Bands.isIntake_of_mem c r hr
  cases r with
  | q6 column index =>
    exact Tile.Construction.Seed.Intake.q6_seed c hb (fun hf => False.elim (hsender hf.1)) column
        index
  | chain index => exact Tile.Construction.Seed.Intake.chain_seed c hb index
  | probe row index => exact Tile.Construction.Seed.Intake.probe_seed c hb row index
  | reset row index => exact Tile.Construction.Seed.Intake.reset_seed c hb row index
  | apex index => exact Tile.Construction.Seed.Intake.apex_seed c hb index
  | claim => exact Tile.Construction.Seed.Intake.claim_seed c hb
  | ret index => exact hi.elim
  | cd index => exact hi.elim

/-- Every desired receiver/SELECT move is seed-vacant on this nonseed
incoming edge; no actual registration of the context is used. -/
theorem desired_seed_vacant (cert : LineageCertificate code hcode hseed G alpha)
    (c : ReceiverContext code) (hy : alpha.1 c.receiver=none)
    (hsender : (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver
        c.side).1≠(nativeSeedInput code hseed).origin)
    (take : SelectStationRole) (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
        c take) :
    ∀ a ∈ Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
        (hseed := hseed) c take,
      (simulator code hcode hseed).seed a.1=none := by
  have hyR : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice G.1 c.receiver=none := by
    rw [cert.decode_eq]; exact hy
  have hb := ne_origin_of_undecoded cert.history.producible hyR
  rw [Tile.Construction.Intake.DesiredTakeContinuation.desiredList_eq]
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    rcases Tile.Construction.Intake.DesiredTakeContinuation.receiverRoles_cases c r hr with
        hi | hret
    · exact seed_intake_vacant cert c hy hsender r hi
    · cases r with
      | ret index =>
          exact seed_vacant_of_deep hb (Tile.Construction.Intake.ReceiverCube.receiverCube c
              (.ret index))
            (Tile.Construction.Progress.PreEntryDeep.ret_deep c index)
      | cd index =>
          exact seed_vacant_of_deep hb (Tile.Construction.Intake.ReceiverCube.receiverCube c
              (.cd index))
            (Tile.Construction.Progress.PreEntryDeep.cd_deep c index)
      | _ => exact hret.elim
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    have hn := Tile.Construction.Intake.DesiredTakeContinuation.chosen_roles_native c take htake r
        hr
    have hc := Tile.Construction.Select.Cube.selectCube r ⟨c,hn⟩
    have hs : r.word.sender=c.receiver := by rw [hn.1]; rfl
    rw [hs] at hc
    exact seed_vacant_of_deep hb hc (Tile.Construction.Select.Clearance.station_deep c r hn)

/-- Seed clearance of the actual-selection prospective receiver, with
arbitrary future references and version. -/
theorem prospective_seed_vacant (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y=none) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3) (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)=y)
    (futureGate futureHead : EntryRef) (futureVersion : Nat) (take : SelectStationRole)
    (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
      (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
          futureVersion) take) :
    ∀ a ∈ Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
        (hseed := hseed)
      (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
          futureVersion) take,
      (simulator code hcode hseed).seed a.1=none := by
  apply desired_seed_vacant cert _ (by change alpha.1
                                          (Tile.Construction.Model.ServiceInstallLayout.destination
                                          _)=none; rw [hface]; exact hy)
    (take := take) (htake := htake)
  change (Tile.Construction.Model.ServiceInstallLayout.incoming
      (Tile.Construction.Model.ServiceInstallLayout.destination _)
    (Tile.Construction.Model.ServiceInstallLayout.receivingSide _)).1≠_
  rw [Tile.Construction.Model.ServiceInstallLayout.incoming_destination]
  exact selection_sender_ne_seed cert sel

/-- The stronger depth-130 predicate gives ambient vacancy directly. -/
theorem deepIn_vacant (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y=none) (p : Position 3)
    (hc : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        p=Tile.Construction.Encoding.GridLayout.slice.embed y)
    (hd : DeepIn code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed y) p) :
        G.1 p=none := by
  apply deep_vacant cert y hy p hc
  intro f
  rw [hc]
  have := hd f
  omega

/-- A prospective CHAIN site is empty in an undecoded certificate block:
seed clearance is static, and every other occupant is a foreign crossing. -/
theorem chain_vacant (cert : LineageCertificate code hcode hseed G alpha)
    (c : ReceiverContext code) (hy : alpha.1 c.receiver=none)
    (index : Fin c.chainMoves.length) :
    G.1 (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
        (.chain index)).1=none := by
  have hc := Tile.Construction.Intake.ReceiverCube.receiverCube (hcode := hcode) (hseed := hseed) c
      (.chain index)
  have hyR : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice G.1 c.receiver=none := by
    rw [cert.decode_eq]; exact hy
  have hb := ne_origin_of_undecoded cert.history.producible hyR
  cases hp : G.1 (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
      (.chain index)).1 with
  | none => rfl
  | some tile =>
    rcases occupied_census cert c.receiver hy _ tile hc hp with hs | ⟨o,x,hx,hpos,htile,hne,f,hd⟩
    · rw [Tile.Construction.Seed.Intake.chain_seed c hb index] at hs
      cases hs
    · obtain ⟨ρ,bay,hO⟩ := Tile.Construction.Labels.ForeignIntakeGeometry.registered_O_at
        cert.ancestry o x hx
      exact False.elim (Tile.Construction.Labels.ForeignIntakeDisjoint.foreign_chain_miss
          cert.ancestry cert.materials
        o x hx c index hne hpos hO)

/-- Only a Q6 role can remain occupied among all prospective receiver
roles. All other constructor cases are intrinsically vacant. -/
theorem receiver_vacant_or_q6 (cert : LineageCertificate code hcode hseed G alpha)
    (c : ReceiverContext code) (hy : alpha.1 c.receiver=none) (r : ReceiverRole hcode hseed c) :
    (∃ (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length),
        r=.q6 column index) ∨
      G.1 r.move.1=none := by
  cases r with
  | q6 column index => exact Or.inl ⟨column,index,rfl⟩
  | chain index => exact Or.inr (chain_vacant cert c hy index)
  | probe row index =>
    exact Or.inr
        (deepIn_vacant cert c.receiver hy _ (Tile.Construction.Intake.ReceiverCube.receiverCube c
        (.probe row index))
      (Tile.Construction.Labels.ForeignIntakeDisjoint.probe_deep c row index))
  | reset row index =>
    exact Or.inr
        (deepIn_vacant cert c.receiver hy _ (Tile.Construction.Intake.ReceiverCube.receiverCube c
        (.reset row index))
      (Tile.Construction.Labels.ForeignIntakeDisjoint.reset_deep c row index))
  | apex index =>
    exact Or.inr
        (deepIn_vacant cert c.receiver hy _ (Tile.Construction.Intake.ReceiverCube.receiverCube c
        (.apex index))
      (Tile.Construction.Labels.ForeignIntakeDisjoint.apex_deep c index))
  | claim =>
    apply Or.inr
    apply deepIn_vacant cert c.receiver hy _ (Tile.Construction.Intake.ReceiverCube.receiverCube
        c .claim)
    change DeepIn code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed c.receiver)
        (c.centre hcode hseed)
    rw [Tile.Construction.Intake.ReceiverCube.context_centre]
    exact centre_deepIn code.tiles.length _
  | ret index => exact Or.inr (ret_vacant cert c hy index)
  | cd index => exact Or.inr (cd_vacant cert c hy index)

/-- The complete desired-list ambient comparison reduces to the actual
Q6 geometry; this classification makes no assertion that the future
receiver, HEAD, claim or TAKE is already registered. -/
theorem desired_occupied_q6 (cert : LineageCertificate code hcode hseed G alpha)
    (c : ReceiverContext code) (hy : alpha.1 c.receiver=none)
    (take : SelectStationRole) (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
        c take)
    (a : Tile.Construction.Intake.DesiredTakeContinuation.Move)
    (ha : a ∈ Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
        (hseed := hseed) c take)
    (tile : TileType 3 (GluePort String)) (hp : G.1 a.1=some tile) :
    ∃ (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length),
      a=ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index) := by
  rw [Tile.Construction.Intake.DesiredTakeContinuation.desiredList_eq] at ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    rcases receiver_vacant_or_q6 cert c hy r with ⟨column,index,rfl⟩ | hv
    · exact ⟨column,index,rfl⟩
    · rw [hv] at hp
      cases hp
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    have hn := Tile.Construction.Intake.DesiredTakeContinuation.chosen_roles_native c take htake r
        hr
    rw [station_vacant cert c hy r hn] at hp
    cases hp


/-- The entire prospective continuation is vacant in the original ambient
assembly. Actual foreign roots are compared to the actual source TAKE;
no registration of a future receiver or future dispatch is used. -/
theorem prospective_vacant (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y=none) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3) (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)=y)
    (futureGate futureHead : EntryRef) (futureVersion : Nat) (take : SelectStationRole)
    (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
      (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
          futureVersion) take) :
    ∀ a ∈ Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
        (hseed := hseed)
      (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
          futureVersion) take,
      G.1 a.1=none := by
  let c := Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
      futureVersion
  have hrecv : c.receiver=y := hface
  have hyc : alpha.1 c.receiver=none := by rw [hrecv]; exact hy
  have hseedV := prospective_seed_vacant cert y hy e sel bay hface
    futureGate futureHead futureVersion take htake
  intro a ha
  cases hp : G.1 a.1 with
  | none => rfl
  | some tile =>
    obtain ⟨column,index,haq⟩ := desired_occupied_q6 cert c hyc take htake a ha tile hp
    have hc := Tile.Construction.Intake.DesiredTakeContinuation.cube c take htake a ha
    rcases occupied_census cert c.receiver hyc a.1 tile hc hp with hs | ⟨o,x,hx,hpos,htile,hne,f,hd⟩
    · rw [hseedV a ha] at hs
      cases hs
    · obtain ⟨src,d,bayD,hreg,hanc,hlt,hO⟩ :=
        Tile.Construction.Labels.ForeignIntakeCoupling.registered_outgoing_dispatch cert.ancestry o
            x hx
      have hpoint : (cert.history.placement o).position=
          (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
              (.q6 column index)).1 := by
        rw [hpos,haq]
      have hedge := Tile.Construction.Labels.ForeignIntakeGeometry.foreign_edge cert.ancestry
          cert.materials o x hx c
        (.q6 column index) hne (Tile.Construction.Progress.CaseHeadNoClaim.mem_intakeRoles c _
            trivial) hpoint hO
      have hcEdge : Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver
          c.side=Tile.Construction.Intake.ProspectiveReceiver.edge sel bay := by
        exact Tile.Construction.Model.ServiceInstallLayout.incoming_destination _
      have hw := Tile.Construction.Intake.ProspectiveWordCoupling.registered_prospective_edge_wFin
          cert sel src d hreg
        bayD bay (hedge.trans hcEdge)
      have hkind := Tile.Construction.Labels.ForeignIntakeDisjoint.foreign_q6_final cert.ancestry
          cert.materials
        o x hx c column index hne hpoint hO
      have hcword : c.original.bits=Tile.Construction.Passes.Out.OutgoingEnvelope.wFin sel.root
          bay :=
        Tile.Construction.Intake.ProspectiveReceiver.context_original_bits sel bay futureGate
            futureHead futureVersion
      have hword := (Tile.Construction.Labels.ForeignIntakePrefix.tdn_word hO 11 false hkind).trans
          (hw.trans hcword.symm)
      have hframe := Tile.Construction.Labels.ForeignIntakePrefix.tdn_final_frame c hO hkind hedge
      have hn := (cert.ancestry.registration o).node_eq
      rw [hx] at hn
      have hxpos : x.position=(cert.history.placement o).position := congrArg Prod.fst hn
      exact False.elim (Tile.Construction.Labels.ForeignIntakePrefix.same_word_q6_miss c x column
          index hkind hword hframe
        (hxpos.trans hpoint))

/-- Ambient compatibility of the exact desired TAKE continuation for a
prospective receiver, in finite or omega lineage certificates. -/
theorem compatible (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y=none) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3) (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)=y)
    (futureGate futureHead : EntryRef) (futureVersion : Nat) (take : SelectStationRole)
    (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
      (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
          futureVersion) take) :
    Tile.Construction.Progress.FirstMissing.Compatible G.1
        (Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
      (hseed := hseed) (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate
          futureHead futureVersion) take) := by
  intro a ha
  exact Or.inl (prospective_vacant cert y hy e sel bay hface futureGate futureHead futureVersion
      take htake a ha)

end
end Tile.Construction.Intake.ProspectiveReceiverAmbient

open Tile.Construction.Intake.ProspectiveReceiverAmbient in
#print axioms occupied_census
open Tile.Construction.Intake.ProspectiveReceiverAmbient in
#print axioms deep_vacant

open Tile.Construction.Intake.ProspectiveReceiverAmbient in
#print axioms station_vacant
open Tile.Construction.Intake.ProspectiveReceiverAmbient in
#print axioms selection_sender_ne_seed

open Tile.Construction.Intake.ProspectiveReceiverAmbient in
#print axioms prospective_seed_vacant

open Tile.Construction.Intake.ProspectiveReceiverAmbient in
#print axioms desired_occupied_q6

open Tile.Construction.Intake.ProspectiveReceiverAmbient in
#print axioms compatible
