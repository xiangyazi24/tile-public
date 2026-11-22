/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.ProspectiveWordCoupling
import Tile.Construction.Labels.ForeignIntakeCoupling
import Tile.Construction.Select.Output

set_option autoImplicit false

namespace Tile.Construction.Dispatch.OriginalDispatchProgram

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State}
  {alpha : (code.system hcode).State}

/-- The existing authenticated SELECT and receiver-claim ancestry fixes the
actual original physical dispatch program at the prospective sender. -/
theorem registered_prospective_original_program
    (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (src : cert.history.NonseedOccurrence)
    (d : Dispatch.Occurrence)
    (hreg : (cert.ancestry.registration src).source = .dispatch d)
    (howner : d.source.root.word.sender = sel.root.word.sender) :
    d.source.root.word.bits = sel.root.word.bits ∧
    d.source.root.side = sel.root.side ∧
    d.source.root.parity = sel.root.parity ∧
    d.source.root.frame = sel.root.frame := by
  let ρ : Dispatch.Root := d.source.root

  -- The *registered* root retains a real selected station, last return,
  -- same-word binding, and full root-output equality.
  have hbind :
      SelectedRootBinding cert.ancestry.registration src ρ :=
    cert.ancestry.selected_root src d hreg
  obtain ⟨chosenOcc, terminalOcc, aRole, aFinal, lastChoice,
      hselected, hselectedEarlier, hterminalEarlier,
      hselectReg, hreturnReg, htakeA,
      hroleFinal, htakePrefixA, houtputA, hextra, hlast,
      hroleSender, hroleSide, hrest⟩ := hbind
  rcases hrest with
    ⟨hroleParity, hroleFrame, hfinalSide, hfinalParity, hfinalFrame⟩

  -- The registered SELECT role and the observed prospective TAKE each
  -- descend from an actual C'/D' and a registered claim in this history.
  obtain ⟨cdA, ctxA, idxA, hancA, hcdA, hwordA, hsideA,
      hoddA, hframeA⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry
      chosenOcc aRole (some ρ.selected) hselectReg
  obtain ⟨claimA, hclaimAncA, hclaimA⟩ :=
    Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry
      cdA ctxA (.cd idxA) hcdA trivial

  obtain ⟨cdP, ctxP, idxP, hancP, hcdP, hwordP, hsideP,
      hoddP, hframeP⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry
      sel.take sel.role sel.choice sel.take_reg
  obtain ⟨claimP, hclaimAncP, hclaimP⟩ :=
    Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry
      cdP ctxP (.cd idxP) hcdP trivial

  have hsenderA : ctxA.receiver = ρ.word.sender := by
    calc
      ctxA.receiver = ctxA.selectWord.sender := rfl
      _ = aRole.word.sender :=
        (congrArg WordVersion.sender hwordA).symm
      _ = ρ.word.sender := hroleSender

  have hsenderP : ctxP.receiver = sel.root.word.sender := by
    calc
      ctxP.receiver = ctxP.selectWord.sender := rfl
      _ = sel.role.word.sender :=
        (congrArg WordVersion.sender hwordP).symm
      _ = sel.context.receiver := by
        rw [sel.word_eq]
        rfl
      _ = x := sel.receiver_eq
      _ = sel.root.word.sender := sel.root_sender.symm

  have hctx : ctxA = ctxP :=
    Tile.Construction.Intake.ProspectiveWordCoupling.claim_context_unique_any
      cert.ancestry hclaimA hclaimP
      (hsenderA.trans (howner.trans hsenderP.symm))

  -- The original input, before SELECT writes any marks, is now fixed.
  have hactualInputWord : aFinal.word = sel.role.word := by
    calc
      aFinal.word = aRole.word := hroleFinal.symm
      _ = ctxA.selectWord := hwordA
      _ = ctxP.selectWord :=
        congrArg ReceiverContext.selectWord hctx
      _ = sel.role.word := hwordP.symm
  have hactualInput :
      aFinal.word.bits =
        Tile.Construction.Select.Payload.rowWord code hcode sel.dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
          sel.p sel.s := by
    rw [hactualInputWord]
    exact sel.input

  have hactualEven : aFinal.odd = false := by
    calc
      aFinal.odd = ρ.parity := hfinalParity
      _ = aRole.odd := hroleParity.symm
      _ = false := hoddA

  -- Physical frame/side/parity are those of the unique receiver context.
  have hside : ρ.side = sel.root.side := by
    calc
      ρ.side = aRole.side := hroleSide.symm
      _ = ctxA.selectSide := hsideA
      _ = ctxP.selectSide :=
        congrArg ReceiverContext.selectSide hctx
      _ = sel.role.side := hsideP.symm
      _ = sel.root.side := sel.root_side.symm

  have hparity : ρ.parity = sel.root.parity := by
    calc
      ρ.parity = aRole.odd := hroleParity.symm
      _ = false := hoddA
      _ = sel.role.odd := sel.even.symm
      _ = sel.root.parity := sel.root_parity.symm

  have hframe : ρ.frame = sel.root.frame := by
    calc
      ρ.frame = aRole.frame := hroleFrame.symm
      _ = ctxA.selectFrame hcode hseed := hframeA
      _ = ctxP.selectFrame hcode hseed :=
        congrArg (fun c : ReceiverContext code =>
          c.selectFrame hcode hseed) hctx
      _ = sel.role.frame := hframeP.symm
      _ = sel.root.frame := sel.root_frame.symm

  -- Existing source-side decoded-value theorem for the prospective TAKE.
  obtain ⟨hpP, hdecP⟩ :=
    Tile.Construction.Intake.ProspectiveWordCoupling.prospective_chosen_decoded cert sel

  -- Existing sender invariant at this *same actual* registered occurrence.
  have hinv :=
    Tile.Construction.Transport.SenderPrime.inv_all
      (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)
      cert.ancestry src
  rw [hreg] at hinv
  change Tile.Construction.Transport.SenderPrime.DispatchInv cert.raw src ρ at hinv
  obtain ⟨hanchoredA, hcanonicalA, a, ha, hchosenNumber,
      b, hb, w, hbacked⟩ := hinv
  have hdecA := w.represented_eq
  rw [cert.decode_eq, hb, howner, sel.root_sender] at hdecA
  have hrecEq :
      Tile.Construction.Select.CarriedWordSelection.recTile code a ha =
        Tile.Construction.Select.CarriedWordSelection.recTile code
          (sel.root.chosen.val + 1) hpP :=
    Option.some.inj (hdecA.symm.trans hdecP)
  have hrecord :
      a = sel.root.chosen.val + 1 :=
    Tile.Construction.Labels.ForeignIntakeCoupling.recTile_injective
      (hcode := hcode) a (sel.root.chosen.val + 1)
      ha hpP hrecEq
  have hchosen :
      ρ.chosen.val = sel.root.chosen.val := by
    omega

  -- The root-content/output consumer preserves the ORIGINAL codeContent
  -- (including the digits, seed counters and probe) and the chosen mark.
  -- No final wFin or spent word appears anywhere in these expressions.
  let full (j : Nat) : List Bool :=
    true :: Tile.Construction.Select.SiteIndex.bits
      (Tile.Construction.Passes.Out.CarriedWord.render
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode sel.dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
        (Tile.Construction.Passes.Out.CarriedWord.stage (sel.p, sel.s) j code.tiles.length 0))

  have hfullA : aFinal.exit.output = full ρ.chosen.val :=
    (Tile.Construction.Select.Output.rootContent_of_output
      code hcode ρ aFinal.exit hactualEven
      sel.dig sel.p sel.s sel.hp hactualInput houtputA).2.2

  have hfullP : sel.exit.output = full sel.root.chosen.val :=
    (Tile.Construction.Select.Output.rootContent_of_output
      code hcode sel.root sel.exit sel.even
      sel.dig sel.p sel.s sel.hp sel.input sel.root_word).2.2

  have hbits : ρ.word.bits = sel.root.word.bits := by
    calc
      ρ.word.bits = aFinal.exit.output := houtputA
      _ = full ρ.chosen.val := hfullA
      _ = full sel.root.chosen.val := congrArg full hchosen
      _ = sel.exit.output := hfullP.symm
      _ = sel.root.word.bits := sel.root_word.symm

  exact ⟨hbits, hside, hparity, hframe⟩

end
end Tile.Construction.Dispatch.OriginalDispatchProgram

#check @Tile.Construction.Dispatch.OriginalDispatchProgram.registered_prospective_original_program
#print axioms
    Tile.Construction.Dispatch.OriginalDispatchProgram.registered_prospective_original_program
