/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.Ancestry
import Tile.Construction.Select.Input

/-! A SELECT station already registered below a tower's height reads a
native-width encoded row. The ancestry is that of the genuine finite prefix;
no ancestry on the full history or additional tower field is assumed. -/
set_option autoImplicit false
namespace Tile.Construction.Tower.SelectInput
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.Ancestry
noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The original registered SELECT source below the tower height encodes a
row. Its receiver's original encoding comes from the existing chain facts;
Q6 normalization transfers it to the unchanged SELECT word. -/
theorem select_station_encodes (raw : RawSkeleton history) (n : Nat) (T : Tower raw n)
    (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (role : SelectStationRole) (choice : Option EntryRef)
    (hs : (T.1 p hp).source = .selectStation role choice) :
    ∃ (a : Nat) (s : Fin 4), Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1 role.word.bits a s := by
  have hreg : ((ancT raw n T).registration ((K raw n).occ p hp)).source =
      .selectStation role choice := by
    rw [ancT_source,reg_congr raw n T ((K raw n).src_occ hp) _ hp]
    exact hs
  obtain ⟨src,context,index,-,hsrc,htransfer⟩ :=
    Tile.Construction.Select.Input.select_station_encodes (ancT raw n T) hreg
  obtain ⟨dig,cb,probe,a,s,ha,hbits,hfr,hwidth,-,-⟩ :=
    Tile.Construction.Labels.SenderOutputs.srcEnc_of_receiver
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)
      (ancT raw n T) src context (.cd index) hsrc
  refine ⟨a,s,htransfer _ a s ?_⟩
  exact ⟨ha,dig,cb,probe,hfr,hwidth,hbits⟩

end
#check @select_station_encodes
#print axioms select_station_encodes
end Tile.Construction.Tower.SelectInput
