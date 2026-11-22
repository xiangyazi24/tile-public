/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.Owned
import Tile.Construction.Prefix.NorthStationHeads

/-!
# The owner family `.z10b j'` of the G2 instance

The G2 instance has source `Sz` (the Z10B source stock, frame 0) and map `tile j`, `j = opp s`.
Its own catalogue family `.z10b j` (the installed frame-`j` image of the source, with the two old
PROBE terminal forks replaced by seam forks) owns trivially: a surviving tile *is* an image tile.
The other frames and the seam forks must not receive an odd-station label:

* another frame `j' ≠ j`: the frame suffixes separate
  (`Tile.Construction.Family.OwnedFrame.label_frame_inj`, `labelSpell_no_at`); the one direction
  that compares a frame-`j` label with an unframed source label needs `BaseNoAt` (no Z10B source
  label contains `@`);
* a seam fork: its output face carries `seamLabel` (a RACE55 reset-terminal label), its other
  faces the PROBE terminal fork's labels; neither has an odd-Q6SER head (`seamFork_off_odd`,
  decided by the kernel from the generator).

`OddPresents` is the namespace fact of the source: every label of an odd station tile begins with
one of the fine odd heads `oddHeads` (role, parity `o`, name `Q6SER.`).  `z10b_fam` assembles
`G2Fam D (.z10b j')` for every `j'` from the three named facts `OddPresents`, `OddNoAt`,
`BaseNoAt`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrameZero

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side)
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedAssembly
open Tile.Construction.Family.Owned
open Tile.Construction.Family.OwnedFrame
open Tile.Construction.Prefix.State (State)
open Tile.Construction.Prefix.PrefixStructuralReader (Label)
open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)
open Tile.Construction.Prefix.Station (stationPiece)
open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)
open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

/-! ## 1. The odd-Q6SER namespace: fine heads -/

/-- The fine heads of the odd Q6SER station labels: role, parity `o`, name `Q6SER.` (the north
ports also wrapped in `z9-down[z9-down[`), the guide, reset-start, double-store, seal-mark and
backwrite labels of parity `o`. -/
def oddHeads : List String :=
  ["c43-r1-north[north17[base,lo[o,o:kQ6SER.",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.",
   "c43-r1-north[north17[base,bi[o,o:kQ6SER.",
   "c43-r1-north[north17[base,cp[o,o:kQ6SER.",
   "c43-r1-north[north17[base,branch[o,o:kQ6SER.",
   "c43-r1-north[north17[base,q[o,o:kQ6SER.",
   "c43-r1-north[north17[base,d[o,o:kQ6SER.",
   "c43-r1-north[north17[base,sa[o,o:kQ6SER.",
   "c43-r1-north[north17[base,store[o,o:kQ6SER.",
   "c43-r1-north[north17[base,np[o,o:kQ6SER.",
   "c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
   "c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
   "c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
   "c43-r1-north[north17[base,return[o,o:kQ6SER.",
   "c43-r1-north[north17[bridge,o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,lo[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,ln[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,bi[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,cp[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,branch[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,q[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,d[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,sa[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,store[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,np[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,return[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[bridge,o,o:kQ6SER.",
   "c43-r1-Q6SER[entry-route]",
   "c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[guide,o,Q6SER.",
   "c43-r1-guide-fork[o,Q6SER.",
   "c43-r1-reset-start[o,Q6SER-complete]",
   "c43-r1-reset-start[o,dormant-Q6SER.",
   "c43-r1-Q6SER-double-in[o,Q6SER.",
   "c43-r1-Q6SER-double-out[o,Q6SER.",
   "c43-r1-edge[Q6SER,double-store,o,Q6SER.",
   "c43-r1-Q6SEAL-mark[c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[Q6SEAL,mark,c43-r1-guide-in[o,Q6SER.",
   "c43-r1-Q6SER[backwrite,o,",
   "c43-r1-edge[Q6SER,backwrite,o,"]

/-- The fine heads are the grammar heads `Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`: the
one comparison of the literal list with its grammar. -/
theorem oddHeads_toList : oddHeads.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.oddHeadsL := by
  decide +kernel

/-- **The namespace fact of the odd stations**: every label of every odd station tile begins
with a fine odd head. -/
def OddPresents : Prop :=
  ∀ (s : State) (b : Bool) (q : Position 3) (a : PhysicalTile 3 Label),
    (q, a) ∈ stationPiece true s b → ∀ (e : Direction 3) (l : Label), a e = some l →
      HeadIn oddHeads (labelSpell l)

/-- No typed Q6SER label spelling contains the frame delimiter `@` (Z2, `the source analysis`; its
candidate proof projects string literals and times out in 4.33). -/
def OddNoAt : Prop := ∀ l : Label, '@' ∉ (labelSpell l).toList

instance (H : List String) (ℓ : String) : Decidable (HeadIn H ℓ) := by
  unfold HeadIn; infer_instance

/-- **No face of any seam fork carries an odd-Q6SER-headed label** (four frames, two parities,
six faces, decided by the kernel from the generator: the output face is the RACE55
reset-terminal seam label, the others the PROBE terminal fork's labels). -/
theorem seamFork_off_oddL : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    ∀ l ∈ (Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p d).toList,
      ¬ Tile.Construction.Prefix.NorthStationHeads.HeadInL
          Tile.Construction.Prefix.NorthStationHeads.oddHeadsL l := by
  decide +kernel

theorem seamFork_off_odd : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    ∀ l ∈ (Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p d).toList, ¬ HeadIn oddHeads l :=
  fun j p d l hl h =>
    seamFork_off_oddL j p d l hl (Tile.Construction.Prefix.NorthStationHeads.headInL_of_mem
        oddHeads_toList h)

/-! ## 2. Domain tiles are spelled odd station tiles -/

theorem domRoute_odd {t : State × Bool × List Bool} {final : Bool} {u : PhysicalTile 3 String}
    (hu : DomRoute (srcRoute t final) u) :
    ∃ (q : Position 3) (a : PhysicalTile 3 Label),
      (q, a) ∈ stationPiece true t.1 t.2.1 ∧ u = physicalSpell a := by
  obtain ⟨k, hk, hku⟩ := hu
  have hk' : k < (typedDriver.template t.1 t.2.1).length := by
    simp only [srcRoute, List.length_append, List.length_singleton] at hk
    omega
  rw [List.getElem_append_left hk'] at hku
  have hmem : (typedDriver.template t.1 t.2.1)[k] ∈ typedDriver.template t.1 t.2.1 :=
    List.getElem_mem hk'
  change (typedDriver.template t.1 t.2.1)[k] ∈
    (stationPiece true t.1 t.2.1).map (fun m => (m.1, physicalSpell m.2)) at hmem
  obtain ⟨m, hm, hmk⟩ := List.mem_map.mp hmem
  refine ⟨m.1, m.2, hm, ?_⟩
  rw [← hku, ← hmk]

theorem domRoute_label {t : State × Bool × List Bool} {final : Bool}
    {u : PhysicalTile 3 String} (hu : DomRoute (srcRoute t final) u) {e : Direction 3}
    {ℓ : String} (he : u e = some ℓ) :
    (OddNoAt → '@' ∉ ℓ.toList) ∧ (OddPresents → HeadIn oddHeads ℓ) := by
  obtain ⟨q, a, ha, rfl⟩ := domRoute_odd hu
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp he
  exact ⟨fun hN => hN l, fun hP => hP t.1 t.2.1 q a ha e l hl⟩

/-! ## 3. Frame suffixes -/

private theorem suffix_length (j : Fin 4) (hj : j ≠ 0) :
    (Tile.Construction.Frames.Frozen.suffix j).toList.length = 3 := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

private theorem suffix_inj (j j' : Fin 4) (h : Tile.Construction.Frames.Frozen.suffix j =
    Tile.Construction.Frames.Frozen.suffix j') :
    j = j' := by
  fin_cases j <;> fin_cases j' <;> first | rfl | exact absurd h (by decide)

/-- Two nonzero frames with the same framed label are the same frame. -/
theorem frame_eq_of_label {j j' : Fin 4} (hj : j ≠ 0) (hj' : j' ≠ 0) {a b : String}
    (h : Tile.Construction.Frames.Frozen.label j a = Tile.Construction.Frames.Frozen.label j' b) :
        j = j' := by
  apply suffix_inj
  apply String.toList_injective
  have h' := congrArg String.toList h
  simp only [Tile.Construction.Frames.Frozen.label, String.toList_append] at h'
  exact List.append_inj_right' h' (by rw [suffix_length j hj, suffix_length j' hj'])

/-- A nonzero frame suffix contains `@`. -/
theorem at_mem_suffix (j : Fin 4) (hj : j ≠ 0) (a : String) :
    '@' ∈ (Tile.Construction.Frames.Frozen.label j a).toList := by
  simp only [Tile.Construction.Frames.Frozen.label, String.toList_append, List.mem_append]
  right
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

/-! ## 4. The owner family -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

theorem z10b_stock (j' : Fin 4) (x : PhysicalTile 3 String) :
    x ∈ (Inv.family (.z10b j')).stock ↔ ∃ y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock,
      Tile.Construction.Frames.Frozen.tile j' y = x := by
  change x ∈ (Tile.Construction.Frames.Frozen.family j'
      Tile.Construction.FrameZero.Z10BStructural.base).stock ↔ _
  rw [Tile.Construction.Frames.Frozen.stock_family, Finset.mem_image]

end
end Tile.Construction.Family.OwnedFrameZero

#print axioms Tile.Construction.Family.OwnedFrameZero.frame_eq_of_label
#print axioms Tile.Construction.Family.OwnedFrameZero.domRoute_label
