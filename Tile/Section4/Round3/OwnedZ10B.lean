/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedG2

/-!
# The owner family `.z10b j'` of the G2 instance

The G2 instance has source `Sz` (the Z10B source stock, frame 0) and map `tile j`, `j = opp s`.
Its own catalogue family `.z10b j` (the installed frame-`j` image of the source, with the two old
PROBE terminal forks replaced by seam forks) owns trivially: a surviving tile *is* an image tile.
The other frames and the seam forks must not receive an odd-station label:

* another frame `j' ≠ j`: the frame suffixes separate (`OwnedFrame.label_frame_inj`,
  `labelSpell_no_at`); the one direction that compares a frame-`j` label with an unframed source
  label needs `BaseNoAt` (no Z10B source label contains `@`);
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

namespace Tile.Section4.Round3.OwnedZ10B

attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side)
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedAssembly
open Tile.Section4.Round3.OwnedG2
open Tile.Section4.Round3.OwnedFrame
open Tile.Section4.Round3.Q6StructuralState (State)
open Tile.Section4.Round3.Q6StructuralReader (Label)
open Tile.Section4.Round3.Q6StructuralSpelling (labelSpell physicalSpell)
open Tile.Section4.Round3.Q6StructuralStation (stationPiece)
open Tile.Section4.Round3.G2TypedDriver (typedDriver)
open Tile.Section4.Round3.R5ServiceInstallLayout (opp)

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

/-- **The namespace fact of the odd stations**: every label of every odd station tile begins
with a fine odd head. -/
def OddPresents : Prop :=
  ∀ (s : State) (b : Bool) (q : Position 3) (a : PhysicalTile 3 Label),
    (q, a) ∈ stationPiece true s b → ∀ (e : Direction 3) (l : Label), a e = some l →
      HeadIn oddHeads (labelSpell l)

/-- No typed Q6SER label spelling contains the frame delimiter `@` (Z2, `the source analysis`; its candidate
proof projects string literals and times out in 4.33). -/
def OddNoAt : Prop := ∀ l : Label, '@' ∉ (labelSpell l).toList

/-- No label of the Z10B source stock contains the frame delimiter `@`. -/
def BaseNoAt : Prop :=
  ∀ y ∈ Z10BStructural.base.stock, ∀ (d : Direction 3) (ℓ : String), y d = some ℓ →
    '@' ∉ ℓ.toList

instance (H : List String) (ℓ : String) : Decidable (HeadIn H ℓ) := by
  unfold HeadIn; infer_instance

/-- **No face of any seam fork carries an odd-Q6SER-headed label** (four frames, two parities,
six faces, decided by the kernel from the generator: the output face is the RACE55
reset-terminal seam label, the others the PROBE terminal fork's labels). -/
theorem seamFork_off_odd : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    ∀ l ∈ (P5SeamRepair.seamFork j p d).toList, ¬ HeadIn oddHeads l := by
  decide +kernel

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
    (FrozenFrames.suffix j).toList.length = 3 := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

private theorem suffix_inj (j j' : Fin 4) (h : FrozenFrames.suffix j = FrozenFrames.suffix j') :
    j = j' := by
  fin_cases j <;> fin_cases j' <;> first | rfl | exact absurd h (by decide)

/-- Two nonzero frames with the same framed label are the same frame. -/
theorem frame_eq_of_label {j j' : Fin 4} (hj : j ≠ 0) (hj' : j' ≠ 0) {a b : String}
    (h : FrozenFrames.label j a = FrozenFrames.label j' b) : j = j' := by
  apply suffix_inj
  apply String.toList_injective
  have h' := congrArg String.toList h
  simp only [FrozenFrames.label, String.toList_append] at h'
  exact List.append_inj_right' h' (by rw [suffix_length j hj, suffix_length j' hj'])

/-- A nonzero frame suffix contains `@`. -/
theorem at_mem_suffix (j : Fin 4) (hj : j ≠ 0) (a : String) :
    '@' ∈ (FrozenFrames.label j a).toList := by
  simp only [FrozenFrames.label, String.toList_append, List.mem_append]
  right
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

/-! ## 4. The owner family -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

theorem z10b_stock (j' : Fin 4) (x : PhysicalTile 3 String) :
    x ∈ (Inv.family (.z10b j')).stock ↔ ∃ y ∈ Z10BStructural.base.stock,
      FrozenFrames.tile j' y = x := by
  change x ∈ (FrozenFrames.family j' Z10BStructural.base).stock ↔ _
  rw [FrozenFrames.stock_family, Finset.mem_image]

/-- **The owner family of the G2 instance**, every frame, from the four named facts. -/
theorem z10b_fam (hP : OddPresents) (hN : OddNoAt) (hB : BaseNoAt) (j' : Fin 4) :
    G2Fam D (.z10b j') := by
  intro b s t final u hu e _he x hx hxe hs
  have hσ : σW D b s = ⇑(turnJ (opp s)) := funext (σW_eq D b s)
  rw [hσ, fW_eq] at hxe hs
  rw [fW_eq]
  rw [tile_face] at hxe hs
  obtain ⟨ℓ, hℓ, -⟩ := Option.map_eq_some_iff.mp (Option.isSome_iff_exists.mp hs).choose_spec
  rw [hℓ, Option.map_some] at hxe
  obtain ⟨hnoat', hhead⟩ := domRoute_label hu hℓ
  have hnoat := hnoat' hN
  rcases R5ExemptWorld.mem_installed_family_cases hx with ⟨hx', -⟩ | ⟨j'', p, -, rfl, -⟩
  · obtain ⟨y, hy, rfl⟩ := (z10b_stock j' x).mp hx'
    by_cases hjj : j' = opp s
    · subst hjj
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · exfalso
      rw [FrozenFrames.tile_apply] at hxe
      obtain ⟨ℓy, hℓy, hlab⟩ := Option.map_eq_some_iff.mp hxe
      have hyat := hB y hy _ ℓy hℓy
      by_cases h0 : opp s = 0
      · rw [h0, FrozenFrames.label_zero] at hlab
        have hj' : j' ≠ 0 := fun h => hjj (h.trans h0.symm)
        exact hnoat (hlab ▸ at_mem_suffix j' hj' ℓy)
      · by_cases h0' : j' = 0
        · rw [h0', FrozenFrames.label_zero] at hlab
          exact hyat (hlab ▸ at_mem_suffix (opp s) h0 ℓ)
        · exact hjj (frame_eq_of_label h0' h0 hlab)
  · exfalso
    have hin : HeadIn oddHeads (FrozenFrames.label (opp s) ℓ) :=
      (hhead hP).append _
    exact seamFork_off_odd j'' p _ _ (by rw [hxe]; exact Option.mem_toList.mpr rfl) hin

end
end Tile.Section4.Round3.OwnedZ10B

#print axioms Tile.Section4.Round3.OwnedZ10B.frame_eq_of_label
#print axioms Tile.Section4.Round3.OwnedZ10B.domRoute_label
#print axioms Tile.Section4.Round3.OwnedZ10B.z10b_fam
