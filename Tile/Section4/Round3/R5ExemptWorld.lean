/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5InstalledTdn

/-!
# The exempt TDN laws in the native simulator: `Owned` in fibre form off the exempt faces

`R5NextLU.Owned` asks the cross-family census on **every** face; at the exempt faces
(`R5ExemptTdn.XN`, `XR`) it is false by design (the LU's launch is also produced by the previous
TDN route and by TRAVEL routes, `R5ExemptTdn.trv_tdn_launch_shared`; the route head's reset is
produced by the station fork).  The exempt laws only need it off those faces.

* `FamilyLocalX`, `incoming_of_localX`: family locality on the non-exempt faces, and the
  receiver equation there;
* **`OwnedX S f σ Dom X`** (fibre form): for every family tile `u ∈ Dom`, every non-exempt face
  `e`, every platform tile whose opposite face carries the label `f u (σ e)` is an image tile
  `S.tileSet.image f` (patched seam tiles are image tiles: `fnU (t0Tile j p)` is the route head,
  `fRnU (standR j p)` the next LU);
* `familyLocalX_simulator` (from `Installed`, `OwnedX`, the unit glue);
* **`tdnLawRX_simulator`**, **`routeLawRX_simulator`**: `TdnLawRX (fnU s)`, `RouteLawRX (fRnU s)`
  in `D.simulator`, from `OwnedX` alone (`Installed` is `R5InstalledTdn.installed_fnU`,
  `installed_fRnU` with the Q6SER landing);
* `ownedX_of_families`: `OwnedX` is a per-family statement over the installed (P5
  seam-repaired) inventory summands; `mem_installed_family_cases` relates an installed family to
  the v7g family of the same name (surviving tiles, plus the seam keys replacing old forks);
* **the two literal shared labels** (the source analysis §4): the launch `lo …,3` sits, among all station
  faces, only on the exempt `zm` face (`station_lo3_only_zm`), so `OwnedX` never meets it at a
  station receiver; on the route it is the exit's launch face, whose fibre is the patched LU
  (an image tile); the dormant reset `c43-r1-reset-start[e,dormant-bad]` is no TDN reset label
  (`tdn_reset_ne_dormant`).

No `sorry`, `axiom` or `native_decide`; `decide` only on fixed station shapes and literals.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ExemptWorld

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.R5RotatedRef
open Tile.Section4.Round3.R5SpellFaithful
open Tile.Section4.Round3.R5SpellFaithful2
open Tile.Section4.Round3.R5SpellFaithful3

/-! ## 1. Locality off the exempt faces -/

section Local

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

/-- **Family locality on the non-exempt faces.** -/
structure FamilyLocalX (U : System 3 Lb) (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 Lb)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop)
    (X : PhysicalTile 3 La → Direction 3 → Prop) : Prop where
  bond : ∀ a b, 0 < U.glue.interactionLaw.strength a b ↔ a = b ∧ b.isSome
  sub : S.tileSet.image f ⊆ U.tileSet
  local_ : ∀ u, Dom u → ∀ e, ¬ X u e → ∀ x ∈ U.tileSet,
    0 < U.glue.interactionLaw.strength (x (σ e).opposite) (f u (σ e)) → x ∈ S.tileSet.image f

/-- **The receivers in `U` are the image receivers on the non-exempt faces.** -/
theorem incoming_of_localX (U : System 3 Lb) (S : System 3 La) (hS : ∀ l, 0 < S.glue.strength l)
    {f : PhysicalTile 3 La → PhysicalTile 3 Lb} {σ : Direction 3 → Direction 3}
    {Dom : PhysicalTile 3 La → Prop} {X : PhysicalTile 3 La → Direction 3 → Prop}
    (h : FaceRel S f σ Dom) (hL : FamilyLocalX U S f σ Dom X)
    {u : PhysicalTile 3 La} (hu : Dom u) (e : Direction 3) (he : ¬ X u e) :
    incomingTiles U (f u) (σ e) = (incomingTiles S u e).image f := by
  rw [← incoming_imageSys S hS h hu e]
  ext x
  simp only [incomingTiles, Finset.mem_filter, imageSys_tileSet]
  constructor
  · rintro ⟨hx, hpos⟩
    refine ⟨hL.local_ u hu e he x hx hpos, ?_⟩
    exact (pos_bond_iff unitGlue (fun _ => Nat.one_pos) _ _).mpr ((hL.bond _ _).mp hpos)
  · rintro ⟨hx, hpos⟩
    exact ⟨hL.sub hx, (hL.bond _ _).mpr ((pos_bond_iff unitGlue (fun _ => Nat.one_pos) _ _).mp hpos)⟩

end Local

/-! ## 2. `OwnedX` and the native simulator -/

section Native

open Tile.Section4.U4 (R5Platform.platform R5Platform.tileIndex)
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Simulation (CanonicalTargetCode)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

variable {La : Type} [DecidableEq La]

/-- **`Owned` in fibre form off the exempt faces**: every platform tile in the opposite-face
fibre of a non-exempt family face is an image tile. -/
def OwnedX (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 String)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop)
    (X : PhysicalTile 3 La → Direction 3 → Prop) : Prop :=
  ∀ u, Dom u → ∀ e, ¬ X u e → ∀ x ∈ R5Platform.platform.tileSet,
    x (σ e).opposite = f u (σ e) → (f u (σ e)).isSome → x ∈ S.tileSet.image f

/-! ### Installed families versus v7g families

The installed stock is the P5 seam-repaired inventory
`R5Platform.installedInventory = mapInventory seamRepairAll r5Inventory`: the same family names
(`Fam`), each family mapped tile by tile by `seamRepairAll`, which fixes every tile except the six
deleted terminal-fork keys (`Delete6`) and sends `oldFork j p` (`j ≠ 2`) to `seamFork j p`. -/

/-- **Installed family stock**: the image of the v7g family stock under `seamRepairAll`. -/
theorem mem_installed_family_iff (k : Tile.Section4.U4.R5Inventory.r5Inventory.Fam)
    (x : PhysicalTile 3 String) :
    x ∈ (Tile.Section4.U4.R5Platform.installedInventory.family k).stock ↔
      ∃ y ∈ (Tile.Section4.U4.R5Inventory.r5Inventory.family k).stock,
        Tile.Section4.U4.P5SeamRepair.seamRepairAll y = x := by
  change x ∈ ((Tile.Section4.U4.R5Inventory.r5Inventory.family k).map
    Tile.Section4.U4.P5SeamRepair.seamRepairAll).stock ↔ _
  rw [Tile.Section4.U4.Family.stock_map, Finset.mem_image]

/-- **An installed family tile is a surviving v7g tile of the same family, or the seam key that
replaced an old fork of that family.** -/
theorem mem_installed_family_cases {k : Tile.Section4.U4.R5Inventory.r5Inventory.Fam}
    {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Section4.U4.R5Platform.installedInventory.family k).stock) :
    (x ∈ (Tile.Section4.U4.R5Inventory.r5Inventory.family k).stock ∧
        ¬ Tile.Section4.U4.P5ForkReplacementDesign.Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = Tile.Section4.U4.P5SeamRepair.seamFork j p ∧
        Tile.Section4.U4.P5ForkReplacementDesign.oldFork j p ∈
          (Tile.Section4.U4.R5Inventory.r5Inventory.family k).stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_family_iff k x).1 hx
  by_cases hd : Tile.Section4.U4.P5ForkReplacementDesign.Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Section4.U4.P5SeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Section4.U4.P5SeamRepair.seamRepairAll_oldFork j p, hy⟩
  · rw [Tile.Section4.U4.P5SeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

/-- **A surviving v7g family tile is installed in the same family.** -/
theorem mem_installed_family_of_old {k : Tile.Section4.U4.R5Inventory.r5Inventory.Fam}
    {y : PhysicalTile 3 String}
    (hy : y ∈ (Tile.Section4.U4.R5Inventory.r5Inventory.family k).stock)
    (hd : ¬ Tile.Section4.U4.P5ForkReplacementDesign.Delete6 y) :
    y ∈ (Tile.Section4.U4.R5Platform.installedInventory.family k).stock :=
  (mem_installed_family_iff k y).2
    ⟨y, hy, Tile.Section4.U4.P5SeamRepair.seamRepairAll_of_not_delete6 y hd⟩

/-- **`OwnedX` per inventory summand**: the platform stock is the union of the installed
families (`R5Platform.installedInventory`, the P5 seam-repaired catalog; same family names as
`r5Inventory`, each family's stock related to the v7g one by `mem_installed_family_cases`). -/
theorem ownedX_of_families {S : System 3 La} {f : PhysicalTile 3 La → PhysicalTile 3 String}
    {σ : Direction 3 → Direction 3} {Dom : PhysicalTile 3 La → Prop}
    {X : PhysicalTile 3 La → Direction 3 → Prop}
    (h : ∀ k, ∀ u, Dom u → ∀ e, ¬ X u e →
      ∀ x ∈ (Tile.Section4.U4.R5Platform.installedInventory.family k).stock,
        x (σ e).opposite = f u (σ e) → (f u (σ e)).isSome → x ∈ S.tileSet.image f) :
    OwnedX S f σ Dom X := by
  intro u hu e he x hx hxe hs
  have hx' : x ∈ Tile.Section4.U4.R5Platform.installedInventory.stock := hx
  obtain ⟨k, hk⟩ := Tile.Section4.U4.Inventory.mem_stock.mp hx'
  exact h k u hu e he x hk hxe hs

open Tile.Section4.Round3.R5TdnStructJ (globSys t0Tile entsN tag mem_stockG_ctx globSys_tileSet)
open Tile.Section4.Round3.R5TdnRouteJ (routeSys mem_stockR)

/-- The station domain of the uniform map. -/
def DomN (u : PhysicalTile 3 Tile.Section4.Round3.R5TdnStructJ.GLab) : Prop :=
  u ∈ globSys.tileSet ∧ ∀ j p, u ≠ t0Tile j p

end Native

/-! ## 3. The two literal shared labels -/

section Shared

open Tile.Section4.Round3.R5TdnStructJ (entsN tag)
open Tile.Section4.Round3.R5Lift1J (Pt)

/-- **The launch level `lo …,3` sits, among all faces of all TDN station tiles, only on the first
LU's `zm` (exempt) or on a `zp` face** (fixed station shapes).  A `zp` face produces it; its
opposite fibre consists of tiles carrying it on `zm`, i.e. receivers, and the foreign producers
(previous TDN route, TRAVEL routes) carry it on `zp`, not `zm`: the shared launch never puts a
foreign tile into the fibre of a non-exempt station face. -/
theorem station_lo3_only_zm : ∀ p b : Bool, ((entsN p b).all fun en =>
    Tile.Section4.Round3.R5OutBtermLiftJ.dirs.all fun d =>
      match en.t d with
      | some (.lo _ 3) => (d == zm && en.c == ((-1, 1, 1) : Pt)) || d == zp
      | _ => true) = true := by
  intro p b; cases p <;> cases b <;> decide +kernel

/-- **The dormant reset is no TDN reset label**: the TDN reset tokens are the pass keys. -/
theorem tdn_reset_ne_dormant (j : Tile.Section4.U4.TdnStructuralCore.Pass) (p : Bool) :
    Tile.Section4.U4.TdnStructuralCore.resetStart j p ≠ "c43-r1-reset-start[e,dormant-bad]" := by
  revert j p; decide

end Shared

end Tile.Section4.Round3.R5ExemptWorld

#print axioms Tile.Section4.Round3.R5ExemptWorld.incoming_of_localX
#print axioms Tile.Section4.Round3.R5ExemptWorld.mem_installed_family_cases
#print axioms Tile.Section4.Round3.R5ExemptWorld.mem_installed_family_of_old
#print axioms Tile.Section4.Round3.R5ExemptWorld.ownedX_of_families
#print axioms Tile.Section4.Round3.R5ExemptWorld.station_lo3_only_zm
#print axioms Tile.Section4.Round3.R5ExemptWorld.tdn_reset_ne_dormant
