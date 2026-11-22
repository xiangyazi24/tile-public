/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Tower.StarTransfer
public import Tile.Construction.Race.ApexEdgeFibre
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Family.OriginEProbeData
import all Init.Prelude
import all Init.Data.Nat.Lemmas
import all Init.Data.Option.Basic
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Mathlib.Order.PropInstances
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Mathlib.Data.Finset.SDiff
import all Init.Control.Id
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Mathlib.Logic.Nonempty
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Finset.Lattice.Fold
import all Mathlib.Order.Lattice.Nat
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Multiset.Fold
import all Mathlib.Data.Finset.Union
import all Mathlib.Order.BoundedOrder.Basic
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Data.Fintype.EquivFin
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.List.Sublist
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Order.Defs.Prop
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Init.Data.List.Perm
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Data.Finset.Fold
import all Mathlib.Data.Finset.Attach
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Set.Basic
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Init.Data.List.BasicAux
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Order.Notation
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Order.Nat
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# RACE55 outgoing labels: framed tiles, the face law and the U* → U0 fibre transfer

The installed RACE55 family of outer frame `j` is `Tile.Construction.Frames.Frozen.family j
stringFamily` (`Tile.Construction.Family.FamNativeCentre.race55_stock_eq`, all four frames including
`0`).  For a side `s`, a role `r` and a source direction `d`:

* `raceTile j s r = Tile.Construction.Frames.Frozen.tile j (stringFamily.gen (s, r))`;
* `theta j s d = rot j (rot s d)`, the physical face;
* `raceLabel j s b = Tile.Construction.Frames.Frozen.label j (spell (s, b))`, the physical label;
* `raceTile_theta`: the face law `raceTile j s r (theta j s d) = (nativeTile r d).map (raceLabel j
  s)`.

The six RACE55 **outgoing** base labels (`IsOut`: bridge edges, the centre port, the claim
climb, the RET_START edges, the A entry and the AIN edge) have a literal head `OutHead`
(`'c'` first, character 7 one of `e`, `R`, `w`, or `r` followed by `t` at 9).  Every face label
of a fresh deposit tile (`N`) and of a seam fork key has a `ForeignHead` (`'!'` first, or
character 7 `g` or `n`, or `r` followed by `s` at 9: the `c43-r1-reset-…` spellings).  Hence
(`star_fibre_subset_U0`) the U* fibre of an outgoing RACE55 label lies in the U0 fibre on every
face: U* = ((U0 \ D6) ∪ S6 \ E) ∪ N, and neither `N` nor the six seam forks carry it.

Only literal heads are decided; no stock, codebook or table is enumerated.  The seam fork
check is one kernel evaluation over the eight literal fork keys (48 faces).
-/

set_option autoImplicit false

namespace Tile.Construction.Race.Labels

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Race.Race55Source (Role BaseLabel nativeTile)
open Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositRepairInternal
open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] E N starInventory

/-! ## 1. Framed RACE55 tiles and labels -/

/-- The physical face of source direction `d`, side `s`, outer frame `j`. -/
def theta (j s : Fin 4) (d : Direction 3) : Direction 3 :=
  Race55Source.rot j (Race55Source.rot s d)

/-- The physical label of base label `b`, side `s`, outer frame `j`. -/
def raceLabel (j s : Fin 4) (b : BaseLabel) : String :=
  Tile.Construction.Frames.Frozen.label j (Race55Source.spell (s, b))

/-- The installed RACE55 tile of role `r`, side `s`, outer frame `j`. -/
def raceTile (j s : Fin 4) (r : Role) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile j (Race55Source.stringFamily.gen (s, r))

/-- **The face law.** -/
theorem raceTile_theta (j s : Fin 4) (r : Role) (d : Direction 3) :
    raceTile j s r (theta j s d) = (nativeTile r d).map (raceLabel j s) := by
  unfold raceTile theta raceLabel
  rw [Tile.Construction.Frames.Frozen.tile_apply,
      Tile.Construction.Family.FamNativeCentre.stringFamily_face]
  simp only [Race55Source.rot, Equiv.symm_apply_apply, Option.map_map]
  rfl

theorem theta_opposite : ∀ (j s : Fin 4) (d : Direction 3),
    theta j s d.opposite = (theta j s d).opposite := by
  decide

theorem theta_injective (j s : Fin 4) : Function.Injective (theta j s) := by
  intro a b h
  unfold theta at h
  exact (Race55Source.rot s).injective ((Race55Source.rot j).injective h)

theorem theta_surjective (j s : Fin 4) (e : Direction 3) :
    theta j s ((Race55Source.rot s).symm ((Race55Source.rot j).symm e)) = e := by
  unfold theta
  simp only [Equiv.apply_symm_apply]

theorem theta_zp : ∀ j s : Fin 4, theta j s Race55Source.zp = Race55Source.zp := by
  decide

theorem raceLabel_eq (j s : Fin 4) (b : BaseLabel) :
    raceLabel j s b =
      Race55Source.baseSpell b ++ "#side" ++ toString s.val ++
          Tile.Construction.Frames.Frozen.suffix j :=
  Tile.Construction.Family.FamNativeCentre.race55_label_eq j (s, b)

theorem raceLabel_eq' (j s : Fin 4) (b : BaseLabel) :
    raceLabel j s b =
      Race55Source.baseSpell b ++ ("#side" ++ (toString s.val ++
          Tile.Construction.Frames.Frozen.suffix j)) := by
  rw [raceLabel_eq]
  simp only [String.append_assoc]

/-! ## 2. The outgoing base labels and their literal head -/

/-- The six outgoing RACE55 base-label classes. -/
def IsOut : BaseLabel → Prop
  | .apexEdge _ _ => True
  | .centre => True
  | .climb => True
  | .startEdge _ => True
  | .aEntry => True
  | .ainEdge0 => True
  | _ => False

/-- The literal head shared by every outgoing RACE55 spelling. -/
def OutHead (g : String) : Prop :=
  g.toList[0]? = some 'c' ∧
    (g.toList[7]? = some 'e' ∨ g.toList[7]? = some 'R' ∨ g.toList[7]? = some 'w' ∨
      (g.toList[7]? = some 'r' ∧ g.toList[9]? = some 't'))

/-- The literal head of every fresh-deposit and seam-fork face label. -/
def ForeignHead (g : String) : Prop :=
  g.toList[0]? = some '!' ∨ g.toList[7]? = some 'g' ∨ g.toList[7]? = some 'n' ∨
    (g.toList[7]? = some 'r' ∧ g.toList[9]? = some 's')

theorem OutHead.append {g : String} (h : OutHead g) (t : String) : OutHead (g ++ t) := by
  obtain ⟨h0, h7⟩ := h
  refine ⟨char_append _ _ 0 'c' h0, ?_⟩
  rcases h7 with h7 | h7 | h7 | ⟨h7, h9⟩
  · exact Or.inl (char_append _ _ 7 'e' h7)
  · exact Or.inr (Or.inl (char_append _ _ 7 'R' h7))
  · exact Or.inr (Or.inr (Or.inl (char_append _ _ 7 'w' h7)))
  · exact Or.inr (Or.inr (Or.inr ⟨char_append _ _ 7 'r' h7, char_append _ _ 9 't' h9⟩))

/-- An outgoing head is not a foreign head. -/
theorem OutHead.ne {g l : String} (hg : OutHead g) (hl : ForeignHead l) : l ≠ g := by
  rintro rfl
  obtain ⟨h0, h7⟩ := hg
  rcases hl with h | h | h | ⟨h, h9⟩
  · rw [h0] at h; exact absurd (Option.some.inj h) (by decide)
  · rcases h7 with h7 | h7 | h7 | ⟨h7, -⟩ <;> rw [h7] at h <;>
      exact absurd (Option.some.inj h) (by decide)
  · rcases h7 with h7 | h7 | h7 | ⟨h7, -⟩ <;> rw [h7] at h <;>
      exact absurd (Option.some.inj h) (by decide)
  · rcases h7 with h7 | h7 | h7 | ⟨-, h7⟩
    · rw [h7] at h; exact absurd (Option.some.inj h) (by decide)
    · rw [h7] at h; exact absurd (Option.some.inj h) (by decide)
    · rw [h7] at h; exact absurd (Option.some.inj h) (by decide)
    · rw [h7] at h9; exact absurd (Option.some.inj h9) (by decide)

theorem outHead_lit {P rest : String} (hP : OutHead P) : OutHead (P ++ rest) :=
  hP.append rest

theorem baseSpell_startEdge (k : Fin 91) :
    Race55Source.baseSpell (.startEdge k) =
      "c43-r1-ret[('start',)," ++ (toString k.val ++ "]") := by
  simp only [Race55Source.baseSpell, Tile.Construction.Labels.SourceSpell.chain,
      Tile.Construction.Family.FamNativeCentre.rlab_eq,
    String.intercalate_cons_cons, String.intercalate_singleton,
        Tile.Construction.Labels.SourceSpell.ChainFamily.tupleText]
  simp only [String.append_assoc]
  rfl

theorem baseSpell_centre : Race55Source.baseSpell .centre = "c43-r1-R5-centre-port[]" := by
  decide

theorem baseSpell_climb : Race55Source.baseSpell .climb = "c43-r1-win-climb[in]" := (rfl)

theorem baseSpell_aEntry : Race55Source.baseSpell .aEntry = "c43-r1-ret[A,entry]" := by
  decide

theorem baseSpell_ainEdge0 : Race55Source.baseSpell .ainEdge0 = "c43-r1-ret[('Ain',),0]" := (rfl)

/-- **Every outgoing base spelling has the outgoing head.** -/
theorem outHead_baseSpell (b : BaseLabel) (hb : IsOut b) :
    OutHead (Race55Source.baseSpell b) := by
  cases b with
  | apexEdge p k =>
    rw [Tile.Construction.Family.FamNativeCentre.baseSpell_apexEdge]
    exact outHead_lit (by unfold OutHead Tile.Construction.Family.FamNativeCentre.edgeStem; decide)
  | centre => rw [baseSpell_centre]; unfold OutHead; decide
  | climb => rw [baseSpell_climb]; unfold OutHead; decide
  | startEdge k =>
    rw [baseSpell_startEdge]
    exact outHead_lit (by unfold OutHead; decide)
  | aEntry => rw [baseSpell_aEntry]; unfold OutHead; decide
  | ainEdge0 => rw [baseSpell_ainEdge0]; unfold OutHead; decide
  | guideFork p => exact absurd hb (by simp [IsOut])
  | resetTerminal p => exact absurd hb (by simp [IsOut])
  | launchNorth p => exact absurd hb (by simp [IsOut])

theorem outHead_raceLabel (j s : Fin 4) (b : BaseLabel) (hb : IsOut b) :
    OutHead (raceLabel j s b) := by
  rw [raceLabel_eq']
  exact (outHead_baseSpell b hb).append _

/-! ## 3. Fresh deposit tiles carry only foreign heads -/

theorem resetStart_chars (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (t : Tile.Construction.Passes.Delay.Core.ResetToken) :
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[7]? = some 'r' ∧
      (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[9]? =
          some 's' := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
  simp only [String.append_assoc]
  exact ⟨char_append _ _ 7 'r' (by decide), char_append _ _ 9 's' (by decide)⟩

theorem tailFork_chars (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Delay.Control.DKey) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[7]? = some 'r' ∧
      (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[9]? =
          some 's' := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
      Tile.Construction.Passes.Delay.Spelling.routePortSpell
  simp only [String.append_assoc]
  exact ⟨char_append _ _ 7 'r' (by decide), char_append _ _ 9 's' (by decide)⟩

theorem foreign_render (s : String) (t : Fin 4) (h : ForeignHead s) :
    ForeignHead (Tile.Construction.Family.F0DelayTagged.render (s, t)) := by
  have hc : ∀ n c, s.toList[n]? = some c →
      (Tile.Construction.Family.F0DelayTagged.render (s, t)).toList[n]? = some c :=
    fun n c hn => Tile.Construction.Tower.StarTransfer.render_char s t n c hn
  rcases h with h | h | h | ⟨h, h9⟩
  · exact Or.inl (hc 0 '!' h)
  · exact Or.inr (Or.inl (hc 7 'g' h))
  · exact Or.inr (Or.inr (Or.inl (hc 7 'n' h)))
  · exact Or.inr (Or.inr (Or.inr ⟨hc 7 'r' h, hc 9 's' h9⟩))

theorem final_boundary_foreign (a : Params) (j : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d, l)) :
    ForeignHead (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  obtain ⟨ph, b, f, z, hk⟩ := key_deposit a
  rw [hk] at hf
  cases z
  · simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal, Option.some.injEq,
      Prod.mk.injEq] at hf
    obtain ⟨-, rfl⟩ := hf
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Family.FrameAction.standard_rotLabel,
          Tile.Construction.Family.FrameAction.tagAdd,
          Tile.Construction.Passes.Delay.Spelling.spell]
    exact foreign_render _ _ (Or.inr (Or.inr (Or.inr (tailFork_chars _ _ _))))
  · simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal, Option.some.injEq,
      Prod.mk.injEq] at hf
    obtain ⟨-, rfl⟩ := hf
    rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    exact foreign_render _ _
        (Or.inr (Or.inr (Or.inl (Tile.Construction.Tower.StarTransfer.gateBase_char _ _))))

/-- **Every face label of a fresh deposit tile has a foreign head.** -/
theorem N_foreign (u : PhysicalTile 3 String) (hu : u ∈ N) (e : Direction 3) (g : String)
    (h : u e = some g) : ForeignHead g := by
  obtain ⟨a, j, i, rfl⟩ := (mem_N_iff u).mp hu
  rcases newTile_boundary_or_fresh a j i e g h with ⟨-, -, rfl⟩ | ⟨n, rfl⟩ | ⟨d, l, hf, -, rfl⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset]
    exact foreign_render _ _ (Or.inr (Or.inr (Or.inr (resetStart_chars _ _ _))))
  · exact Or.inl (freshRendered_first _ _)
  · exact final_boundary_foreign a j d l hf

/-! ## 4. The six seam fork keys carry only foreign heads -/

/-- One kernel evaluation over the eight literal seam fork keys (48 faces). -/
theorem seamFork_foreign : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    ∀ l ∈ (Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p d).toList,
      l.toList[7]? = some 'g' ∨ l.toList[7]? = some 'n' ∨
        (l.toList[7]? = some 'r' ∧ l.toList[9]? = some 's') := by
  decide +kernel

/-! ## 5. The transfer -/

/-- **The U* fibre of an outgoing RACE55 label lies in its U0 fibre, on every face.** -/
theorem star_fibre_subset_U0 (e : Direction 3) (g : String) (hg : OutHead g) :
    starInventory.fibre e (some g) ⊆ Tile.Construction.Labels.Inventory.r5Inventory.fibre e
        (some g) := by
  intro t ht
  have hseam := Tile.Construction.Tower.StarTransfer.star_fibre_subset_seam e g
    (fun u hu he => OutHead.ne hg (N_foreign u hu e g he) rfl) ht
  obtain ⟨hs, hface⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp hseam
  rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff t).mp hs with
      ⟨h0, -⟩ | ⟨j, p, -, rfl⟩
  · exact Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨h0, hface⟩
  · exfalso
    have hl := seamFork_foreign j p e g (by rw [hface]; simp)
    rcases hl with h | h | h
    · exact OutHead.ne hg (Or.inr (Or.inl h)) rfl
    · exact OutHead.ne hg (Or.inr (Or.inr (Or.inl h))) rfl
    · exact OutHead.ne hg (Or.inr (Or.inr (Or.inr h))) rfl

/-- The same for a RACE55 outgoing label. -/
theorem star_fibre_subset_U0_race (e : Direction 3) (j s : Fin 4) (b : BaseLabel)
    (hb : IsOut b) :
    starInventory.fibre e (some (raceLabel j s b)) ⊆
      Tile.Construction.Labels.Inventory.r5Inventory.fibre e (some (raceLabel j s b)) :=
  star_fibre_subset_U0 e _ (outHead_raceLabel j s b hb)

end Tile.Construction.Race.Labels

#print axioms Tile.Construction.Race.Labels.raceTile_theta
#print axioms Tile.Construction.Race.Labels.theta_opposite
#print axioms Tile.Construction.Race.Labels.outHead_raceLabel
#print axioms Tile.Construction.Race.Labels.N_foreign
#print axioms Tile.Construction.Race.Labels.seamFork_foreign
#print axioms Tile.Construction.Race.Labels.star_fibre_subset_U0
#print axioms Tile.Construction.Race.Labels.star_fibre_subset_U0_race
