/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5NativeSeedFieldsAllCode
public import Tile.Section4.Round3.R5SeedClosure
public import Tile.Section4.Round3.R5SeedPorts
public import Tile.Section4.Round3.R5A7SeedStatic
public import Tile.Section4.Round3.MacroSeedR5Valid
public import Tile.Section4.U4.R5Q6Lo3ResidualDRP
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Data.List.FinRange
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
import all Mathlib.Data.PNat.Notation
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Option.NAry
import all Mathlib.Data.Fintype.Pi
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Mathlib.Data.Nat.Bits
import all Init.WFExtrinsicFix
import all Init.Data.Int.DivMod.Basic
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Multiset.Sort
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Init.Data.Bool
import all Mathlib.Data.Nat.BinaryRec
import all Mathlib.Data.Multiset.Filter
import all Mathlib.Data.Finset.SDiff
import all Init.Tactics
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Data.Finset.Sort
import all Mathlib.Algebra.Ring.Defs
import all Init.Data.Ord.String
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Mathlib.Logic.Function.Iterate
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Finset.Pi
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Data.Fintype.Inv
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Init.Data.List.Sort.Basic
import all Init.SizeOf
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Algebra.Group.Hom.Defs
import all Init.Data.List.Sublist
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Mathlib.Data.Finset.Basic
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Logic.Basic
import all Init.Classical
import all Mathlib.Order.TypeTags
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Order.Fin.Basic
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Multiset.Basic
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Order.RelClasses
import all Mathlib.Data.Nat.Basic
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.Nat.Log2
import all Mathlib.Data.Finset.Attach
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Algebra.Star.Basic
import all Mathlib.Data.String.Basic
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Order.Notation
import all Mathlib.Data.Multiset.Pi
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Order.Lex
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Order.PiLex
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.ExistsUnique
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Order.WithBot
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# `SeedRooted` for the native all-code seed data (BOARD P13/P15, I2)

Target: the `R5Residuals` field `seed_rooted` for
`R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder`, for every
valid code with a one-entry seed, every scale predecessor and every decoder list.

## What is discharged from source (every valid singleton code, `n`, scale, decoder)

* **Item 0, `X` and `K`.**  `X = seedClosure = SEED(v7g) ∪ DRP(all frames)`;
  `K = presenter S X`, the non-`X` types whose `−z` label is the `+z` label of an `X`
  type (defined from the stock, so it cannot miss a presenter).
* **Item 1, classifier in `X`.**  The native `seedOf` is `sourceSeedOf`, which names
  only `sourceCentre` (`seedOf_native_some`), a SEED constructor
  (`seedOf_native_in_closure`).  Temperature one is definitional.
* **Item 3, `SeedPortsClosed`.**  `native_exposedOnlyPorts`: in the emitted seed
  (`native_seed_eq`: `simulator.seed = fullM.raw`) every nonblank face at a seed-vacant
  cell is a residue gate's `+z` face with label `runtimeLabel (portCode, k)`
  (`centre_closed`, `lane_closed`, `res_closed`, assembled in `fullM_exposed`; the residue
  half is transported from the committed `SeedColumnsTdn.templates_exposed` through
  `headFix`, with no new table check).  `xNoPortBelow`: SEED `−z` labels are
  `SEED:zm/zp`, DRP `−z` labels are private (namespace byte ≠ `n`), the port label has
  byte `n`.
* **Item 4, `SeedOnGate`**, follows from the exposure (`seedOnGate_of_exposed`).
* **Item 2, `X` half.**  Off `+z`, SEED types carry only `SEED:d` (`seed_side`) and DRP
  types only `c43-r1-DRP:` labels (`drp_side`), so `XEntryOnlyUp` reduces to the
  stock-free census `ForeignLabelCensus` (`xBondsOnlyUp_of_census`,
  `xEntryOnlyUp_presenter`).
* **`K` contains the TDN₁₂ first `R1_LU`** (`tdn12_reader_presenter`): the v7g root
  `FamilySeedV7g.oddRoot 1` presents `lo[e,e:kTDN.12,3]@F1` on `+z` and the installed F₁
  reader receives it on `−z`.  The v6 census choice `K = Q6SER first LU` therefore makes
  `XEntryOnlyUp` false on the installed platform.

## Open premises of `seedRooted_native`

* **Item 2 residue, `ForeignLabelCensus`**: for every installed constructor family other
  than SEED and DRP (19 constructors, all frames and sides), no generator face carries a
  `SEED:d` bond or a `c43-r1-DRP:`-prefixed label.  A source-grammar fact per family; it
  needs namespace lemmas for each family's label spelling (several families spell
  through generated dictionaries or `String.replace`), none of which exists yet for these
  two namespaces.
* **Item 5, `LaunchOnGate S (presenter S X)`**, runtime (BOARD I2).  It is not a stock
  consequence: a presenter (Q6SER or TDN₁₂ first LU) also bonds on its `+x` face
  (`ln[…,0]`) to its chain successor, so in a legal state with the successor present and
  the cell below vacant it is enabled over a vacant cell.  Excluding that in producible
  states is the dispatch / gate-transaction invariant of the service model.

No `sorry`, `axiom` or `native_decide`; no enumeration of stock or generated tables.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SeedRootedNative

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open Tile.Section4.Round3.R5SeedRooted (SeedOnGate LaunchOnGate)
open Tile.Section4.Round3.R5SeedClosure (XEntryOnlyUp SeedPortsClosed)

/-- **The seed-family closure `X`**: the installed SEED family (diagnostic DRP-launch
seed plus the four v7g TDN₁₂ roots) together with the DRP family in every frame. -/
def seedClosure (u : TileType 3 (GluePort String)) : Prop :=
  u ∈ FamilySeedV7g.seedFamily.stock ∨
    ∃ j : Fin 4, u ∈ (R5Inventory.r5Inventory.family (.drp j)).stock

/-- The source SEED centre (`FamilySeed.centre 15`, normalized) is a constructor of the
installed SEED family; one explicit generator index, no stock enumeration. -/
theorem sourceCentre_mem_seedFamily :
    R5CommonSeedSourceDecoder.sourceCentre ∈ FamilySeedV7g.seedFamily.stock := by
  rw [← R5CommonSeedSourceDecoder.seedCTile_runtimeLabel_eq_sourceCentre]
  exact R5A7SeedStatic.seedCTile_mem_seedFamily _ rfl

/-- **The native seed table names exactly one tile type**: a type classified by the
native layout's `seedOf` is the source SEED centre. -/
theorem seedOf_native_some (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))
    (τ : TileType 3 (GluePort String)) (t : TileType 2 (GluePort code.Label))
    (hs : (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred
      decoder).layout.seedOf τ = some t) :
    τ = R5CommonSeedSourceDecoder.sourceCentre := by
  change R5CommonSeedSourceDecoder.sourceSeedOf code hseed τ = some t at hs
  unfold R5CommonSeedSourceDecoder.sourceSeedOf at hs
  split_ifs at hs with h
  exact h

/-- **Classifier in `X`** for the native data: every seed-classified type lies in
`seedClosure`. -/
theorem seedOf_native_in_closure (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))
    (τ : TileType 3 (GluePort String)) (t : TileType 2 (GluePort code.Label))
    (hs : (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred
      decoder).layout.seedOf τ = some t) :
    seedClosure τ := by
  rw [seedOf_native_some code hcode hseed scalePred decoder τ t hs]
  exact Or.inl sourceCentre_mem_seedFamily

/-! ## The gate-presenter class `K` and the bond-side form of `XEntryOnlyUp` -/

section Presenter

variable {SL : Type} [DecidableEq SL]

/-- **The gate presenters of `X`** (BOARD item 0, `K`): non-`X` types of the tile set
whose `−z` face carries a label that some `X` type of the tile set carries on its `+z`
face.  On the installed platform with `X = seedClosure` these are the Q6SER first
`R1_LU` (`−z = lo[o,o:kQ6SER.HEAD,3]`, received by DRP `R1_RESET_HEAD_50`) and the
TDN₁₂ first `R1_LU` (`−z = lo[e,e:kTDN.12,3]`, received by the v7g roots
`FamilySeedV7g.tdnRoot`/`oddRoot`), in every frame.  The class is defined from the
stock, not listed, so it cannot miss a presenter. -/
def presenter (S : System 3 SL) (X : TileType 3 (GluePort SL) → Prop)
    (t : TileType 3 (GluePort SL)) : Prop :=
  ¬ X t ∧ ∃ u ∈ S.tileSet, X u ∧
    ∃ ℓ, u R5SeedClosure.up = some ℓ ∧ t R5SeedRooted.zDown = some ℓ

/-- **Bond-side form of the entry census**: every positive bond from an `X` type to a
non-`X` type of the tile set is on the `X` type's `+z` face. -/
def XBondsOnlyUp (S : System 3 SL) (X : TileType 3 (GluePort SL) → Prop) : Prop :=
  ∀ (u t : TileType 3 (GluePort SL)) (e : Direction 3),
    u ∈ S.tileSet → X u → t ∈ S.tileSet → ¬ X t →
      0 < bondStrength S.glue.interactionLaw u t e → e = R5SeedClosure.up

theorem up_opposite : (R5SeedClosure.up : Direction 3).opposite = R5SeedRooted.zDown := rfl

/-- **`XEntryOnlyUp` with `K = presenter`** reduces to the bond-side census: the
receptor part is the definition of `presenter`. -/
theorem xEntryOnlyUp_presenter (S : System 3 SL) (X : TileType 3 (GluePort SL) → Prop)
    (h : XBondsOnlyUp S X) : XEntryOnlyUp S X (presenter S X) := by
  intro u t e hu hX ht hXt hpos
  have he := h u t e hu hX ht hXt hpos
  subst he
  have hpos' : 0 < S.glue.bond (u R5SeedClosure.up) (t R5SeedClosure.up.opposite) := hpos
  obtain ⟨ℓ, hue, hte, -⟩ := (GluePhysics.bond_pos_iff _ _ _).1 hpos'
  exact ⟨⟨hXt, u, hu, hX, ℓ, hue, hte⟩, rfl⟩

end Presenter

/-! ## `SeedOnGate` from the seed's exposure

`SeedOnGate` is not an independent premise: a presenter has a nonblank `−z` face, and
`ExposedOnlyPorts` says the only nonblank seed faces pointing at seed-vacant cells are
`+z` faces.  So every presenter of the seed sits on a seed cell. -/

section Gate

variable {SL : Type} [DecidableEq SL]

theorem translate_up_below (p : Position 3) :
    Position.translate R5SeedClosure.up.step (R5SeedRooted.below p) = p := by
  funext k
  fin_cases k <;>
    simp [R5SeedRooted.below, R5SeedRooted.zDown, R5SeedClosure.up, Position.translate,
      Direction.step, AxisSign.coefficient]

/-- **`SeedOnGate` from `ExposedOnlyPorts`**, for any class `K` of types with a nonblank
`−z` face. -/
theorem seedOnGate_of_exposed (S : System 3 SL) (P : SL → Prop)
    (K : TileType 3 (GluePort SL) → Prop)
    (hK : ∀ t, K t → ∃ ℓ, t R5SeedRooted.zDown = some ℓ)
    (hexp : R5SeedPorts.ExposedOnlyPorts S P) : SeedOnGate S K := by
  intro p τ hp hKτ hbelow
  obtain ⟨ℓ, hℓ⟩ := hK τ hKτ
  have hup : S.seed (Position.translate R5SeedClosure.up.step (R5SeedRooted.below p)) =
      some τ := by
    rw [translate_up_below]; exact hp
  obtain ⟨h, -⟩ := hexp (R5SeedRooted.below p) R5SeedClosure.up τ hbelow hup ℓ hℓ
  have hs := congrArg Direction.sign h
  simp [R5SeedClosure.up, R5SeedRooted.zDown] at hs

/-- Presenters have a nonblank `−z` face. -/
theorem presenter_zDown (S : System 3 SL) (X : TileType 3 (GluePort SL) → Prop)
    (t : TileType 3 (GluePort SL)) (h : presenter S X t) :
    ∃ ℓ, t R5SeedRooted.zDown = some ℓ := by
  obtain ⟨-, -, -, -, ℓ, -, hℓ⟩ := h
  exact ⟨ℓ, hℓ⟩

end Gate

/-! ## Whole-seed exposure (`ExposedOnlyPorts`), every `n`, word and mask

The emitted seed is `MacroSeedR5Valid.fullM`: the centre component (`SEEDC`, trunk, hub)
and, per productive side `k`, the lane and the TDN₁₂ residue branch, turned by `qt k`.
Every nonblank face of a piece points at a cell of the same piece, at the hub, at the
branch head, or at the riser top, all of which are seed cells; the only exception is the
`zp` face of a residue gate, which carries the Q6SER port label.  The residue half is
transported from the committed TDN₁₂ exposure check `SeedColumnsTdn.templates_exposed`
through `headFix` (which only adds the head's `zm` face); no new table check is made. -/

section Exposure

open Tile.Checker.FiniteSeed
open Tile.Section4.Round3.SeedColumns (Entry dirOf dirIndex decodePort seedManifest
  mem_seedManifest cellPos colCell colTemplate gateCell)
open Tile.Section4.Round3.MacroSeedR5Glue (moveCell movedM move mapTile raw_eq_some_mem
  raw_ne_none_of_mem)
open Tile.Section4.Round3.MacroSeedR5Census (pos lanePath laneX laneY trunk)
open Tile.Section4.Round3.MacroSeedR5Lane (resOrigin)
open Tile.Section4.Round3.MacroSeedR5Program (centreRel)
open Tile.Section4.Round3.MacroSeedR5Branch (branchTemplates headFix tdnTemplates headEntry)
open Tile.Section4.Round3.MacroSeedR5Valid

/-! ### The residue branch -/

theorem headFix_cellPos (o : Position 3) (i : ℕ) (e : Entry) :
    cellPos o i (headFix e) = cellPos o i e := by
  unfold headFix; split <;> rfl

theorem headFix_code (e : Entry) {k : ℕ}
    (hk : ¬ (e.x = -41 ∧ e.y = -39 ∧ e.z = 7 ∧ k = 4)) : (headFix e).code k = e.code k := by
  unfold headFix
  split
  · rename_i h
    have hk4 : k ≠ 4 := fun h4 => hk ⟨h.1, h.2.1, h.2.2, h4⟩
    rcases k with _ | _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hk4
    · rfl
  · rfl

/-- `headFix` keeps every coordinate, so the branch and TDN₁₂ manifests occupy the same
cells. -/
theorem branch_positions (o : Position 3) (w : List Bool) :
    (seedManifest branchTemplates o w).map SeedCell.position =
      (seedManifest tdnTemplates o w).map SeedCell.position := by
  unfold seedManifest SeedColumns.column
  rw [List.map_flatMap, List.map_flatMap]
  congr 1
  funext i
  rw [List.map_map, List.map_map]
  show ((tdnTemplates _ _ _).map headFix).map _ = _
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  exact headFix_cellPos o i e

/-- **Residue closure.**  A nonblank face of a residue cell points at a residue cell,
or is the gate's `zp` port face (label `portCode`), or is the head's `zm` face (pointing at
the riser top `(Xb, Yb, 6)`). -/
theorem res_closed (n : ℕ) (w : List Bool) (hw : w ≠ []) {c : SeedCell 3 ℕ}
    (hc : c ∈ resM n w) {d : Direction 3} {a : ℕ} (ha : c.tile d = some a) :
    Position.translate d.step c.position ∈ resPos n w ∨
      (d = dirOf 5 ∧ a = SeedColumnsTdn.portCode) ∨
      Position.translate d.step c.position = pos (laneX n) (laneY n) 6 := by
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  have he' : e ∈ (colTemplate tdnTemplates w i).map headFix := he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he'
  change Position.translate d.step (cellPos (resOrigin n) i (headFix e0)) ∈ _ ∨ _ ∨
    Position.translate d.step (cellPos (resOrigin n) i (headFix e0)) = _
  rw [headFix_cellPos]
  obtain ⟨k, hk_def⟩ : ∃ k, k = dirIndex d := ⟨_, rfl⟩
  have hk : k < 6 := hk_def ▸ SeedColumns.dirIndex_lt d
  have hdk : d = dirOf k := hk_def ▸ (SeedColumns.dirOf_dirIndex d).symm
  by_cases hh : e0.x = -41 ∧ e0.y = -39 ∧ e0.z = 7 ∧ k = 4
  · right; right
    obtain ⟨hx, hy, hz, h4⟩ := hh
    have hi0 : i = 0 := by
      by_contra hne
      have := SeedColumns.colTemplate_lo SeedColumnsTdn.templates_checks w hne e0 he0
      omega
    subst hi0
    rw [hdk, h4, SeedColumns.translate_step_cellPos' (by norm_num)]
    funext j
    fin_cases j <;>
      simp [resOrigin, SeedColumns.pos, MacroSeedR5Census.pos, hx, hy, hz,
        MacroSeedR5Lane.laneX_eq, MacroSeedR5Lane.laneY_eq, SeedColumns.dx, SeedColumns.dy,
        SeedColumns.dz] <;> ring
  · have hcode : (headFix e0).code k = e0.code k := headFix_code e0 hh
    have ha0 : e0.tile d = some a := by
      change decodePort ((headFix e0).code (dirIndex d)) = some a at ha
      rw [← hk_def, hcode] at ha
      change decodePort (e0.code (dirIndex d)) = some a
      rw [← hk_def]
      exact ha
    have hraw := SeedColumns.raw_cellPos SeedColumnsTdn.templates_checks (resOrigin n) w hi he0
    by_cases hocc : (seedManifest tdnTemplates (resOrigin n) w).raw
        (Position.translate d.step (cellPos (resOrigin n) i e0)) = none
    · obtain ⟨hg, hd5⟩ := SeedColumns.seedManifest_exposed SeedColumnsTdn.templates_checks
        (resOrigin n) w SeedColumnsTdn.templates_exposed hraw ha0 hocc
      right; left
      refine ⟨hd5, ?_⟩
      obtain ⟨t, ht, ht5⟩ := SeedColumns.seedManifest_gate SeedColumnsTdn.templates_checks
        (resOrigin n) w SeedColumnsTdn.templates_exposed hw
      rw [← hg, hraw] at ht
      have hte : e0.tile = t := Option.some.inj ht
      rw [← hte, ← hd5, ha0] at ht5
      exact Option.some.inj ht5
    · left
      have hmem : Position.translate d.step (cellPos (resOrigin n) i e0) ∈
          (seedManifest tdnTemplates (resOrigin n) w).map SeedCell.position := by
        by_contra hnot
        exact hocc (Manifest.raw_apply_none_of_not_mem_position _ _ hnot)
      change _ ∈ (seedManifest branchTemplates (resOrigin n) w).map SeedCell.position
      rw [branch_positions]
      exact hmem

/-! ### The lane -/

theorem north_mem {n j : ℕ} (hj : (j : ℤ) < laneY n) :
    pos 0 ((j : ℤ) + 1) (-32) ∈ lanePath n :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩))

theorem west_mem {n j : ℕ} (hj : (j : ℤ) < -laneX n) :
    pos (-((j : ℤ) + 1)) (laneY n) (-32) ∈ lanePath n :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩))

theorem riser_mem {n j : ℕ} (hj : j < 38) :
    pos (laneX n) (laneY n) (-31 + (j : ℤ)) ∈ lanePath n :=
  List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

/-- **Lane closure.**  A nonblank face of a lane cell points at a lane cell, at the hub
`(0, 0, -32)`, or (riser top) at the branch head `(Xb, Yb, 7)`. -/
theorem lane_closed (n : ℕ) {c : SeedCell 3 ℕ} (hc : c ∈ laneM n) {d : Direction 3} {a : ℕ}
    (ha : c.tile d = some a) :
    Position.translate d.step c.position ∈ lanePath n ∨
      Position.translate d.step c.position = pos 0 0 (-32) ∨
      Position.translate d.step c.position = pos (laneX n) (laneY n) 7 := by
  have hY := laneY_pos n
  have hX := laneX_neg n
  obtain ⟨k, hk_def⟩ : ∃ k, k = dirIndex d := ⟨_, rfl⟩
  have hk : k < 6 := hk_def ▸ SeedColumns.dirIndex_lt d
  have hdk : d = dirOf k := hk_def ▸ (SeedColumns.dirOf_dirIndex d).symm
  have hcode : ∀ e : Entry, c.tile = e.tile → decodePort (e.code k) = some a := by
    intro e he
    rw [he] at ha
    change decodePort (e.code (dirIndex d)) = some a at ha
    rw [← hk_def] at ha
    exact ha
  unfold laneM at hc
  rw [hdk]
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨j, hj, hcj⟩ := List.mem_map.mp hc
      have hj' : (j : ℤ) < laneY n := by have := List.mem_range.mp hj; omega
      have hpos : c.position = pos 0 ((j : ℤ) + 1) (-32) := by subst hcj; rfl
      have h := hcode (northT n j) (by subst hcj; rfl)
      rw [hpos]
      unfold northT at h
      split_ifs at h with hturn
      · interval_cases k <;> simp [turnE, cE, Entry.code, decodePort] at h
        · left; rw [step0]
          have := west_mem (n := n) (j := 0) (by omega)
          convert this using 1; exact pos_ext (by norm_num) (by omega) rfl
        · rw [step2]
          rcases j with _ | j
          · right; left; exact pos_ext rfl (by norm_num) rfl
          · left
            have := north_mem (n := n) (j := j) (by push_cast at hj'; omega)
            convert this using 1; exact pos_ext rfl (by push_cast; ring) rfl
      · interval_cases k <;> simp [northE, cE, Entry.code, decodePort] at h
        · rw [step2]
          rcases j with _ | j
          · right; left; exact pos_ext rfl (by norm_num) rfl
          · left
            have := north_mem (n := n) (j := j) (by push_cast at hj'; omega)
            convert this using 1; exact pos_ext rfl (by push_cast; ring) rfl
        · left; rw [step3]
          have := north_mem (n := n) (j := j + 1) (by push_cast; omega)
          convert this using 1; exact pos_ext rfl (by push_cast; ring) rfl
    · obtain ⟨j, hj, hcj⟩ := List.mem_map.mp hc
      have hj' : (j : ℤ) < -laneX n := by have := List.mem_range.mp hj; omega
      have hpos : c.position = pos (-((j : ℤ) + 1)) (laneY n) (-32) := by subst hcj; rfl
      have h := hcode (westT n j) (by subst hcj; rfl)
      rw [hpos]
      unfold westT at h
      split_ifs at h with hcorner
      · interval_cases k <;> simp [cornerE, cE, Entry.code, decodePort] at h
        · left; rw [step1]
          rcases j with _ | j
          · obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, (j0 : ℤ) + 1 = laneY n :=
              ⟨(laneY n - 1).toNat, by omega⟩
            have := north_mem (n := n) (j := j0) (by omega)
            convert this using 1; exact pos_ext (by norm_num) (by omega) rfl
          · have := west_mem (n := n) (j := j) (by push_cast at hj'; omega)
            convert this using 1; exact pos_ext (by push_cast; ring) rfl rfl
        · left; rw [step5]
          have := riser_mem (n := n) (j := 0) (by norm_num)
          convert this using 1; exact pos_ext (by omega) rfl (by norm_num)
      · interval_cases k <;> simp [westE, cE, Entry.code, decodePort] at h
        · left; rw [step0]
          have := west_mem (n := n) (j := j + 1) (by push_cast; omega)
          convert this using 1; exact pos_ext (by push_cast; ring) rfl rfl
        · left; rw [step1]
          rcases j with _ | j
          · obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, (j0 : ℤ) + 1 = laneY n :=
              ⟨(laneY n - 1).toNat, by omega⟩
            have := north_mem (n := n) (j := j0) (by omega)
            convert this using 1; exact pos_ext (by norm_num) (by omega) rfl
          · have := west_mem (n := n) (j := j) (by push_cast at hj'; omega)
            convert this using 1; exact pos_ext (by push_cast; ring) rfl rfl
  · obtain ⟨j, hj, hcj⟩ := List.mem_map.mp hc
    have hj' : j < 38 := List.mem_range.mp hj
    have hpos : c.position = pos (laneX n) (laneY n) (-31 + (j : ℤ)) := by subst hcj; rfl
    have h := hcode riserE (by subst hcj; rfl)
    rw [hpos]
    interval_cases k <;> simp [riserE, cE, Entry.code, decodePort] at h
    · left; rw [step4]
      rcases j with _ | j
      · obtain ⟨j1, hj1⟩ : ∃ j1 : ℕ, (j1 : ℤ) + 1 = -laneX n :=
          ⟨(-laneX n - 1).toNat, by omega⟩
        have := west_mem (n := n) (j := j1) (by omega)
        convert this using 1; exact pos_ext (by omega) rfl (by norm_num)
      · have := riser_mem (n := n) (j := j) (by omega)
        convert this using 1; exact pos_ext rfl rfl (by push_cast; ring)
    · rw [step5]
      by_cases htop : j = 37
      · subst htop; right; right; exact pos_ext rfl rfl (by norm_num)
      · left
        have := riser_mem (n := n) (j := j + 1) (by omega)
        convert this using 1; exact pos_ext rfl rfl (by push_cast; ring)

/-! ### The centre component -/

theorem trunk_mem {j : ℕ} (hj : j < 18) : pos 0 0 (-15 - (j : ℤ)) ∈ trunk :=
  List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

/-- **Centre closure.**  A nonblank face of a centre cell points at a centre cell, or is a
hub child face toward an active side `k`, pointing at that side's first lane cell. -/
theorem centre_closed (mask : Fin 4 → Bool) {c : SeedCell 3 ℕ} (hc : c ∈ centreM mask)
    {d : Direction 3} {a : ℕ} (ha : c.tile d = some a) :
    Position.translate d.step c.position ∈ centreRel :: trunk ∨
      ∃ k : Fin 4, mask k = true ∧
        Position.translate d.step c.position = (qt k).rotatePosition (pos 0 1 (-32)) := by
  obtain ⟨k, hk_def⟩ : ∃ k, k = dirIndex d := ⟨_, rfl⟩
  have hk : k < 6 := hk_def ▸ SeedColumns.dirIndex_lt d
  have hdk : d = dirOf k := hk_def ▸ (SeedColumns.dirOf_dirIndex d).symm
  have hcode : ∀ e : Entry, c.tile = e.tile → decodePort (e.code k) = some a := by
    intro e he
    rw [he] at ha
    change decodePort (e.code (dirIndex d)) = some a at ha
    rw [← hk_def] at ha
    exact ha
  rw [hdk]
  rcases List.mem_cons.mp hc with hcs | hc
  · have hpos : c.position = pos 0 0 (-14) := by subst hcs; exact centreRel_eq
    have h := hcode seedcE (by subst hcs; rfl)
    rw [hpos]
    interval_cases k <;> simp [seedcE, cE, Entry.code, decodePort] at h
    left; rw [step4]
    apply List.mem_cons_of_mem
    have := trunk_mem (j := 0) (by norm_num)
    convert this using 1; exact pos_ext rfl rfl (by norm_num)
  · obtain ⟨j, hj, hcj⟩ := List.mem_map.mp hc
    have hj' : j < 18 := List.mem_range.mp hj
    have hpos : c.position = pos 0 0 (-15 - (j : ℤ)) := by subst hcj; rfl
    have h := hcode (trunkT mask j) (by subst hcj; rfl)
    rw [hpos]
    unfold trunkT at h
    split_ifs at h with h17
    · subst h17
      interval_cases k
      · right; refine ⟨1, ?_, ?_⟩
        · by_contra hm; simp [hubE, cE, Entry.code, decodePort, hm] at h
        · rw [step0]; funext i; fin_cases i <;> simp [QuarterTurn.rotatePosition, qt, pos]
      · right; refine ⟨3, ?_, ?_⟩
        · by_contra hm; simp [hubE, cE, Entry.code, decodePort, hm] at h
        · rw [step1]; funext i; fin_cases i <;> simp [QuarterTurn.rotatePosition, qt, pos]
      · right; refine ⟨2, ?_, ?_⟩
        · by_contra hm; simp [hubE, cE, Entry.code, decodePort, hm] at h
        · rw [step2]; funext i; fin_cases i <;> simp [QuarterTurn.rotatePosition, qt, pos]
      · right; refine ⟨0, ?_, ?_⟩
        · by_contra hm; simp [hubE, cE, Entry.code, decodePort, hm] at h
        · rw [step3]; funext i; fin_cases i <;> simp [QuarterTurn.rotatePosition, qt, pos]
      · exfalso; simp [hubE, cE, Entry.code, decodePort] at h
      · left; rw [step5]
        apply List.mem_cons_of_mem
        have := trunk_mem (j := 16) (by norm_num)
        convert this using 1; exact pos_ext rfl rfl (by norm_num)
    · interval_cases k <;> simp [trunkE, cE, Entry.code, decodePort] at h
      · left; rw [step4]
        apply List.mem_cons_of_mem
        have := trunk_mem (j := j + 1) (by omega)
        convert this using 1; exact pos_ext rfl rfl (by push_cast; ring)
      · left; rw [step5]
        rcases j with _ | j
        · have he : pos 0 0 (-15 - ((0 : ℕ) : ℤ) + 1) = centreRel := by
            rw [centreRel_eq]; exact pos_ext rfl rfl (by norm_num)
          rw [he]; exact List.mem_cons.mpr (Or.inl rfl)
        · apply List.mem_cons_of_mem
          have := trunk_mem (j := j) (by omega)
          convert this using 1; exact pos_ext rfl rfl (by push_cast; ring)

/-! ### The whole seed -/

/-- The neighbour of a moved cell is the moved neighbour across the un-rotated face. -/
theorem move_neighbor (K : QuarterTurn) (v p : Position 3) (D : Direction 3) :
    Position.translate D.step (move K v p) =
      move K v (Position.translate (K.inverse.rotateDirection D).step p) := by
  unfold MacroSeedR5Glue.move
  rw [QuarterTurn.rotate_step, QuarterTurn.rotateDirection_inverse_right,
    Position.translate_commute]

/-- **Whole-seed exposure.**  In the emitted manifest, a nonblank face pointing at a
vacant cell is a `zp` face carrying `ι (portCode, k)` for a productive side `k`. -/
theorem fullM_exposed {L : Type} [DecidableEq L] (ι : ℕ × Fin 4 → L) {n : ℕ}
    {y₀ : Position 2} {mask : Fin 4 → Bool} {words : Fin 4 → List Bool}
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n) {q : Position 3}
    {τ : TileType 3 (GluePort L)} (hq : (fullM ι n y₀ mask words).raw q = some τ)
    {D : Direction 3} {ℓ : L} (hD : τ D = some ℓ)
    (hv : (fullM ι n y₀ mask words).raw (Position.translate D.step q) = none) :
    D = dirOf 5 ∧ ∃ k : Fin 4, ℓ = ι (SeedColumnsTdn.portCode, k) := by
  obtain ⟨c, hc, rfl, rfl⟩ := raw_eq_some_mem hq
  have occ : ∀ c' ∈ fullM ι n y₀ mask words,
      (fullM ι n y₀ mask words).raw c'.position ≠ none := fun c' h => raw_ne_none_of_mem h
  have hubC : (⟨pos 0 0 (-15 - ((17 : ℕ) : ℤ)), (trunkT mask 17).tile⟩ : SeedCell 3 ℕ) ∈
      centreM mask :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨17, List.mem_range.mpr (by norm_num), rfl⟩)
  have hubOcc : (fullM ι n y₀ mask words).raw (move .zero (vOff n y₀) (pos 0 0 (-32))) ≠
      none := by
    have h := occ _ (mem_fullM_centre (ι := ι) (words := words) (y₀ := y₀) (n := n) hubC)
    rwa [show (moveCell QuarterTurn.zero (vOff n y₀) (ι ∘ sideLabel 0)
        (⟨pos 0 0 (-15 - ((17 : ℕ) : ℤ)), (trunkT mask 17).tile⟩ : SeedCell 3 ℕ)).position =
        move .zero (vOff n y₀) (pos 0 0 (-32)) from
      congrArg (move .zero (vOff n y₀)) (pos_ext rfl rfl (by norm_num))] at h
  have laneOcc : ∀ k : Fin 4, mask k = true →
      (fullM ι n y₀ mask words).raw (move (qt k) (vOff n y₀) (pos 0 1 (-32))) ≠ none := by
    intro k hm
    have hlanec : northCell n 0 ∈ pieceM n (words k) :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨0, List.mem_range.mpr (by have := laneY_pos n; omega), rfl⟩)))
    have h := occ _ (mem_fullM_side (ι := ι) (y₀ := y₀) hm hlanec)
    rwa [show (moveCell (qt k) (vOff n y₀) (ι ∘ sideLabel k) (northCell n 0)).position =
        move (qt k) (vOff n y₀) (pos 0 1 (-32)) from
      congrArg (move (qt k) (vOff n y₀)) (pos_ext rfl (by norm_num) rfl)] at h
  rcases List.mem_append.mp hc with hc | hc
  · exfalso
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    have hD' : (c0.tile (QuarterTurn.zero.inverse.rotateDirection D)).map
        (ι ∘ sideLabel 0) = some ℓ := hD
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.mp hD'
    rw [show (moveCell QuarterTurn.zero (vOff n y₀) (ι ∘ sideLabel 0) c0).position =
      move .zero (vOff n y₀) c0.position from rfl, move_neighbor] at hv
    rcases centre_closed mask hc0 ha with hm | ⟨k, hmk, he⟩
    · rw [← centreM_pos mask] at hm
      obtain ⟨c1, hc1, hpos⟩ := List.mem_map.mp hm
      apply occ _ (mem_fullM_centre (ι := ι) (words := words) (y₀ := y₀) (n := n) hc1)
      change (fullM ι n y₀ mask words).raw (move .zero (vOff n y₀) c1.position) = none
      rw [hpos]; exact hv
    · rw [he] at hv
      have hmv : move .zero (vOff n y₀) ((qt k).rotatePosition (pos 0 1 (-32))) =
          move (qt k) (vOff n y₀) (pos 0 1 (-32)) := by
        unfold MacroSeedR5Glue.move
        rw [QuarterTurn.rotatePosition_zero]
      rw [hmv] at hv
      exact laneOcc k hmk hv
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hc
    by_cases hm : mask k = true
    · rw [if_pos hm] at hk
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hk
      have hD' : (c0.tile ((qt k).inverse.rotateDirection D)).map
          (ι ∘ sideLabel k) = some ℓ := hD
      obtain ⟨a, ha, hfa⟩ := Option.map_eq_some_iff.mp hD'
      rw [show (moveCell (qt k) (vOff n y₀) (ι ∘ sideLabel k) c0).position =
        move (qt k) (vOff n y₀) c0.position from rfl, move_neighbor] at hv
      have hw : words k ≠ [] := w_ne_nil n (words k) (hlen k)
      have occP : ∀ p ∈ (pieceM n (words k)).map SeedCell.position,
          (fullM ι n y₀ mask words).raw (move (qt k) (vOff n y₀) p) ≠ none := by
        intro p hp
        obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hp
        exact occ _ (mem_fullM_side (ι := ι) (y₀ := y₀) hm hc1)
      have hubP : (fullM ι n y₀ mask words).raw (move (qt k) (vOff n y₀) (pos 0 0 (-32))) ≠
          none := by
        have : move (qt k) (vOff n y₀) (pos 0 0 (-32)) =
            move .zero (vOff n y₀) (pos 0 0 (-32)) := by
          unfold MacroSeedR5Glue.move; rw [rotate_axis, rotate_axis]
        rw [this]; exact hubOcc
      rcases List.mem_append.mp hc0 with hl | hr
      · exfalso
        rcases lane_closed n hl ha with h1 | h2 | h3
        · exact occP _ (by rw [pieceM_pos]; exact List.mem_append_left _ h1) hv
        · rw [h2] at hv; exact hubP hv
        · have hhead : pos (laneX n) (laneY n) 7 ∈ resPos n (words k) := by
            rw [← head_pos n]
            exact List.mem_map.mpr ⟨colCell (resOrigin n) 0 headEntry,
              mem_seedManifest.mpr ⟨0, List.length_pos_iff.mpr hw, headEntry,
                head_mem_col _, rfl⟩, rfl⟩
          rw [h3] at hv
          exact occP _ (by rw [pieceM_pos]; exact List.mem_append_right _ hhead) hv
      · rcases res_closed n (words k) hw hr ha with h1 | ⟨h5, hport⟩ | h3
        · exact absurd hv (occP _ (by rw [pieceM_pos]; exact List.mem_append_right _ h1))
        · have hD5 : D = dirOf 5 := by
            have hDd : D = (qt k).rotateDirection ((qt k).inverse.rotateDirection D) :=
              (QuarterTurn.rotateDirection_inverse_right _ _).symm
            rw [hDd, h5]
            fin_cases k <;> rfl
          refine ⟨hD5, MacroSeedR5Lane.sideIdx k, ?_⟩
          rw [← hfa, hport]
          simp [sideLabel, SeedColumnsTdn.portCode]
        · have hriser : pos (laneX n) (laneY n) 6 ∈ lanePath n := by
            have := riser_mem (n := n) (j := 37) (by norm_num)
            convert this using 1; exact pos_ext rfl rfl (by norm_num)
          rw [h3] at hv
          exact absurd hv (occP _ (by rw [pieceM_pos]; exact List.mem_append_left _ hriser))
    · rw [if_neg hm] at hk; simp at hk

end Exposure

/-! ## The native seed: `ExposedOnlyPorts` and `XNoPortBelow` -/

section NativePorts

open Tile.Section4.Round3.MacroSeedR5Valid


/-- The port labels: the Q6SER head launch `lo[o,o:kQ6SER.HEAD,3]` in each frame tag. -/
def portP (ℓ : String) : Prop :=
  ∃ k : Fin 4, ℓ = R5SeedInventory.runtimeLabel (SeedColumnsTdn.portCode, k)

section SeedEq

-- Transport through installed witnesses without unfolding the inventory.
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory

/-- **The native simulator's seed is the emitted manifest** (`decodeSeed_eq_raw`), with
the stock hypotheses supplied by the installed all-code bridges. -/
theorem native_seed_eq (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder).simulator.seed
      = (fullM R5SeedInventory.runtimeLabel code.tiles.length
          (R5CodeBuilderSeedInput.ofSingleton code hseed).origin
          ((R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
          ((R5CodeBuilderSeedInput.ofSingleton code hseed).words hcode)).raw := by
  change (r5ValidProgram scalePred decoder R5Platform.tileIndex R5SeedInventory.runtimeLabel
      code.tiles.length (R5CodeBuilderSeedInput.ofSingleton code hseed).origin
      ((R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
      ((R5CodeBuilderSeedInput.ofSingleton code hseed).words hcode)).decodeSeed
        R5Platform.tileIndex = _
  exact decodeSeed_eq_raw ((R5CodeBuilderSeedInput.ofSingleton code hseed).words_length hcode)
    ((R5AllCodeSeedStockCentre.hstockC_input
      ((R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)).mpr
      (R5AllCodeSeedStockCentre.hstockC
        ((R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)))
    ((R5SeedAllFrameStockBridge.productiveSideKey_stock_iff_generator
      ((R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)).mpr
      (R5SeedAllFrameStockBridge.productiveSideKey_generator
        ((R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)))
    scalePred decoder

end SeedEq

/-- **`ExposedOnlyPorts` for the native seed**, every valid singleton code, scale and
decoder: a nonblank seed face at a seed-vacant cell is a `+z` face with a port label. -/
theorem native_exposedOnlyPorts (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ)) :
    R5SeedPorts.ExposedOnlyPorts
      (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder).simulator
      portP := by
  intro q e t hq ht ℓ hte
  rw [native_seed_eq] at hq ht
  have hback : Position.translate e.opposite.step (Position.translate e.step q) = q := by
    rw [Direction.step_opposite, Position.translate_neg]
  obtain ⟨h5, k, hk⟩ := fullM_exposed _
    ((R5CodeBuilderSeedInput.ofSingleton code hseed).words_length hcode) ht hte
    (by rw [hback]; exact hq)
  refine ⟨?_, k, hk⟩
  have h := congrArg Direction.opposite h5
  rw [Direction.opposite_opposite] at h
  rw [h]
  rfl

/-- The port label has the north namespace byte `n` at index 7. -/
theorem port_char (k : Fin 4) :
    (R5SeedInventory.runtimeLabel (SeedColumnsTdn.portCode, k)).toList[7]? = some 'n' := by
  have hname : R5SeedInventory.labelName SeedColumnsTdn.portCode = DRPString.portLabel := by
    simp only [R5SeedInventory.labelName, SeedColumnsTdn.portCode_name, Option.getD_some]
    rfl
  unfold R5SeedInventory.runtimeLabel
  rw [hname]
  fin_cases k <;> decide

/-- No frame suffix contains the byte `n`. -/
theorem suffix_no_n : ∀ j : Fin 4, 'n' ∉ (FrozenFrames.suffix j).toList := by decide

/-- A frame suffix does not create the namespace byte. -/
theorem char7_of_label (j : Fin 4) (a : String)
    (h : (FrozenFrames.label j a).toList[7]? = some 'n') : a.toList[7]? = some 'n' := by
  unfold FrozenFrames.label at h
  rw [String.toList_append] at h
  by_cases hl : 7 < a.toList.length
  · rwa [List.getElem?_append_left hl] at h
  · rw [List.getElem?_append_right (by omega)] at h
    exact absurd (List.mem_of_getElem? h) (suffix_no_n j)

/-- **`XNoPortBelow`**: no type of `seedClosure` carries a port label on its `−z` face.
SEED: its downward labels are `SEED:zm`/`SEED:zp` (`R5A7SeedStatic.seedFamily_zm_label`);
DRP: its downward labels are private (`R5Q6Lo3ResidualDRP.raw_zm_private`), and a frame
suffix cannot create the namespace byte. -/
theorem xNoPortBelow (S : System 3 String) :
    R5SeedPorts.XNoPortBelow S seedClosure portP := by
  intro u _ hX ℓ hP hu
  obtain ⟨k, rfl⟩ := hP
  have hc := port_char k
  rcases hX with hs | ⟨j, hd⟩
  · rcases R5A7SeedStatic.seedFamily_zm_label u hs _ hu with h | h
    · rw [h] at hc; exact absurd hc (by decide)
    · rw [h] at hc; exact absurd hc (by decide)
  · change u ∈ (DRPString.frame j).stock at hd
    have hm : (FrameAction.dirPerm (QT.rhoPow j.val)).symm R5SeedRooted.zDown =
        Tile.Checker.TreeStock.zm := by
      fin_cases j <;> rfl
    rcases (DRPString.mem_stock_frame_iff j u).mp hd with ⟨i, -, rfl⟩ | rfl
    · rw [FrozenFrames.tile_apply, hm] at hu
      obtain ⟨a, ha, hal⟩ := Option.map_eq_some_iff.mp hu
      have hp := R5Q6Lo3ResidualDRP.raw_zm_private i
      rw [ha] at hp
      exact hp (char7_of_label j a (by rw [hal]; exact hc))
    · rw [FrozenFrames.tile_apply, hm] at hu
      obtain ⟨a, ha, hal⟩ := Option.map_eq_some_iff.mp hu
      have hp := R5Q6Lo3ResidualDRP.repaired_zm_private
      rw [ha] at hp
      exact hp (char7_of_label j a (by rw [hal]; exact hc))

/-- A type whose `−z` label has the north namespace byte is not in `seedClosure`. -/
theorem not_seedClosure_of_zDown (u : TileType 3 (GluePort String)) (ℓ : String)
    (hu : u R5SeedRooted.zDown = some ℓ) (hc : ℓ.toList[7]? = some 'n') : ¬ seedClosure u := by
  rintro (hs | ⟨j, hd⟩)
  · rcases R5A7SeedStatic.seedFamily_zm_label u hs _ hu with h | h
    · rw [h] at hc; exact absurd hc (by decide)
    · rw [h] at hc; exact absurd hc (by decide)
  · change u ∈ (DRPString.frame j).stock at hd
    have hm : (FrameAction.dirPerm (QT.rhoPow j.val)).symm R5SeedRooted.zDown =
        Tile.Checker.TreeStock.zm := by
      fin_cases j <;> rfl
    rcases (DRPString.mem_stock_frame_iff j u).mp hd with ⟨i, -, rfl⟩ | rfl
    · rw [FrozenFrames.tile_apply, hm] at hu
      obtain ⟨a, ha, hal⟩ := Option.map_eq_some_iff.mp hu
      have hp := R5Q6Lo3ResidualDRP.raw_zm_private i
      rw [ha] at hp
      exact hp (char7_of_label j a (by rw [hal]; exact hc))
    · rw [FrozenFrames.tile_apply, hm] at hu
      obtain ⟨a, ha, hal⟩ := Option.map_eq_some_iff.mp hu
      have hp := R5Q6Lo3ResidualDRP.repaired_zm_private
      rw [ha] at hp
      exact hp (char7_of_label j a (by rw [hal]; exact hc))


end NativePorts


/-! ## Item 2: `XBondsOnlyUp` reduced to a per-family label census

`X` types carry only `X` labels off their `+z` face: SEED tiles carry the six private
bonds `SEED:d` (`seed_side`), DRP tiles carry `c43-r1-DRP:`-prefixed labels
(`drp_side`; their launches sit on `+z`).  Hence `XBondsOnlyUp` follows from the
stock-free label census `ForeignLabelCensus`: no generator face of a non-`X` family
carries an `X` label (`xBondsOnlyUp_of_census`).  The census is one field per installed
constructor family other than SEED and DRP. -/

section ItemTwo

open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- The six private seed bonds. -/
def seedLabel (ℓ : String) : Prop :=
  ℓ = "SEED:xm" ∨ ℓ = "SEED:xp" ∨ ℓ = "SEED:ym" ∨ ℓ = "SEED:yp" ∨ ℓ = "SEED:zm" ∨
    ℓ = "SEED:zp"

/-- The DRP private namespace. -/
def drpLabel (ℓ : String) : Prop := ∃ out, ℓ = "c43-r1-DRP:" ++ out

/-- The labels of `X` types off their `+z` face. -/
def XLabel (ℓ : String) : Prop := seedLabel ℓ ∨ drpLabel ℓ

/-- **Item 2 residue: the foreign label census.**  No generator face of an installed
family other than SEED and DRP carries a SEED bond or a `c43-r1-DRP:` label.  This is a
source-grammar statement per family (frames included); it reads no stock. -/
def ForeignLabelCensus : Prop :=
  ∀ f : R5Inventory.Fam, f ≠ .seed → (∀ j, f ≠ .drp j) →
    (R5Inventory.r5Inventory.family f).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ)

/-! ### SEED side -/

theorem seedLabel_dir (m : ℕ) : seedLabel ("SEED:" ++ FamilySeed.directionName m) := by
  unfold FamilySeed.directionName seedLabel
  split <;> decide

theorem normalize_seed (m : ℕ) :
    FamilySeed.normalize ("SEED:" ++ FamilySeed.directionName m) =
      "SEED:" ++ FamilySeed.directionName m := by
  unfold FamilySeed.directionName
  split <;> decide

/-- Reading a generator tile: the face value is one of its six entries, the sixth only on
`+z`. -/
theorem tile_face (f : Fin 6 → GluePort String) (d : Direction 3) (a : String)
    (h : FamilySeed.tile f d = some a) :
    ∃ k : Fin 6, f k = some a ∧ (k.val = 5 → d = R5SeedClosure.up) := by
  unfold FamilySeed.tile at h
  split_ifs at h with h0 h1 h2 h3 h4
  · exact ⟨0, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨1, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨2, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨3, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨4, h, fun h' => absurd h' (by decide)⟩
  · refine ⟨5, h, fun _ => ?_⟩
    rcases d with ⟨ax, sg⟩
    fin_cases ax <;> cases sg <;> simp_all [xm, xp, ym, yp, zm, R5SeedClosure.up]

/-- **SEED side.**  Off `+z`, every face of an installed SEED type is a seed bond. -/
theorem seed_side (u : TileType 3 (GluePort String)) (hu : u ∈ FamilySeedV7g.seedFamily.stock)
    (d : Direction 3) (ℓ : String) (h : u d = some ℓ) (hd : d ≠ R5SeedClosure.up) :
    seedLabel ℓ := by
  rw [FamilySeedV7g.seedFamily, Family.stock_union] at hu
  rcases Finset.mem_union.mp hu with hu | hu
  · rw [FamilySeed.seedFamily_eq] at hu
    obtain ⟨i, rfl⟩ := Family.mem_stock.mp hu
    change (FamilySeed.rawFamily.gen i d).map FamilySeed.normalize = some ℓ at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases i with ⟨parent, mask⟩ | ⟨parent, mask, tag⟩ | mask
    · change FamilySeed.node parent mask d = some a at ha
      unfold FamilySeed.node at ha
      obtain ⟨k, hk, h5⟩ := tile_face _ d a ha
      try simp only at hk
      split_ifs at hk
      all_goals first
        | exact absurd (h5 (by assumption)) hd
        | (simp only [FamilySeed.bond, Option.some.injEq] at hk
           subst hk
           rw [normalize_seed]
           exact seedLabel_dir _)
    · change FamilySeed.root parent mask tag d = some a at ha
      unfold FamilySeed.root at ha
      obtain ⟨k, hk, h5⟩ := tile_face _ d a ha
      try simp only at hk
      split_ifs at hk
      all_goals first
        | exact absurd (h5 (by assumption)) hd
        | (simp only [FamilySeed.bond, Option.some.injEq] at hk
           subst hk
           rw [normalize_seed]
           exact seedLabel_dir _)
    · change FamilySeed.centre mask d = some a at ha
      unfold FamilySeed.centre at ha
      obtain ⟨k, hk, h5⟩ := tile_face _ d a ha
      try simp only at hk
      split_ifs at hk
      all_goals first
        | exact absurd (h5 (by assumption)) hd
        | (simp only [FamilySeed.bond, Option.some.injEq] at hk
           subst hk
           rw [normalize_seed]
           exact seedLabel_dir _)
  · change u ∈ ([FamilySeedV7g.tdnRoot 0, FamilySeedV7g.tdnRoot 1,
      FamilySeedV7g.oddRoot 0, FamilySeedV7g.oddRoot 1].toFinset) at hu
    have hroot : ∀ (p : Fin 5) (m : Fin 16) (launch : String),
        u = FamilySeedV7g.rootAtLaunch p m launch → seedLabel ℓ := by
      intro p m launch hu'
      subst hu'
      unfold FamilySeedV7g.rootAtLaunch at h
      obtain ⟨k, hk, h5⟩ := tile_face _ d ℓ h
      try simp only at hk
      split_ifs at hk
      all_goals first
        | exact absurd (h5 (by assumption)) hd
        | (simp only [FamilySeed.bond, Option.some.injEq] at hk
           subst hk
           exact seedLabel_dir _)
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hroot _ _ _ rfl
    · exact hroot _ _ _ rfl
    · exact hroot _ _ _ rfl
    · exact hroot _ _ _ rfl

/-! ### DRP side -/

/-- A DRP source tile: off `+z`, every face carries a `c43-r1-DRP:` label. -/
def DTile (t : PhysicalTile 3 String) : Prop :=
  ∀ d a, t d = some a → d = zp ∨ drpLabel a

theorem drp_drp (a : String) : drpLabel (DRPString.drp a) := ⟨a, rfl⟩

/-! A literal source head is extracted before either replacement. Dynamic
state and transition spellings remain opaque in the suffix. -/
private def SourcePre (p a : String) : Prop := ∃ rest, a = p ++ rest

private theorem SourcePre.lit {p a : String} (h : p.toList <+: a.toList) :
    SourcePre p a := by
  obtain ⟨tail, ht⟩ := h
  refine ⟨String.ofList tail, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

private theorem SourcePre.append {p a : String} (h : SourcePre p a) (tail : String) :
    SourcePre p (a ++ tail) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ tail, String.append_assoc ..⟩

theorem nativeLabel_drp (g : Q6StructuralProbeReader.Label) :
    drpLabel (DRPSourceNative.nativeLabel g) := by
  have hp : SourcePre "c43-r1-" (Q6StructuralProbeReader.labelSpell g) := by
    cases g with
    | north port =>
      cases port <;>
        (dsimp only [Q6StructuralProbeReader.labelSpell,
          Q6StructuralProbeReader.northPortSpell, Q6StructuralProbeReader.northBase]
         simp only [String.append_assoc]
         exact SourcePre.append (SourcePre.lit (by decide)) _)
    | guide p s port =>
      cases port <;>
        (dsimp only [Q6StructuralProbeReader.labelSpell,
          Q6StructuralProbeReader.guidePortSpell]
         simp only [String.append_assoc]
         exact SourcePre.append (SourcePre.lit (by decide)) _)
    | resetStart p k =>
      dsimp only [Q6StructuralProbeReader.labelSpell]
      simp only [String.append_assoc]
      exact SourcePre.append (SourcePre.lit (by decide)) _
  obtain ⟨tail, ht⟩ := hp
  obtain ⟨rest, hr⟩ := R5P5StringReplacePrefix.replace_prefix_of_first_byte
    "c43-r1-" tail "PROBE6.BAD" "DRP.c" (by decide) (by
      intro i hi
      change i < 7 at hi
      interval_cases i <;> decide +kernel +revert)
  obtain ⟨out, ho⟩ := R5Q6Lo3ForeignResidual.replace_initial_prefix
    "c43-r1-" rest "c43-r1-DRP:" (by decide)
  unfold DRPSourceNative.nativeLabel
  rw [ht,hr,ho]
  exact ⟨out, rfl⟩

theorem native_tile_drp (t : PhysicalTile 3 Q6StructuralProbeReader.Label) :
    DTile (GlueLift.liftTile DRPSourceNative.nativeLabel t) := by
  intro d a ha
  obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp ha
  exact Or.inr (nativeLabel_drp g)

theorem station_drp (p b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ DRPString.stationTiles p b) : DTile t := by
  simp only [DRPString.stationTiles, List.mem_append, List.mem_singleton] at ht
  rcases ht with (ht | ht) | rfl
  · simp only [DRPSourceNative.nativeTiles, DRPSourceNative.nativePiece,
      List.mem_map] at ht
    obtain ⟨_, ⟨⟨q,u⟩, _, rfl⟩, rfl⟩ := ht
    exact native_tile_drp u
  · obtain ⟨⟨q,u⟩, _, rfl⟩ := List.mem_map.mp ht
    exact native_tile_drp u
  · intro d a ha
    unfold DRPString.stationFork at ha
    split_ifs at ha <;> cases ha <;> exact Or.inr (drp_drp _)

theorem serial_drp (points : List DRPString.Pt) (producer : DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : drpLabel incoming) (hedge : ∀ n, drpLabel (edge n))
    (hfinal : finalFace.1 = zp ∨ drpLabel finalFace.2) (i : Fin points.length) :
    DTile (DRPString.serialTile points producer incoming edge finalFace i) := by
  intro d a ha
  by_cases hz : i.val = 0 <;> by_cases hn : i.val + 1 < points.length
  all_goals
    simp only [DRPString.serialTile, hz, hn, ↓reduceIte, ↓reduceDIte] at ha
    split_ifs at ha with h1 h2 <;> cases ha
  all_goals first
    | exact Or.inr hin
    | exact Or.inr (hedge _)
    | (rcases hfinal with hf | hf
       · exact Or.inl (by rw [← hf]; assumption)
       · exact Or.inr hf)

theorem serial_list_drp (points : List DRPString.Pt) (producer : DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : drpLabel incoming) (hedge : ∀ n, drpLabel (edge n))
    (hfinal : finalFace.1 = zp ∨ drpLabel finalFace.2) (t : PhysicalTile 3 String)
    (ht : t ∈ DRPString.serialTiles points producer incoming edge finalFace) : DTile t := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact serial_drp points producer incoming edge finalFace hin hedge hfinal i

theorem fork_drp (t : PhysicalTile 3 String)
    (ht : ∀ d a, t d = some a → ∃ s, a = DRPString.drp s) : DTile t := by
  intro d a ha
  obtain ⟨s, rfl⟩ := ht d a ha
  exact Or.inr (drp_drp s)

theorem route_drp (p cont : Bool) (n : Fin 5) (t : PhysicalTile 3 String)
    (ht : t ∈ DRPString.routeTiles p cont n) : DTile t := by
  simp only [DRPString.routeTiles, List.mem_append, List.mem_singleton] at ht
  rcases ht with ((ht | rfl) | ht) | ht
  · exact serial_list_drp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _)
      (Or.inr (drp_drp _)) t ht
  · apply fork_drp
    intro d a ha
    unfold DRPString.tailFork at ha
    split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · obtain ⟨j, _, ht⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · exact serial_list_drp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _)
        (Or.inr (drp_drp _)) t ht
    · exact serial_list_drp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _)
        (Or.inr (drp_drp _)) t ht
    · apply fork_drp
      intro d a ha
      unfold DRPString.middleFork at ha
      split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · exact serial_list_drp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _) (Or.inl rfl) t ht

theorem raw_drp (i : DRPString.SourceRole) : DTile (DRPString.rawGen i) := by
  rcases i with (⟨s,k⟩ | ⟨r,k⟩) | ⟨p,cont⟩
  · exact station_drp _ _ _ (List.getElem_mem k.isLt)
  · exact route_drp _ _ _ _ (List.mem_of_mem_dropLast (List.getElem_mem k.isLt))
  · intro d a ha
    simp only [DRPString.rawGen, DRPString.routeHead, DRPString.headTile] at ha
    split_ifs at ha <;>
      first
        | exact Or.inl (by assumption)
        | (cases ha; exact Or.inr (drp_drp _))

theorem repaired_drp : DTile DRPString.repairedHead := by
  intro d a ha
  simp only [DRPString.repairedHead, DRPString.headTile] at ha
  split_ifs at ha <;>
    first
      | exact Or.inl (by assumption)
      | (cases ha; exact Or.inr (drp_drp _))

/-- **DRP side.**  Off `+z`, every face of an installed DRP type (any frame) carries a
`c43-r1-DRP:` label. -/
theorem drp_side (j : Fin 4) (u : TileType 3 (GluePort String))
    (hu : u ∈ (R5Inventory.r5Inventory.family (.drp j)).stock)
    (d : Direction 3) (ℓ : String) (h : u d = some ℓ) (hd : d ≠ R5SeedClosure.up) :
    drpLabel ℓ := by
  change u ∈ (DRPString.frame j).stock at hu
  have hzp : (FrameAction.dirPerm (QT.rhoPow j.val)).symm R5SeedClosure.up = zp := by
    fin_cases j <;> rfl
  have hd' : (FrameAction.dirPerm (QT.rhoPow j.val)).symm d ≠ zp := by
    intro he
    rw [← hzp] at he
    exact hd ((FrameAction.dirPerm (QT.rhoPow j.val)).symm.injective he)
  have key : ∀ s : PhysicalTile 3 String, DTile s → u = FrozenFrames.tile j s →
      drpLabel ℓ := by
    intro s hs hus
    subst hus
    rw [FrozenFrames.tile_apply] at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases hs _ a ha with hz | ⟨out, rfl⟩
    · exact absurd hz hd'
    · exact ⟨out ++ FrozenFrames.suffix j, by
        simp [FrozenFrames.label, String.append_assoc]⟩
  rcases (DRPString.mem_stock_frame_iff j u).mp hu with ⟨i, -, hi⟩ | hi
  · exact key _ (raw_drp i) hi.symm
  · exact key _ repaired_drp hi.symm

/-- **`X` side.**  Off `+z`, every face of an `X` type carries an `X` label. -/
theorem x_side (u : TileType 3 (GluePort String)) (hX : seedClosure u) (d : Direction 3)
    (ℓ : String) (h : u d = some ℓ) (hd : d ≠ R5SeedClosure.up) : XLabel ℓ := by
  rcases hX with hs | ⟨j, hj⟩
  · exact Or.inl (seed_side u hs d ℓ h hd)
  · exact Or.inr (drp_side j u hj d ℓ h hd)

section Census

-- Keep the installed stock abstract during membership transport.
attribute [local irreducible] Inventory.stock

/-- **`XBondsOnlyUp` from the foreign label census.** -/
theorem xBondsOnlyUp_of_census (S : System 3 String)
    (hset : S.tileSet = R5Inventory.r5Inventory.stock) (hcen : ForeignLabelCensus) :
    XBondsOnlyUp S seedClosure := by
  intro u t e _ hX ht hXt hpos
  by_contra hne
  have hpos' : 0 < S.glue.bond (u e) (t e.opposite) := hpos
  obtain ⟨ℓ, hue, hte, -⟩ := (GluePhysics.bond_pos_iff _ _ _).1 hpos'
  have hxl := x_side u hX e ℓ hue hne
  rw [hset] at ht
  obtain ⟨f, hf⟩ := Inventory.mem_stock.mp ht
  have hfs : f ≠ .seed := by
    rintro rfl
    exact hXt (Or.inl hf)
  have hfd : ∀ j, f ≠ .drp j := by
    rintro j rfl
    exact hXt (Or.inr ⟨j, hf⟩)
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hf
  exact hcen f hfs hfd i e.opposite ℓ hte hxl

/-! A Boolean certificate checks each seam-fork face on the fixed source
grammar, following the existing finite seam-fork namespace certificate. -/
private theorem seamFork_heads :
    ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
      (P5SeamRepair.seamFork j p d).all
        (fun a => (a.toList[0]? != some 'S') && (a.toList[7]? != some 'D')) = true := by
  decide +kernel

/-- Every added seam-fork face avoids the two private seed-closure namespaces.
The finite check reads eight concrete tiles and six faces, not inventory stock. -/
theorem seamFork_not_XLabel (j : Fin 4) (p : Bool) (d : Direction 3)
    (ℓ : String) (hface : P5SeamRepair.seamFork j p d = some ℓ) : ¬ XLabel ℓ := by
  have hshape := seamFork_heads j p d
  rw [hface] at hshape
  simp only [Option.all_some, Bool.and_eq_true, bne_iff_ne, ne_eq] at hshape
  rintro (hs | ⟨out, rfl⟩)
  · rcases hs with h | h | h | h | h | h
    all_goals
      subst ℓ
      exact hshape.1 (by decide)
  · apply hshape.2
    simp [String.toList_append]

/-- The original per-family census also controls the repaired stock: surviving
old members use the same census, and added seam keys have explicit label exclusion.
No new census or runtime premise is added. -/
theorem xBondsOnlyUp_of_repaired_census (S : System 3 String)
    (hset : S.tileSet = R5Platform.installedInventory.stock)
    (hcen : ForeignLabelCensus) : XBondsOnlyUp S seedClosure := by
  intro u t e _ hX ht hXt hpos
  by_contra hne
  have hpos' : 0 < S.glue.bond (u e) (t e.opposite) := hpos
  obtain ⟨ℓ, hue, hte, -⟩ := (GluePhysics.bond_pos_iff _ _ _).1 hpos'
  have hxl := x_side u hX e ℓ hue hne
  rw [hset] at ht
  change t ∈ P5SeamRepair.r5InventorySeam.stock at ht
  rcases (P5SeamRepair.mem_r5InventorySeam_stock_iff t).mp ht with
      ⟨hold, _⟩ | ⟨j, p, _, rfl⟩
  · obtain ⟨f, hf⟩ := Inventory.mem_stock.mp hold
    have hfs : f ≠ .seed := by
      rintro rfl
      exact hXt (Or.inl hf)
    have hfd : ∀ j, f ≠ .drp j := by
      rintro j rfl
      exact hXt (Or.inr ⟨j, hf⟩)
    obtain ⟨i, rfl⟩ := Family.mem_stock.mp hf
    exact hcen f hfs hfd i e.opposite ℓ hte hxl
  · exact seamFork_not_XLabel j p e.opposite ℓ hte hxl

end Census

end ItemTwo

/-! ## The native `SeedRooted` -/

/-- The native simulator's tile set is the installed inventory stock. -/
theorem native_tileSet (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder).simulator.tileSet
      = R5Platform.installedInventory.stock := rfl

/-- **`SeedRooted` for the native all-code data**, with `X = seedClosure` and
`K = presenter`.  Discharged here: classifier in `X`, temperature one, the receptor part
of `XEntryOnlyUp` and its `X` side (`x_side`), `SeedPortsClosed` (whole-seed exposure
`native_exposedOnlyPorts` and `xNoPortBelow`) and `SeedOnGate` (from the exposure).
The two remaining premises are the stock-free per-family label census
`ForeignLabelCensus` (item 2) and the runtime premise `LaunchOnGate` (BOARD I2, item 5);
see the module docstring. -/
theorem seedRooted_native (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))
    (hcensus : ForeignLabelCensus)
    (hlaunch : LaunchOnGate (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed
      scalePred decoder).simulator
      (presenter (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed
        scalePred decoder).simulator seedClosure)) :
    R5CommitLegal.SeedRooted
      (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder).simulator
      (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder).layout :=
  have hexp := native_exposedOnlyPorts code hcode hseed scalePred decoder
  R5SeedClosure.seedRooted_of_census _ _ seedClosure _
    (seedOf_native_in_closure code hcode hseed scalePred decoder)
    (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder).temperatureOne
    (xEntryOnlyUp_presenter _ _
      (xBondsOnlyUp_of_repaired_census _
        (native_tileSet code hcode hseed scalePred decoder) hcensus))
    (R5SeedPorts.seedPortsClosed_of_ports _ _ portP hexp (xNoPortBelow _))
    (seedOnGate_of_exposed _ portP _ (presenter_zDown _ _) hexp) hlaunch

end Tile.Section4.Round3.R5SeedRootedNative

#print axioms Tile.Section4.Round3.R5SeedRootedNative.sourceCentre_mem_seedFamily
#print axioms Tile.Section4.Round3.R5SeedRootedNative.seedOf_native_some
#print axioms Tile.Section4.Round3.R5SeedRootedNative.seedOf_native_in_closure
#print axioms Tile.Section4.Round3.R5SeedRootedNative.xEntryOnlyUp_presenter
#print axioms Tile.Section4.Round3.R5SeedRootedNative.seedOnGate_of_exposed
#print axioms Tile.Section4.Round3.R5SeedRootedNative.res_closed
#print axioms Tile.Section4.Round3.R5SeedRootedNative.lane_closed
#print axioms Tile.Section4.Round3.R5SeedRootedNative.centre_closed
#print axioms Tile.Section4.Round3.R5SeedRootedNative.fullM_exposed
#print axioms Tile.Section4.Round3.R5SeedRootedNative.native_seed_eq
#print axioms Tile.Section4.Round3.R5SeedRootedNative.native_exposedOnlyPorts
#print axioms Tile.Section4.Round3.R5SeedRootedNative.xNoPortBelow
#print axioms Tile.Section4.Round3.R5SeedRootedNative.seed_side
#print axioms Tile.Section4.Round3.R5SeedRootedNative.drp_side
#print axioms Tile.Section4.Round3.R5SeedRootedNative.xBondsOnlyUp_of_census
#print axioms Tile.Section4.Round3.R5SeedRootedNative.native_tileSet
#print axioms Tile.Section4.Round3.R5SeedRootedNative.seedRooted_native

#print axioms Tile.Section4.Round3.R5SeedRootedNative.seamFork_not_XLabel
#print axioms Tile.Section4.Round3.R5SeedRootedNative.xBondsOnlyUp_of_repaired_census
