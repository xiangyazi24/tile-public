/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SeedRooted
public import Tile.Section4.Round3.R5CommitLegal
public import Tile.ATAM.EnvFromProvenance

@[expose] public section


/-!
# SeedRooted from the seed-family entry census and `LaunchOnGate` (BOARD P13/P15, I2)

`X` is the class of seed-family tile types (`SEED ∪ DRP ∪ DRP_F1..3` on the U4-R5-v6
union), `K` the class of non-`X` types that present an `X`-receptor label (the census:
exactly the four rotated Q6SER first `R1_LU`, on their `−z` face).  The derivation:

* `xRooted` (**no seed-family tile ever attaches**): at temperature one, an `X` tile
  attaching at `q` has a positive bond to a neighbour `ν` at `q + e.step`.
  - `ν ∉ X`: by `XEntryOnlyUp`, `ν ∈ K` and `e = up`, so `q = below (q + up)`; by
    `below_occupied_of_launch` (`LaunchOnGate`) that cell is occupied, contradicting
    vacancy of `q`.
  - `ν ∈ X`: by induction `ν` is the seed's tile there and `q` is vacant in the seed;
    `SeedPortsClosed` says no `X` type bonds into a seed-vacant cell.
  So in every producible state (finite, or limit via `finite_window`) every `X` tile is
  the seed's tile at its cell.
* `seedRooted_of_census`: if every seed-classified type is in `X` (`SeedOfInX`, the
  decoder table: all 63 `SEEDC` keys are `SEED`-family keys), then
  `R5CommitLegal.SeedRooted` holds.

The SEEDC closure of the census (2815 of 5091 `X` keys, all 63 `SEEDC`, reachable from the
entry presentation) is not used: `xRooted` is stronger, it rules out every `X` attachment.
The closure only shows that `LaunchOnGate` cannot be dropped.

## Named premises

* `XEntryOnlyUp S X K` (stock census, `seedc-census2.json` part C): every positive bond
  between an `X` type and a non-`X` type of the tile set is a `K` type sitting on the
  `+z` side of the `X` type.  A statement over all 7,062,708 union types; the platform
  is a parameter of `R5Witness`, so it is a Python census, not a kernel check.
* `SeedPortsClosed S X` (seed geometry): no `X` type bonds to a seed tile from a
  seed-vacant cell (census part B, n = 1, 2, 3).
* `SeedOnGate S K`: the seed carries no `K` tile without its `−z` cell.
* `LaunchOnGate S K` (**BOARD I2**, the single runtime premise): every enabled `K`
  placement at a producible state finds its `−z` cell occupied; in the service model,
  dispatch at `readerCell` after the gate transaction (`R5SeedRooted`).
* `S.temperature = 1`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SeedClosure

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.R5SeedRooted

variable {SL : Type} [DecidableEq SL]

/-- The upward face, `+z`. -/
def up : Direction 3 := ⟨2, .positive⟩

theorem below_translate_up (q : Position 3) : below (Position.translate up.step q) = q := by
  funext k
  fin_cases k <;>
    simp [below, zDown, up, Position.translate, Direction.step, AxisSign.coefficient]

/-- **Entry census**: an `X` type bonds to a non-`X` type only when that type is in `K`
and sits on its `+z` side. -/
def XEntryOnlyUp (S : System 3 SL) (X K : TileType 3 (GluePort SL) → Prop) : Prop :=
  ∀ (u t : TileType 3 (GluePort SL)) (e : Direction 3),
    u ∈ S.tileSet → X u → t ∈ S.tileSet → ¬ X t →
      0 < bondStrength S.glue.interactionLaw u t e → K t ∧ e = up

/-- **Seed ports admit no seed-family type.** -/
def SeedPortsClosed (S : System 3 SL) (X : TileType 3 (GluePort SL) → Prop) : Prop :=
  ∀ (q : Position 3) (e : Direction 3) (u t : TileType 3 (GluePort SL)),
    u ∈ S.tileSet → X u → S.seed q = none →
      S.seed (Position.translate e.step q) = some t →
        bondStrength S.glue.interactionLaw u t e = 0

/-- **No seed-family tile ever attaches**: in every producible state an `X` tile is the
seed's tile at its cell. -/
theorem xRooted (S : System 3 SL) (X K : TileType 3 (GluePort SL) → Prop)
    (htemp : S.temperature = 1) (hentry : XEntryOnlyUp S X K)
    (hports : SeedPortsClosed S X) (hseedK : SeedOnGate S K) (hlaunch : LaunchOnGate S K)
    {st : S.State} (hst : S.Producible st) (p : Position 3)
    (τ : TileType 3 (GluePort SL)) (hp : st.1 p = some τ) (hX : X τ) :
    S.seed p = some τ := by
  have key : ∀ y : S.State, S.FiniteProduces S.seedState y →
      ∀ (q : Position 3) (σ : TileType 3 (GluePort SL)),
        y.1 q = some σ → X σ → S.seed q = some σ := by
    intro y hy
    change Relation.ReflTransGen S.OneStep S.seedState y at hy
    induction hy with
    | refl => intro q σ hq _; exact hq
    | @tail a c ha hac ih =>
        obtain ⟨r, t, hcan, rfl⟩ := (S.oneStep_iff_exists_canAttach a c).1 hac
        have haprod : S.Producible a := System.FiniteProduces.toProduces S ha
        intro q σ hq hσ
        rw [S.attachState_val] at hq
        by_cases hqr : q = r
        · subst hqr
          rw [Configuration.place_same] at hq
          cases hq
          exfalso
          have hen : EnabledAt 1 S.glue.interactionLaw a.1 q t := by
            simpa only [htemp] using hcan.2
          obtain ⟨hvac, e, hsup⟩ := (enabledAt_one_iff _ _ _ _).1 hen
          obtain ⟨ν, hν⟩ := exists_neighbor_of_contribution_pos hsup
          have hbond : 0 < bondStrength S.glue.interactionLaw t ν e := by
            have := hsup
            unfold SupportingSide contribution at this
            rw [hν] at this
            exact this
          have hνset : ν ∈ S.tileSet := a.2.1 _ _ hν
          by_cases hXν : X ν
          · have hs := ih _ ν hν hXν
            have hsq : S.seed q = none := by
              by_contra hne
              obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
              have := EnvFromProvenance.seed_isSubconfiguration haprod q w hw
              rw [show a.1 q = none from hvac] at this
              exact Option.some_ne_none w this.symm
            have h0 := hports q e t ν hcan.1 hσ hsq hs
            omega
          · obtain ⟨hK, rfl⟩ := hentry t ν e hcan.1 hσ hνset hXν hbond
            have hocc := below_occupied_of_launch S K hseedK hlaunch haprod _ ν hν hK
            rw [below_translate_up] at hocc
            exact hocc hvac
        · rw [Configuration.place_of_ne _ _ hqr] at hq
          exact ih q σ hq hσ
  obtain ⟨fin, hfin, -, hagree⟩ := S.finite_window {p} hst
  exact key fin hfin p τ (by rw [hagree p (by simp)]; exact hp) hX

/-! ## SeedRooted -/

section Rooted

open Tile.Simulation
open Tile.Section4.Round3.CommitDecoder

variable {scale : ℕ+} {Side : Type} {code : CanonicalTargetCode 2}

/-- **SeedRooted from the census.** Every seed-classified type is in `X` (the decoder
table), so a seed-classified tile at a decoder centre is the seed's own tile. -/
theorem seedRooted_of_census (S : System 3 SL)
    (L : CommitLayout (Blocks.Offset 3 scale) (TileType 3 (GluePort SL)) Side
      (TileType 2 (GluePort code.Label)))
    (X K : TileType 3 (GluePort SL) → Prop)
    (hXseed : ∀ τ t, L.seedOf τ = some t → X τ)
    (htemp : S.temperature = 1) (hentry : XEntryOnlyUp S X K)
    (hports : SeedPortsClosed S X) (hseedK : SeedOnGate S K) (hlaunch : LaunchOnGate S K) :
    R5CommitLegal.SeedRooted S L :=
  fun _ hst p τ t _ hp hs =>
    xRooted S X K htemp hentry hports hseedK hlaunch hst p τ hp (hXseed τ t hs)

end Rooted

end Tile.Section4.Round3.R5SeedClosure

#print axioms Tile.Section4.Round3.R5SeedClosure.below_translate_up
#print axioms Tile.Section4.Round3.R5SeedClosure.xRooted
#print axioms Tile.Section4.Round3.R5SeedClosure.seedRooted_of_census
