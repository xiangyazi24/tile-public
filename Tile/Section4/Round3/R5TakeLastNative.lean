/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5TakeLast
public import Tile.Section4.Round3.MacroSeedR5Program
public import Tile.Section4.Round3.R5NativeSeedFieldsAllCode

@[expose] public section


/-!
# `take_last` for the native all-code R5 data (A7 C3–C4; BOARD P9/P15, I2)

The field `take_last : R5CommitLegal.TakeLastPositional data.simulator data.layout` of
`R5Witness.R5Residuals` is worked here top-down for the concrete native data

  `ND code hcode hseed scalePred decoder = R5NativeSeedFieldsAllCode.nativeSeedData …`

(every valid singleton-seed code, every scale predecessor and decoder list): the platform
`R5Platform.platform` programmed with the emitted macroseed, the positional §7 layout on
`ReprR5.centerOff n` and the SELECT stations `R5SelectSites.station n`, and the native
decoder tables (`IsTake d k τ` is the source store write bit `1` of the installed source
index `sideIdx d`, independent of `k`; `native_isTake_iff`).

## The chain

```
TakeLastPositional (all producible states, omega limits included)
  ⇐ R5OmegaAdapters.takeLastPositional_of_finite           [proved, generic]
TakeLastPositionalFinite (finitely produced states)
  ⇐ takeLastFinite_of_enabledFinite                         [proved here, generic]
     ClaimBeforeSelectFinite ∧ InOrderScanFinite ∧ SeedTakeReady
SeedTakeReady for ND                                        [proved here: native_seedTakeReady]
```

and conversely (`enabledFinite_of_takeLast`, proved here, generic given `Separated`)
`TakeLastPositional` implies the two enabling premises.  So for the native data
(`takeLast_native_iff`)

  `take_last  ↔  ClaimBeforeSelectFinite ∧ InOrderScanFinite`.

This equivalence is stated deliberately: the two premises are **not** weaker
mathematics than `take_last`; they are its event-local (one attachment, finitely produced
`before`) form, with the seed base case and the omega limit removed.  What they still
contain is the I2 SELECT-dispatch fact, recorded below as open.

## What is proved here (unconditional, every `n`)

* `seedCell_ne_station`: no emitted macroseed cell (`MacroSeedR5Lane.seedCells`, any four
  words of length `L`, any seed block `p₀`) is a SELECT station cell of any block, side and
  in-range site.  Proof: in the centred frame of the seed block, a seed cell is `ρᵏ q`
  with `MacroSeedR5Lane.SideOK q`; a station cell of block `b` is `s + c·(b - p₀)` with
  `s` at depth `≥ 130` from all four faces and `s_z = 0` (`R5TakeLast.station_deep`,
  `commitNative_coords`).  Equal `z` forces `q_z = 0` (|q_z| ≤ 32 < c), so `q` is off the
  axis and `H < q_y ≤ H + 122`; the coordinate of `ρᵏ q` carrying `±q_y` then differs from
  the matching station coordinate by a nonzero amount of absolute value `≤ 2H - 8 < c`,
  so it is not a multiple of `c = 2H`.
* `native_seed_station_vacant`, `native_seedTakeReady`: hence the native seed holds no tile
  at any station cell, and `SeedTakeReady` holds vacuously.
* `takeLastFinite_of_enabledFinite`, `takeLast_of_enabledFinite`: the finite-state
  enabling reduction (premises only at finitely produced states, where the I2 world lives;
  strictly weaker hypotheses than `R5TakeLast.takeLast_of_enabled`, which asks them at
  every producible state).
* `enabledFinite_of_takeLast`: the converse.
* `takeLast_native`, `takeLast_native_iff`: the headline for `ND`.

## Open (exact statements are `ClaimBeforeSelectFinite`, `InOrderScanFinite` at `ND`)

1. **C3, claim before SELECT** (`ClaimBeforeSelectFinite (ND …).simulator (ND …).layout`):
   in every finitely produced state of the native simulator, if a tile `τ` whose up face
   carries the frame-`d` SELECT store label with written bit `1` is attachable at the
   station cell of `(b, d, k)`, `k < 4n²`, then the centre cell of `b` is occupied.
2. **C4/C5, in-order scan** (`InOrderScanFinite …`): in the same situation, if the centre
   tile gates side `d` (`R5CommonDecoder.sideOf σ = some d`), every station `j < k` of
   `(b, d)` is occupied.

Both quantify over *every* platform tile with that label (any family) and every block, so
they contain C6 (no foreign take-type writes at station cells).  Cross-block foreign writers
are already excluded geometrically (`R5TakeLast.station_not_cross`); different sides of one
block use different cells (`R5TakeLast.station_ne_station_side`) and different frame
labels.  What remains needs (a) a label classification of the platform stock: every
`R5Platform.platform` tile satisfying `SourceWrite d true` is a SELECT commit tile of a BF
table of side `d` (the converse of `R5NativeSelectClassifier.commitTile_mem_source`;
generator ABI, P4/P9 finite bundle, not provable here without evaluating the stock), and
(b) the I2 world/window fact that every attachable SELECT commit tile at a station cell of
a finitely produced state belongs to a running `(b, d)` SELECT job that was launched by
the side-`d` claim and is at an `along` phase of its declared pass
(`R5SelectTakeAll.SelectJobFact` plus the window transport identifying
`R5SelectSites.station n d k` of block `b` with the driver commit cell of `siteBit`;
`select_of_jobFact` then gives the scan prefix).  Neither is false for the native data as
far as checked: the seed is clean (proved here), and the physical SELECT pass writes its
commit cells strictly in site order (`R5SelectScan.scan_prefix`).

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated tables.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5TakeLastNative

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.Round3.CommitDecoder
open Tile.Section4.U4

/-! ## 1. Finite-state enabling premises and the generic reduction -/

section Generic

variable {SL : Type} [DecidableEq SL] {scale : ℕ+} {Side : Type} {code : CanonicalTargetCode 2}
  (S : System 3 SL)
  (Lp : CommitLayout (Blocks.Offset 3 scale) (TileType 3 (GluePort SL)) Side
    (TileType 2 (GluePort code.Label)))

/-- **C3 at finitely produced states**: an attachable take-type tile at the in-range
station of `(b, d, k)` finds the centre of `b` occupied. -/
def ClaimBeforeSelectFinite : Prop :=
  ∀ x : S.State, S.FiniteProduces S.seedState x →
    ∀ (b : Position 3) (d : Side) (k : ℕ) (τ : TileType 3 (GluePort SL)),
      k < Lp.entryCount d → Lp.IsTake d k τ →
        S.CanAttach x (Blocks.cellOf scale b (Lp.station d k)) τ →
          ∃ σ, x.1 (Blocks.cellOf scale b Lp.center) = some σ

/-- **C4/C5 at finitely produced states**: an attachable take-type tile at the in-range
station of `(b, d, k)`, behind a centre gating `d`, finds every earlier station of `(b, d)`
occupied. -/
def InOrderScanFinite : Prop :=
  ∀ x : S.State, S.FiniteProduces S.seedState x →
    ∀ (b : Position 3) (d : Side) (k : ℕ) (τ σ : TileType 3 (GluePort SL)),
      k < Lp.entryCount d → Lp.IsTake d k τ →
        S.CanAttach x (Blocks.cellOf scale b (Lp.station d k)) τ →
          x.1 (Blocks.cellOf scale b Lp.center) = some σ → Lp.sideOf σ = some d →
            ∀ j < k, ∃ ρ, x.1 (Blocks.cellOf scale b (Lp.station d j)) = some ρ

/-- **The converse**: `take_last` implies both finite enabling premises, given layout
separation.  Attach the take; `take_last` at the resulting producible state reads the
centre and the earlier stations, which are cells other than the take's station and so
were already occupied before it. -/
theorem enabledFinite_of_takeLast (hsep : R5CommitLegal.Separated Lp)
    (h : R5CommitLegal.TakeLastPositional S Lp) :
    ClaimBeforeSelectFinite S Lp ∧ InOrderScanFinite S Lp := by
  have after_take : ∀ (x : S.State), S.FiniteProduces S.seedState x →
      ∀ (b : Position 3) (d : Side) (k : ℕ) (τ : TileType 3 (GluePort SL)),
        k < Lp.entryCount d → Lp.IsTake d k τ →
        ∀ hcan : S.CanAttach x (Blocks.cellOf scale b (Lp.station d k)) τ,
          (∃ σ, Blocks.extract scale
              (S.attachState x (Blocks.cellOf scale b (Lp.station d k)) τ hcan).1 b
              Lp.center = some σ) ∧
          ∀ σ, Blocks.extract scale
              (S.attachState x (Blocks.cellOf scale b (Lp.station d k)) τ hcan).1 b
              Lp.center = some σ → Lp.sideOf σ = some d →
            ∀ j < k, ∃ ρ, Blocks.extract scale
              (S.attachState x (Blocks.cellOf scale b (Lp.station d k)) τ hcan).1 b
              (Lp.station d j) = some ρ := by
    intro x hx b d k τ hk ht hcan
    refine h _ (producible_attachState hcan (System.FiniteProduces.toProduces S hx))
      b d k τ hk ?_ ht
    show (S.attachState x (Blocks.cellOf scale b (Lp.station d k)) τ hcan).1
      (Blocks.cellOf scale b (Lp.station d k)) = some τ
    rw [S.attachState_val, Configuration.place_same]
  have hcen : ∀ (b : Position 3) (d : Side) (k : ℕ), k < Lp.entryCount d →
      Blocks.cellOf scale b Lp.center ≠ Blocks.cellOf scale b (Lp.station d k) := by
    intro b d k hk heq
    exact hsep.station_ne_center d k hk (Blocks.cellOf_injective scale b heq).symm
  refine ⟨?_, ?_⟩
  · intro x hx b d k τ hk ht hcan
    obtain ⟨⟨σ, hσ⟩, -⟩ := after_take x hx b d k τ hk ht hcan
    have hσ' : (S.attachState x (Blocks.cellOf scale b (Lp.station d k)) τ hcan).1
        (Blocks.cellOf scale b Lp.center) = some σ := hσ
    rw [S.attachState_val, Configuration.place_of_ne _ _ (hcen b d k hk)] at hσ'
    exact ⟨σ, hσ'⟩
  · intro x hx b d k τ σ hk ht hcan hσ hd j hj
    obtain ⟨-, hrest⟩ := after_take x hx b d k τ hk ht hcan
    have hσa : Blocks.extract scale
        (S.attachState x (Blocks.cellOf scale b (Lp.station d k)) τ hcan).1 b
        Lp.center = some σ := by
      show (S.attachState x (Blocks.cellOf scale b (Lp.station d k)) τ hcan).1
        (Blocks.cellOf scale b Lp.center) = some σ
      rw [S.attachState_val, Configuration.place_of_ne _ _ (hcen b d k hk)]
      exact hσ
    obtain ⟨ρ, hρ⟩ := hrest σ hσa hd j hj
    have hne : Blocks.cellOf scale b (Lp.station d j) ≠
        Blocks.cellOf scale b (Lp.station d k) := by
      intro heq
      exact hsep.station_ne_station d j k hj hk (Blocks.cellOf_injective scale b heq)
    have hρ' : (S.attachState x (Blocks.cellOf scale b (Lp.station d k)) τ hcan).1
        (Blocks.cellOf scale b (Lp.station d j)) = some ρ := hρ
    rw [S.attachState_val, Configuration.place_of_ne _ _ hne] at hρ'
    exact ⟨ρ, hρ'⟩

end Generic

/-! ## 2. No macroseed cell is a SELECT station cell, every `n` -/

section SeedGeometry

open Tile.Section4.Round3.R5SelectSites (rotQn commitNative siteCount station)
open Tile.Section4.Round3.MacroSeedR5Census (rho)

/-- An integer multiple of `c > 0` strictly between `-c` and `c` is zero. -/
theorem int_mul_small {x c v : ℤ} (hc : 0 < c) (h : x = c * v) (h1 : -c < x) (h2 : x < c) :
    x = 0 := by
  rcases lt_trichotomy v 0 with hv | hv | hv
  · have hv' : v ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left hv' hc.le
    exfalso; linarith
  · subst hv
    simpa using h
  · have hv' : 1 ≤ v := by omega
    have := mul_le_mul_of_nonneg_left hv' hc.le
    exfalso; linarith

/-- The two lateral coordinates of a quarter turn `ρᵏ q` of `comp.rot_vec`. -/
theorem rho_cases (k : Fin 4) (q : Position 3) :
    (rho k q 0 = q 0 ∧ rho k q 1 = q 1) ∨ (rho k q 0 = -q 1 ∧ rho k q 1 = q 0) ∨
      (rho k q 0 = -q 0 ∧ rho k q 1 = -q 1) ∨ (rho k q 0 = q 1 ∧ rho k q 1 = -q 0) := by
  fin_cases k
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- **No emitted macroseed cell is a SELECT station cell**, for every `n`, every seed
block `p₀`, every block `b`, side `d` and in-range site `k`, and any four words of length
`L`.  See the module docstring for the arithmetic. -/
theorem seedCell_ne_station (n : ℕ) {words : Fin 4 → List Bool}
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n) (p₀ b : Position 3)
    {r : Position 3} (hr : r ∈ MacroSeedR5Lane.seedCells n words) (d : Fin 4) {k : ℕ}
    (hk : k < siteCount n) :
    RetentionR5Commit.at_ n p₀ (r 0, r 1, r 2) ≠
      Blocks.cellOf (ReprR5.blockScale n) b (station n d k) := by
  intro h
  have h1 := R5ServiceModel.centred_at n p₀ (r 0, r 1, r 2)
  have h2 := R5TakeLast.station_centred n b d k hk
  rw [h] at h1
  have hdeep := R5TakeLast.station_deep n d k hk
  have hz : rotQn d (commitNative n k) 2 = 0 := by
    rw [R5SelectSites.rotQn_z]; exact (R5TakeLast.commitNative_coords n k hk).2.1
  have hc := R5SelectSites.scale_eq_two_half n
  have hH := RetentionR5Commit.half_ge n
  obtain ⟨k', q, rfl, -, -, -, hy1, hz0, hz1, hax, -⟩ :=
    MacroSeedR5Lane.seedCells_sideOK n hlen hr
  simp only [R5ServiceModel.centred, Prod.mk.injEq] at h1 h2
  obtain ⟨e0, e1, e2⟩ := h1
  obtain ⟨f0, f1, f2⟩ := h2
  generalize Blocks.cellOf (ReprR5.blockScale n) b (station n d k) = P at e0 e1 e2 f0 f1 f2
  generalize rotQn d (commitNative n k) = s at hdeep hz f0 f1 f2
  generalize Blocks.scaleInt (ReprR5.blockScale n) = c at hc e0 e1 e2 f0 f1 f2
  have d0 : rho k' q 0 - s 0 = c * (b 0 - p₀ 0) := by rw [mul_sub]; linarith
  have d1 : rho k' q 1 - s 1 = c * (b 1 - p₀ 1) := by rw [mul_sub]; linarith
  have d2 : rho k' q 2 - s 2 = c * (b 2 - p₀ 2) := by rw [mul_sub]; linarith
  have hcpos : 0 < c := by omega
  have bad : ∀ x v : ℤ, x = c * v → -c < x → x < c → x ≠ 0 → False :=
    fun x v hxv ha hb hne => hne (int_mul_small hcpos hxv ha hb)
  -- equal heights force the seed cell into the plane `z = 0`, hence off the axis
  rw [MacroSeedR5Census.rho_z, hz] at d2
  have hq2 : q 2 = 0 := by
    by_contra hne
    exact bad _ _ d2 (by omega) (by omega) (by omega)
  have hq1 : ReprR5.halfScale n < q 1 := by
    by_contra hle
    rw [not_lt] at hle
    have := (hax hle).2
    omega
  obtain ⟨g0, g1, g2, g3⟩ := hdeep
  rcases rho_cases k' q with ⟨-, r1⟩ | ⟨r0, -⟩ | ⟨-, r1⟩ | ⟨r0, -⟩
  · rw [r1] at d1; exact bad _ _ d1 (by omega) (by omega) (by omega)
  · rw [r0] at d0; exact bad _ _ d0 (by omega) (by omega) (by omega)
  · rw [r1] at d1; exact bad _ _ d1 (by omega) (by omega) (by omega)
  · rw [r0] at d0; exact bad _ _ d0 (by omega) (by omega) (by omega)

end SeedGeometry

/-! ## 3. The native all-code data -/

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

/-- The native all-code R5 data (`R5NativeSeedFieldsAllCode.nativeSeedData`). -/
noncomputable abbrev ND : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode :=
  R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder

/-- The native take classifier is the source store write bit `1` of the installed source
index `sideIdx d` (frame `cbpFrameIndex (sideIdx d) = d`, §0c.1), for every site index `k`. -/
theorem native_isTake_iff (d : Fin 4) (k : ℕ) (τ : TileType 3 (GluePort String)) :
    (ND code hcode hseed scalePred decoder).layout.IsTake d k τ ↔
      R5CommonSelectSourceDecoder.SourceWrite (MacroSeedR5Lane.sideIdx d) true τ :=
  Iff.rfl

/-- The native layout's stations are the R5 SELECT commit cells. -/
theorem native_station (d : Fin 4) (k : ℕ) :
    (ND code hcode hseed scalePred decoder).layout.station d k =
      R5SelectSites.station code.tiles.length d k :=
  rfl

/-- The native layout's centre is the race centre `ReprR5.centerOff n`. -/
theorem native_center :
    (ND code hcode hseed scalePred decoder).layout.center =
      ReprR5.centerOff code.tiles.length :=
  rfl

/-- The native program's seed list is the emitted R5 seed list of the singleton input. -/
theorem native_program_seed :
    (ND code hcode hseed scalePred decoder).program.seed =
      MacroSeedR5Program.r5SeedList code.tiles.length
        ((R5CodeBuilderSeedInput.ofSingleton code hseed).entry.1.decode 2)
        ((R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
        ((R5CodeBuilderSeedInput.ofSingleton code hseed).words hcode)
        (MacroSeedR5Valid.r5Tid R5Platform.tileIndex R5SeedInventory.runtimeLabel
          code.tiles.length ((R5CodeBuilderSeedInput.ofSingleton code hseed).entry.1.decode 2)
          ((R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
          ((R5CodeBuilderSeedInput.ofSingleton code hseed).words hcode)
          MacroSeedR5Program.centreRel)
        (MacroSeedR5Valid.r5Tid R5Platform.tileIndex R5SeedInventory.runtimeLabel
          code.tiles.length ((R5CodeBuilderSeedInput.ofSingleton code hseed).entry.1.decode 2)
          ((R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode)
          ((R5CodeBuilderSeedInput.ofSingleton code hseed).words hcode)) :=
  rfl

/-- **The native seed holds no tile at any SELECT station cell** of any block, side and
in-range site. -/
theorem native_seed_station_vacant (b : Position 3) (d : Fin 4) {k : ℕ}
    (hk : k < R5SelectSites.siteCount code.tiles.length) :
    (ND code hcode hseed scalePred decoder).simulator.seed
        (Blocks.cellOf (ReprR5.blockScale code.tiles.length) b
          (R5SelectSites.station code.tiles.length d k)) = none := by
  have hcells := MacroSeedR5Program.seedCellsAt_r5 (ND code hcode hseed scalePred decoder)
    (native_program_seed code hcode hseed scalePred decoder)
  by_contra hne
  obtain ⟨r, hr, hp⟩ := hcells
    (Blocks.cellOf (ReprR5.blockScale code.tiles.length) b
      (R5SelectSites.station code.tiles.length d k)) hne
  exact seedCell_ne_station code.tiles.length
    ((R5CodeBuilderSeedInput.ofSingleton code hseed).words_length hcode) _ b hr d hk hp.symm

/-- **`SeedTakeReady` for the native data**, vacuously: the seed has no station tile. -/
theorem native_seedTakeReady :
    R5TakeLast.SeedTakeReady (ND code hcode hseed scalePred decoder).simulator
      (ND code hcode hseed scalePred decoder).layout := by
  intro b d k τ hk _ hτ
  exfalso
  have hτ' : (ND code hcode hseed scalePred decoder).simulator.seed
      (Blocks.cellOf (ReprR5.blockScale code.tiles.length) b
        (R5SelectSites.station code.tiles.length d k)) = some τ := hτ
  rw [native_seed_station_vacant code hcode hseed scalePred decoder b d hk] at hτ'
  exact absurd hτ' (by simp)

end Native

end Tile.Section4.Round3.R5TakeLastNative

#print axioms Tile.Section4.Round3.R5TakeLastNative.enabledFinite_of_takeLast
#print axioms Tile.Section4.Round3.R5TakeLastNative.seedCell_ne_station
#print axioms Tile.Section4.Round3.R5TakeLastNative.native_seed_station_vacant
#print axioms Tile.Section4.Round3.R5TakeLastNative.native_seedTakeReady