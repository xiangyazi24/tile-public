/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.EastSpans
import Tile.MRW20.Count.Cone

/-!
# MRW20 Theorem 4.6 with its printed constant (rows 45, 45a, 45d, 45e, 45g, 45h)

MRW20 PLAN v10 §2 row **45** (Theorem 4.6, mrw. 2605–2844), repaired count P2 G3
(`plans/mrw20/rounds/r02-pro.md:876–990`; S10, S14, S15, S46, S47; X6, X7).

* Statement shape: the one consumed by node 37 (`Theorem46 Label`, branch `lean/mrw20-sl4`,
  `Tile/MRW20/Main.lean`): temperature one, `P` producible, every other node of `P` strictly
  west of `P.last`, and `K = theorem46Bound |T| |σ| ≤ x(P.last) − x(q)` for every seed cell
  `q` ⇒ `Pumpable S P ∨ FragilePath S P`.  The only extra parameter is the Lemma 3.1
  interface `shieldLemma`.
* Row 45a (normalisation, S10): no translation; columns are read relative to a westernmost
  tile `x_lo` of `σ ∪ asm(P)`; the unique easternmost last tile is the hypothesis.
* Row 42 input: `lemma_4_3` at that westernmost tile gives the first nonexceptional column
  `a ≤ x_lo + |T| + |σ|` and east spans on every good column.
* Rows 45b/45c/45f–45h: `cone_count` (Count/Cone) on the classes
  `(orientation, east glue type)` and heights of the chosen spans: either Lemma 4.5 applies
  (class repeat), or some first occurrence is tall (Case 1).
* Row 45d, Case 1a (`case1a_core`, P2 G3.3, S46): `Q` = prefix through the north glue of the
  tall up span; more than `t(x_c + 1)` good columns of `Q` east of `a`; two of one east glue
  type at distance `≥ x_c + 1`; a shield of `Q` (Lemma 3.1 at `Q`, lifted to `P`).
* Row 45e, Case 1b (`case1b_core`, `case1b_east`, P2 G3.4, S47, X7): the tall span reaches
  `D = 2t(X′ + 2) + s + 1` beyond the seed rows; `Q′` = shortest prefix reaching it; the
  rotation `rot` (north ↦ east) turns `Q′` into a path with a unique easternmost last tile;
  Lemma 4.3 (= Corollary 4.4 in rotated form) on `rot Q′`; the `(type, signed width)`
  signatures (`t(2W + 1)` of them, zero width only up) are fewer than the good rows; Lemma 4.5
  on `rot Q′`.
* Orientation WLOG: a tall down span is a tall up span of the mirrored path (`vflip`).
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Transport2D LatticeTransport

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw}

/-! ## Helpers -/

theorem pumpableOrFragile_of_take {m : ℕ} (hm : 0 < m)
    (h : PumpableOrFragile S (P.take m hm)) : PumpableOrFragile S P :=
  h.imp (pumpable_of_take P hm) (fragilePath_of_take P hm)

theorem one_le_card_tileSet (hP : ProduciblePath S P) : 1 ≤ S.tileSet.card := by
  obtain ⟨parent, hanch⟩ := hP
  exact Finset.card_pos.mpr ⟨_, hanch.inventory _ P.head_mem⟩

/-- A path crosses every glue column between two of its tiles (east to west). -/
theorem path_crosses_rev {law : Model.InteractionLaw (GluePort Label)} (Q : TypedPath 2 law)
    {c : ℤ} : ∀ n a, a + n < Q.nodes.length →
    c < pathPos Q a 0 → pathPos Q (a + n) 0 ≤ c →
    ∃ b, b + 1 < Q.nodes.length ∧
      HorizontalAt (pathPos Q b, pathPos Q (b + 1)) c (pathPos Q b 1) := by
  intro n
  induction n with
  | zero => intro a _ h1 h2; simp only [Nat.add_zero] at h2; omega
  | succ n ih =>
    intro a ha h1 h2
    by_cases hb : c < pathPos Q (a + 1) 0
    · exact ih (a + 1) (by omega) hb (by rw [show a + 1 + n = a + (n + 1) by omega]; exact h2)
    · exact ⟨a, by omega,
        horizontalAt_of_cross (pathPos_adjacent Q (by omega)) (Or.inr ⟨by omega, by omega⟩)⟩

/-- The tile type of a span with two east glues is the east port of an inventory tile. -/
theorem spanType_mem (hP : ProduciblePath S P) {s n : ℕ} (hs : s + 1 < P.nodes.length)
    (hn : n + 1 < P.nodes.length) (hes : GluePoints P s east) (hen : GluePoints P n east) :
    spanType P s n ∈ S.tileSet.image (fun T => T east) := by
  classical
  obtain ⟨parent, hanch⟩ := hP
  have key : ∀ b, b + 1 < P.nodes.length → GluePoints P b east →
      glueType P b ∈ S.tileSet.image (fun T => T east) := by
    intro b hb he
    rw [glueType_of_east he]
    exact Finset.mem_image_of_mem _ (hanch.inventory _
      (by rw [pathNode_eq_getElem P (by omega)]; exact List.getElem_mem _))
  unfold spanType
  rcases le_total s n with h | h
  · rw [min_eq_left h]; exact key s hs hes
  · rw [min_eq_right h]; exact key n hn hen

/-- Both glues of an east span sit on one column. -/
theorem span_x_eq {s n : ℕ} (hS : IsSpan S P s n) (hes : GluePoints P s east)
    (hen : GluePoints P n east) : pathPos P n 0 = pathPos P s 0 := by
  have h3 := hS.2.2
  rw [glueMid_fst_of_east hes rfl, glueMid_fst_of_east hen rfl, glueColumn_of_east hes,
    glueColumn_of_east hen] at h3
  omega

/-- An east span of height zero is a single glue (so it is "up"). -/
theorem span_eq_of_height_zero {s n : ℕ} (hS : IsSpan S P s n) (hes : GluePoints P s east)
    (hen : GluePoints P n east) (h0 : spanHeight P s n = 0) : s = n := by
  apply pathPos_inj P (by have := hS.1.1; omega) (by have := hS.2.1.1; omega)
  have hx := span_x_eq hS hes hen
  unfold spanHeight at h0
  funext i
  fin_cases i
  · exact hx.symm
  · show pathPos P s 1 = pathPos P n 1
    omega

/-- The vertical extent of the seed is at most `|σ| − 1` (seed connectivity). -/
theorem seed_y_extent (S : System 2 Label) :
    ∃ m M : ℤ, (∀ q ∈ S.seed.support, m ≤ q 1 ∧ q 1 ≤ M) ∧
      M - m ≤ (S.seed.support.ncard : ℤ) - 1 := by
  classical
  set V0 := S.seed_finite.toFinset with hV0
  have hmem : ∀ x, x ∈ V0 ↔ x ∈ S.seed.support := fun x => Set.Finite.mem_toFinset _
  have hne : V0.Nonempty := by
    obtain ⟨q, hq⟩ := S.seed_isAssembly.nonempty
    exact ⟨q, (hmem q).2 hq⟩
  obtain ⟨a, ha, hamin⟩ := V0.exists_min_image (fun v => v 1) hne
  obtain ⟨b, hb, hbmax⟩ := V0.exists_max_image (fun v => v 1) hne
  have hconn : UnitConnected V0 := by
    intro x hx y hy
    have h := S.seed_isAssembly.connected ((hmem x).mp hx) ((hmem y).mp hy)
    clear hx hy
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact ih.tail ⟨(hmem _).mpr hab.1, (hmem _).mpr hab.2.1, hab.2.2⟩
  have hspan := coord_span_le V0 hconn 1 ha hb
  have hcard : (V0.card : ℤ) = S.seed.support.ncard := by
    rw [Set.ncard_eq_toFinset_card S.seed.support S.seed_finite]
  refine ⟨a 1, b 1, fun q hq => ⟨hamin q ((hmem q).2 hq), hbmax q ((hmem q).2 hq)⟩, ?_⟩
  rw [← hcard]
  exact hspan

theorem flip_pathPos_zero (a : ℕ) :
    pathPos (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) a 0 =
      pathPos P a 0 := by
  rw [pathPos_sys]; exact vflip_pos_zero _

theorem flip_pathPos_one (a : ℕ) :
    pathPos (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) a 1 =
      -pathPos P a 1 := by
  rw [pathPos_sys]; exact vflip_pos_one _

theorem flip_spanHeight (s n : ℕ) :
    spanHeight (vflip.path P : TypedPath 2 (vflip.system S).glue.interactionLaw) n s =
      spanHeight P s n := by
  unfold spanHeight
  rw [flip_pathPos_one, flip_pathPos_one]
  ring

theorem flip_card_tileSet : (vflip.system S).tileSet.card = S.tileSet.card :=
  LatticeSymmetry.card_tileSet_system vflip S

theorem flip_ncard_seed : (vflip.system S).seed.support.ncard = S.seed.support.ncard :=
  LatticeSymmetry.ncard_support vflip S.seed

/-! ## The rotation north ↦ east -/

/-- The rotation `(x, y) ↦ (y, −x)` (`d4 (3, false)`): north goes to east. -/
def rot : LatticeSymmetry 2 := LatticeSymmetry.d4 (3, false)

@[simp] theorem rot_pos_zero (p : Position 2) : rot.pos p 0 = p 1 := by
  simp [rot, LatticeSymmetry.d4, AxisSign.coefficient]

@[simp] theorem rot_pos_one (p : Position 2) : rot.pos p 1 = -p 0 := by
  simp [rot, LatticeSymmetry.d4, AxisSign.coefficient]

/-! ## Case 1a -/

/-- **Row 45d — Case 1a** (mrw. 2660–2712; P2 G3.3; S46).  `i0` is the south-visible east glue
on the first good column `x_lo + aR`; `nc` is the north-visible east glue of the tall span on
column `x_lo + xc`; `Q` = the prefix through `P_{nc+1}` reaches column `x_lo + X′ + 1`.  If
`t(xc + 1) + aR + s < X′` (from `case1a_reach`, `case1a_count`), then `Q` has a shield, so
`P` is pumpable or fragile. -/
theorem case1a_core (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) {x_lo : ℤ} {i0 nc aR xc X' : ℕ}
    (hv0 : GlueVisible S P i0 south) (he0 : GluePoints P i0 east)
    (hcol0 : pathPos P i0 0 = x_lo + aR) (hi0 : i0 ≤ nc)
    (hvn : GlueVisible S P nc north) (hen : GluePoints P nc east)
    (hcoln : pathPos P nc 0 = x_lo + xc)
    (hlo : ∀ b, b ≤ nc + 1 → x_lo ≤ pathPos P b 0)
    (hX : ∃ b, b ≤ nc + 1 ∧ pathPos P b 0 = x_lo + X' + 1)
    (hcount : S.tileSet.card * (xc + 1) + aR + S.seed.support.ncard < X') :
    PumpableOrFragile S P := by
  classical
  have hlenP : nc + 1 < P.nodes.length := hvn.1
  have hQm : 0 < nc + 2 := by omega
  have hPQ := hP.take (nc + 2) hQm
  obtain ⟨hEfin, hEc⟩ := exceptionalColumns_card hP
  obtain ⟨parent, hanch⟩ := hP
  apply pumpableOrFragile_of_take hQm
  set Q := P.take (nc + 2) hQm with hQ
  have hlenQ : Q.nodes.length = nc + 2 := by simp only [Q]; simp; omega
  have hpos : ∀ b, b < nc + 2 → pathPos Q b = pathPos P b := fun b hb =>
    pathPos_take P hQm hb (by omega)
  have hnodeQ : ∀ b, b < nc + 2 → pathNode Q b = pathNode P b := fun b hb =>
    pathNode_take P hQm hb (by omega)
  have hEQ : exceptionalColumns S Q = exceptionalColumns S P := by
    simp only [exceptionalColumns, anchorObstacles, Q, TypedPath.take_head]
  have hvnQ : GlueVisible S Q nc north := GlueVisible.take hvn hQm (by omega)
  have hv0Q : GlueVisible S Q i0 south := GlueVisible.take hv0 hQm (by omega)
  have he0Q : GluePoints Q i0 east := by
    rw [gluePoints_east_iff] at he0 ⊢
    rw [hpos i0 (by omega), hpos (i0 + 1) (by omega), hlenQ]
    exact ⟨by omega, he0.2.1, he0.2.2⟩
  have hlastQ : GlueVisible S Q (Q.nodes.length - 2) north := by
    rw [hlenQ, show nc + 2 - 2 = nc by omega]; exact hvnQ
  obtain ⟨bX, hbX, hbXpos⟩ := hX
  -- the good relative columns `aR < u ≤ X'`
  set G := (Finset.Ioc aR X').filter (fun u : ℕ => x_lo + (u : ℤ) ∉ exceptionalColumns S P)
    with hG
  have hGcard : S.tileSet.card * (xc + 1) < G.card := by
    have hsub : Finset.Ioc aR X' ⊆ G ∪ (Finset.Ioc aR X').filter
        (fun u : ℕ => x_lo + (u : ℤ) ∈ exceptionalColumns S P) := by
      intro u hu
      by_cases h : x_lo + (u : ℤ) ∈ exceptionalColumns S P
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, h⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : ((Finset.Ioc aR X').filter
        (fun u : ℕ => x_lo + (u : ℤ) ∈ exceptionalColumns S P)).card ≤ S.seed.support.ncard := by
      calc _ ≤ hEfin.toFinset.card :=
            Finset.card_le_card_of_injOn (fun u : ℕ => x_lo + (u : ℤ))
              (fun u hu => hEfin.mem_toFinset.2 (Finset.mem_filter.1 hu).2)
              (fun u _ v _ h => by simpa using h)
        _ = _ := (Set.ncard_eq_toFinset_card _ hEfin).symm
        _ ≤ _ := hEc
    rw [Nat.card_Ioc] at h1
    omega
  -- on each good column, the lowest crossing of `Q` is south-visible in `Q` and points east
  have hcolG : ∀ u ∈ G, ∃ g, GlueVisible S Q g south ∧ glueColumn Q g = x_lo + u ∧
      GluePoints Q g east := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
    rw [Finset.mem_Ioc] at hu1
    have hcr : ∃ b, b + 1 < Q.nodes.length ∧
        HorizontalAt (pathPos Q b, pathPos Q (b + 1)) (x_lo + u) (pathPos Q b 1) := by
      rcases Nat.lt_or_ge i0 bX with h | h
      · refine path_crosses Q (bX - i0) i0 (by rw [hlenQ]; omega)
          (by rw [hpos i0 (by omega)]; omega) ?_
        rw [show i0 + (bX - i0) = bX by omega, hpos bX (by omega)]; omega
      · refine path_crosses_rev Q (i0 - bX) bX (by rw [hlenQ]; omega)
          (by rw [hpos bX (by omega)]; omega) ?_
        rw [show bX + (i0 - bX) = i0 by omega, hpos i0 (by omega)]; omega
    obtain ⟨g, hgv, hgc⟩ :=
      exists_south_visible_on_column (P := Q) (by rw [hEQ]; exact hu2) hcr
    refine ⟨g, hgv, hgc, (lemma23_east S Q hlastQ hv0Q hgv he0Q ?_).2⟩
    rw [hpos i0 (by omega), hcol0]
    have : glueColumn Q g ≤ pathPos Q g 0 := min_le_left _ _
    omega
  choose! gg hgg using hcolG
  have hlab : ∀ u ∈ G, (pathNode Q (gg u)).2 east ∈ S.tileSet.image (fun T => T east) := by
    intro u hu
    have hlt := (hgg u hu).1.1
    rw [hlenQ] at hlt
    rw [hnodeQ _ (by omega)]
    exact Finset.mem_image_of_mem _ (hanch.inventory _
      (by rw [pathNode_eq_getElem P (by omega)]; exact List.getElem_mem _))
  obtain ⟨u, hu, v, hv, hlabuv, huv⟩ := exists_far_pair S.tileSet.card xc G
    (fun u => (pathNode Q (gg u)).2 east) _ Finset.card_image_le hlab hGcard
  obtain ⟨hvi, hci, hei⟩ := hgg u hu
  obtain ⟨hvj, hcj, hej⟩ := hgg v hv
  have hxi : pathPos Q (gg u) 0 = x_lo + u := by rw [← glueColumn_of_east hei]; exact hci
  have hxj : pathPos Q (gg v) 0 = x_lo + v := by rw [← glueColumn_of_east hej]; exact hcj
  have hij : gg u < gg v := (lemma23_east S Q hlastQ hvi hvj hei (by rw [hxi, hxj]; omega)).1
  have hjk : gg v ≤ nc := by have := hvj.1; rw [hlenQ] at this; omega
  have hnc : pathPos Q nc 0 = x_lo + xc := by rw [hpos nc (by omega)]; exact hcoln
  have hnc1 : pathPos Q (nc + 1) 0 = x_lo + xc + 1 := by
    rw [hpos _ (by omega)]
    have := ((gluePoints_east_iff P nc).1 hen).2.1
    omega
  have hshield : IsShield S Q (gg u) (gg v) nc :=
    { lt_ij := hij
      le_jk := hjk
      lt_len := by rw [hlenQ]; omega
      east_i := hei
      east_j := hej
      same_glue := hlabuv
      vis_i := hvi
      vis_j := hvj
      vis_k := hvnQ
      clear := by
        intro b _ hbk x hx hhit
        obtain ⟨k, hk0, hx1, -⟩ := hx
        rw [stepVector_north] at hx1
        simp only [shieldBase, glueMid, scale4Midpoint, Prod.fst_add, mul_zero,
          add_zero] at hx1
        rw [hnc, hnc1, hxi, hxj] at hx1
        have hsegx := hhit.1
        simp only [scale4Position] at hsegx
        have h1 := hlo b (by omega)
        have h2 := hlo (b + 1) (by omega)
        rw [← hpos b (by omega)] at h1
        rw [← hpos (b + 1) (by omega)] at h2
        omega }
  exact pumpableOrFragile_of_shield shieldLemma htemp hPQ hshield

/-! ## Case 1b -/

/-- **Row 45e — Case 1b in the rotated frame** (P2 G3.4; X7 D's count; S47).  `P` has a
unique easternmost last tile at `x ≥ M + D`, every exceptional column is `≤ M`, some seed tile
has `x ≤ M`, and all tiles of `P` have `y` in a window of width `W`.  If
`t(2W + 1) + t + s < D`, then `P` is pumpable or fragile: Lemma 4.3 gives east spans on the
`≥ D − t − s` columns `max(M + 1, a), …, M + D − 1`; their `(type, signed height)`
signatures number at most `t(2W + 1)` (height `0` forces `s = n`, i.e. "up"); two columns
share one, and Lemma 4.5 applies. -/
theorem case1b_east (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) (hlast : LastUniqueEast S P) {M y_lo : ℤ} {W D : ℕ}
    (hD : S.tileSet.card * (2 * W + 1) + S.tileSet.card + S.seed.support.ncard < D)
    (hE : ∀ c ∈ exceptionalColumns S P, c ≤ M)
    {q : Position 2} (hq : q ∈ S.seed.support) (hqM : q 0 ≤ M)
    (hreach : M + D ≤ P.last.1 0)
    (hheight : ∀ b, b < P.nodes.length → y_lo ≤ pathPos P b 1 ∧ pathPos P b 1 ≤ y_lo + W) :
    PumpableOrFragile S P := by
  classical
  have ht1 := one_le_card_tileSet hP
  rcases lemma_4_3 shieldLemma htemp hP hlast (Or.inl hq) with h | ⟨a, -, ha, -, hall⟩
  · exact h
  set G := Finset.Icc (max (M + 1) a) (M + D - 1) with hG
  have hgood : ∀ c ∈ G, ∃ sn : ℕ × ℕ, SpanOnColumn S P sn.1 sn.2 c ∧
      SpanPointsEast P sn.1 sn.2 := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    obtain ⟨s', n', h1, h2⟩ := hall c (by omega) (by omega)
      (fun hcE => by have := hE c hcE; omega)
    exact ⟨(s', n'), h1, h2⟩
  choose! f hf using hgood
  obtain ⟨sig, hsig⟩ : ∃ sig : ℤ → GluePort Label × ℤ, ∀ c, sig c =
      (spanType P (f c).1 (f c).2, if spanUp (f c).1 (f c).2 then spanHeight P (f c).1 (f c).2
        else -spanHeight P (f c).1 (f c).2) := ⟨_, fun c => rfl⟩
  set T := (S.tileSet.image (fun T => T east)) ×ˢ Finset.Icc (-(W : ℤ)) W with hT
  have hmaps : ∀ c ∈ G, sig c ∈ T := by
    intro c hc
    obtain ⟨⟨⟨hvs, hvn, -⟩, -⟩, hes, hen⟩ := hf c hc
    rw [hsig]
    refine Finset.mem_product.2 ⟨spanType_mem hP hvs.1 hvn.1 hes hen, ?_⟩
    have h1 := hheight _ (by have := hvs.1; omega : (f c).1 < P.nodes.length)
    have h2 := hheight _ (by have := hvn.1; omega : (f c).2 < P.nodes.length)
    rw [Finset.mem_Icc]
    unfold spanHeight
    split_ifs <;> constructor <;> omega
  have hTcard : T.card ≤ S.tileSet.card * (2 * W + 1) := by
    rw [Finset.card_product, Int.card_Icc]
    have e : ((W : ℤ) + 1 - -(W : ℤ)).toNat = 2 * W + 1 := by omega
    rw [e]
    exact Nat.mul_le_mul_right _ Finset.card_image_le
  have hGcard : S.tileSet.card * (2 * W + 1) < G.card := by
    rw [hG, Int.card_Icc]
    have := hq
    omega
  obtain ⟨c1, hc1, c2, hc2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (lt_of_le_of_lt hTcard hGcard) hmaps
  have key : ∀ c1 ∈ G, ∀ c2 ∈ G, c1 < c2 → sig c1 = sig c2 → PumpableOrFragile S P := by
    intro c1 hc1 c2 hc2 hlt heq
    obtain ⟨⟨hS1, hcol1⟩, hes1, hen1⟩ := hf c1 hc1
    obtain ⟨⟨hS2, hcol2⟩, hes2, hen2⟩ := hf c2 hc2
    rw [hsig, hsig] at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨htype, hh⟩ := heq
    have hn1 := hS1.height_nonneg
    have hn2 := hS2.height_nonneg
    have hz1 : spanHeight P (f c1).1 (f c1).2 = 0 → spanUp (f c1).1 (f c1).2 = true := fun h0 =>
      by rw [spanUp_eq_true_iff, span_eq_of_height_zero hS1 hes1 hen1 h0]
    have hz2 : spanHeight P (f c2).1 (f c2).2 = 0 → spanUp (f c2).1 (f c2).2 = true := fun h0 =>
      by rw [spanUp_eq_true_iff, span_eq_of_height_zero hS2 hes2 hen2 h0]
    have hup : spanUp (f c1).1 (f c1).2 = spanUp (f c2).1 (f c2).2 ∧
        spanHeight P (f c1).1 (f c1).2 = spanHeight P (f c2).1 (f c2).2 := by
      cases hu1 : spanUp (f c1).1 (f c1).2 <;> cases hu2 : spanUp (f c2).1 (f c2).2 <;>
        rw [hu1, hu2] at hh <;> simp only [Bool.false_eq_true, ↓reduceIte] at hh
      · exact ⟨rfl, by omega⟩
      · exfalso
        have h0 : spanHeight P (f c1).1 (f c1).2 = 0 := by omega
        rw [hz1 h0] at hu1; exact Bool.noConfusion hu1
      · exfalso
        have h0 : spanHeight P (f c2).1 (f c2).2 = 0 := by omega
        rw [hz2 h0] at hu2; exact Bool.noConfusion hu2
      · exact ⟨rfl, hh⟩
    refine lemma_4_5 shieldLemma htemp hP hlast hS1 hS2 ⟨hes1, hen1⟩ ⟨hes2, hen2⟩ ?_ ?_
      (le_of_eq hup.2)
    · unfold spanClass; rw [hup.1, htype]
    · rw [← glueColumn_of_east hes1, ← glueColumn_of_east hes2, hcol1, hcol2]; exact hlt
  rcases lt_or_gt_of_ne hne with h | h
  · exact key c1 hc1 c2 hc2 h heq
  · exact key c2 hc2 c1 hc1 h heq.symm

/-- **Row 45e — Case 1b** (mrw. 2713–2740; P2 G3.4).  If some tile `P_m` lies at least `D`
above every seed tile and `P_0 … P_m` stay in a column window of width `W`, with
`t(2W + 1) + t + s < D`, then `P` is pumpable or fragile.  `Q′` = shortest prefix reaching
`M + D` has a unique northernmost last tile; after `rot` it has a unique easternmost last
tile, the exceptional columns of `rot Q′` are rows `≤ M`, and `case1b_east` applies. -/
theorem case1b_core (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) {M x_lo : ℤ} {W m D : ℕ}
    (hD : S.tileSet.card * (2 * W + 1) + S.tileSet.card + S.seed.support.ncard < D)
    (hseedM : ∀ q ∈ S.seed.support, q 1 ≤ M) (hm : m < P.nodes.length)
    (hreach : M + D ≤ pathPos P m 1)
    (hwidth : ∀ b, b ≤ m → x_lo ≤ pathPos P b 0 ∧ pathPos P b 0 ≤ x_lo + W) :
    PumpableOrFragile S P := by
  classical
  obtain ⟨q0, hq0⟩ := S.seed_isAssembly.nonempty
  have hex : ∃ b, b < P.nodes.length ∧ M + D ≤ pathPos P b 1 := ⟨m, hm, hreach⟩
  obtain ⟨m0, ⟨hm0len, hm0y⟩, hm0m, hbelow⟩ : ∃ m0, (m0 < P.nodes.length ∧
      M + D ≤ pathPos P m0 1) ∧ m0 ≤ m ∧ ∀ b, b < m0 → pathPos P b 1 < M + D :=
    ⟨Nat.find hex, Nat.find_spec hex, Nat.find_min' hex ⟨hm, hreach⟩, fun b hb => by
      have h := Nat.find_min hex hb
      have hl := (Nat.find_spec hex).1
      push_neg at h
      exact h (by omega)⟩
  have hQm : 0 < m0 + 1 := Nat.succ_pos _
  obtain ⟨parent, hanch⟩ := hP
  have hPQ : ProduciblePath S (P.take (m0 + 1) hQm) := ProduciblePath.take ⟨parent, hanch⟩ _ hQm
  apply pumpableOrFragile_of_take hQm
  apply pumpableOrFragile_of_map rot
  have hlenQ : (P.take (m0 + 1) hQm).nodes.length = m0 + 1 := by simp; omega
  have hpos : ∀ b, b < m0 + 1 →
      pathPos (rot.path (P.take (m0 + 1) hQm) : TypedPath 2 (rot.system S).glue.interactionLaw)
        b = rot.pos (pathPos P b) := by
    intro b hb
    rw [pathPos_sys, pathPos_take P hQm hb (by omega)]
  have hlenR : (rot.path (P.take (m0 + 1) hQm) :
      TypedPath 2 (rot.system S).glue.interactionLaw).nodes.length = m0 + 1 := by
    rw [length_sys, hlenQ]
  have hlastR : (rot.path (P.take (m0 + 1) hQm) :
      TypedPath 2 (rot.system S).glue.interactionLaw).last.1 0 = pathPos P m0 1 := by
    rw [last_fst_eq, hlenR, Nat.add_sub_cancel, hpos m0 (by omega), rot_pos_zero]
  have hsupp : (rot.system S).seed.support = rot.pos '' S.seed.support :=
    rot.support_assembly S.seed
  have hDpos : 0 < D := by omega
  have hlastU : LastUniqueEast (rot.system S)
      (rot.path (P.take (m0 + 1) hQm) : TypedPath 2 (rot.system S).glue.interactionLaw) := by
    refine ⟨fun q hq => ?_, fun a ha => ?_⟩
    · rw [hsupp] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      rw [rot_pos_zero, hlastR]
      have := hseedM q' hq'
      omega
    · rw [hlenR] at ha
      rw [hpos a (by omega), rot_pos_zero, hlastR]
      exact lt_of_lt_of_le (hbelow a (by omega)) hm0y
  have hE : ∀ c ∈ exceptionalColumns (rot.system S)
      (rot.path (P.take (m0 + 1) hQm) : TypedPath 2 (rot.system S).glue.interactionLaw),
      c ≤ M := by
    intro c hc
    obtain ⟨⟨u, v⟩, hs, r, hh⟩ := hc
    simp only [HorizontalAt] at hh
    rcases hs with ⟨-, hu, hv⟩ | ⟨hu, -, hv⟩
    · rw [hsupp] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      simp only [rot_pos_zero] at hh
      have := hseedM u' hu'
      have := hseedM v' hv'
      omega
    · rw [hsupp] at hv
      obtain ⟨v', hv', rfl⟩ := hv
      have hu' : u = rot.pos P.head.1 := by
        have h := hu
        simp only at h
        rw [h, head_sys, TypedPath.take_head]
      subst hu'
      simp only [rot_pos_zero] at hh
      have hp := hseedM _ (parent_mem_seed hanch)
      have hhd := PositiveRouteStep.coord_le hanch.parent_step 1
      have := hseedM v' hv'
      omega
  refine case1b_east (S := rot.system S) shieldLemma htemp (producible_map rot hPQ) hlastU
    (M := M) (y_lo := -(x_lo + W)) (W := W) (D := D) ?_ hE (q := rot.pos q0)
    (by rw [hsupp]; exact ⟨q0, hq0, rfl⟩) (by rw [rot_pos_zero]; exact hseedM q0 hq0)
    (by rw [hlastR]; exact hm0y) ?_
  · rw [LatticeSymmetry.card_tileSet_system, LatticeSymmetry.system_seed,
      LatticeSymmetry.ncard_support]
    exact hD
  · intro b hb
    rw [hlenR] at hb
    rw [hpos b hb, rot_pos_one]
    have := hwidth b (by omega)
    omega

/-! ## Case 1 -/

/-- **Rows 45d/45e — Case 1 for an up span** (mrw. 2626–2740; P2 G3.2–G3.4).  `i0` is the
south-visible east glue on the first good column `x_lo + aR` (`aR ≤ t + s`), and `(sc, nc)`
an east up span on column `x_lo + xc ≥ x_lo + aR` with height `> 4t²(xc + 4s + 6)`.  Then `P`
is pumpable or fragile: Case 1a if the prefix `Q` through `P_{nc+1}` is wide
(`h < 4t(X′ + 2) + 3s + 1`), else Case 1b above or (mirrored) below the seed. -/
theorem case1_up (shieldLemma : ShieldLemmaStatement Label) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P) (hlast : LastUniqueEast S P) {x_lo : ℤ}
    (hlo : ∀ b, b < P.nodes.length → x_lo ≤ pathPos P b 0)
    {i0 sc nc aR xc : ℕ}
    (hv0 : GlueVisible S P i0 south) (he0 : GluePoints P i0 east)
    (hcol0 : pathPos P i0 0 = x_lo + aR)
    (haR : aR ≤ S.tileSet.card + S.seed.support.ncard) (haxc : aR ≤ xc)
    (hc : IsSpan S P sc nc) (hesc : GluePoints P sc east) (henc : GluePoints P nc east)
    (hcolc : pathPos P sc 0 = x_lo + xc) (hup : sc ≤ nc)
    (htall : 4 * S.tileSet.card ^ 2 * (xc + 4 * S.seed.support.ncard + 6) <
      (spanHeight P sc nc).toNat) :
    PumpableOrFragile S P := by
  classical
  set t := S.tileSet.card with ht
  set s := S.seed.support.ncard with hs
  have ht1 : 1 ≤ t := one_le_card_tileSet hP
  have hlenP : nc + 1 < P.nodes.length := hc.2.1.1
  have hcoln : pathPos P nc 0 = x_lo + xc := by rw [span_x_eq hc hesc henc, hcolc]
  have hi0 : i0 ≤ nc := by
    rcases Nat.lt_or_ge aR xc with h | h
    · have := (lemma23_east S P (hlast.last_visible_north (by omega)) hv0 hc.1 he0
        (by rw [hcol0, hcolc]; omega)).1
      omega
    · have : i0 = sc := south_column_ne hv0 hc.1 (by
        rw [glueMid_fst_of_east he0 rfl, glueMid_fst_of_east hesc rfl, glueColumn_of_east he0,
          glueColumn_of_east hesc, hcol0, hcolc]; omega)
      omega
  obtain ⟨bX, hbXmem, hbXmax⟩ :=
    (Finset.range (nc + 2)).exists_max_image (fun b => pathPos P b 0) ⟨0, by simp⟩
  rw [Finset.mem_range] at hbXmem
  have hnc1 : pathPos P (nc + 1) 0 = x_lo + xc + 1 := by
    have := ((gluePoints_east_iff P nc).1 henc).2.1
    omega
  have hXt : x_lo + xc + 1 ≤ pathPos P bX 0 := by
    rw [← hnc1]; exact hbXmax (nc + 1) (by simp)
  set X' := (pathPos P bX 0 - x_lo - 1).toNat with hX'
  have hX'eq : (X' : ℤ) = pathPos P bX 0 - x_lo - 1 := by omega
  have hhe : ((spanHeight P sc nc).toNat : ℤ) = spanHeight P sc nc :=
    Int.toNat_of_nonneg hc.height_nonneg
  by_cases hshort : (spanHeight P sc nc).toNat < 4 * t * (X' + 2) + 3 * s + 1
  · have hreach := case1a_reach t s xc _ X' ht1 htall hshort
    have hcnt := case1a_count t s xc aR X' haR hreach
    exact case1a_core shieldLemma htemp hP hv0 he0 hcol0 hi0 hc.2.1 henc hcoln
      (fun b hb => hlo b (by omega)) ⟨bX, by omega, by omega⟩ hcnt
  · push_neg at hshort
    obtain ⟨m, M, hseed, hmM⟩ := seed_y_extent S
    have hlong : (4 * t * (X' + 2) + 3 * s + 1 : ℤ) ≤ pathPos P nc 1 - pathPos P sc 1 := by
      have h1 : ((4 * t * (X' + 2) + 3 * s + 1 : ℕ) : ℤ) ≤
          ((spanHeight P sc nc).toNat : ℤ) := by exact_mod_cast hshort
      rw [hhe] at h1
      push_cast at h1
      exact h1
    have e1 : t * (2 * (X' + 1) + 1) = 2 * (t * X') + 3 * t := by ring
    have e2 : 2 * t * (X' + 2) = 2 * (t * X') + 4 * t := by ring
    have hDc : t * (2 * (X' + 1) + 1) + t + s < 2 * t * (X' + 2) + s + 1 := by
      rw [e1, e2]; omega
    rcases case1b_extreme t s X' m M (pathPos P sc 1) (pathPos P nc 1) hmM hlong with hN | hS
    · refine case1b_core shieldLemma htemp hP (M := M) (x_lo := x_lo) (W := X' + 1) (m := nc)
        (D := 2 * t * (X' + 2) + s + 1) hDc (fun q hq => (hseed q hq).2) (by omega) ?_ ?_
      · push_cast; linarith
      · intro b hb
        refine ⟨hlo b (by omega), ?_⟩
        have := hbXmax b (by simp; omega)
        push_cast
        omega
    · apply pumpableOrFragile_of_map vflip
      have hsupp : (vflip.system S).seed.support = vflip.pos '' S.seed.support :=
        vflip.support_assembly S.seed
      refine case1b_core (S := vflip.system S) (P := vflip.path P) shieldLemma htemp
        (producible_map vflip hP) (M := -m) (x_lo := x_lo) (W := X' + 1) (m := sc)
        (D := 2 * t * (X' + 2) + s + 1) ?_ ?_ (by rw [length_sys]; omega) ?_ ?_
      · rw [flip_card_tileSet, flip_ncard_seed]; exact hDc
      · intro q hq
        rw [hsupp] at hq
        obtain ⟨q', hq', rfl⟩ := hq
        rw [vflip_pos_one]
        have := (hseed q' hq').1
        omega
      · rw [flip_pathPos_one]; push_cast; linarith
      · intro b hb
        rw [flip_pathPos_zero]
        refine ⟨hlo b (by omega), ?_⟩
        have := hbXmax b (by simp; omega)
        push_cast
        omega

/-! ## Theorem 4.6 -/

/-- **Row 45 — Theorem 4.6** (mrw. 2605–2844; P2 G3 with the printed constant
`K = (4|T|)^(4|T|+1)(4|σ|+6)`), in the shape consumed by node 37 (`Theorem46 Label`).  Let
`P` be producible at temperature one, every other node of `P` strictly west of its last tile,
and the last tile at least `K` east of every seed tile.  Then `P` is pumpable or fragile.
The Lemma 3.1 interface `shieldLemma` is the only extra hypothesis. -/
theorem theorem_4_6_of_shieldLemma (shieldLemma : ShieldLemmaStatement Label) (S : System 2 Label)
    (P : TypedPath 2 S.glue.interactionLaw) (htemp : S.TemperatureOne)
    (hP : ProduciblePath S P)
    (heast : ∀ z ∈ P.nodes, z ≠ P.last → z.1 0 < P.last.1 0)
    (hfar : ∀ q ∈ S.seed.support,
      (theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) ≤ P.last.1 0 - q 0) :
    Pumpable S P ∨ FragilePath S P := by
  classical
  set t := S.tileSet.card with ht
  set s := S.seed.support.ncard with hs
  have ht1 : 1 ≤ t := one_le_card_tileSet hP
  have hK : t + s < theorem46Bound t s := by
    unfold theorem46Bound
    have h1 : 4 * t ≤ (4 * t) ^ (4 * t + 1) := Nat.le_self_pow (by omega) _
    have h2 : 4 * t * (4 * s + 6) ≤ (4 * t) ^ (4 * t + 1) * (4 * s + 6) :=
      Nat.mul_le_mul_right _ h1
    nlinarith
  -- the unique easternmost last tile (row 45a)
  have hlast : LastUniqueEast S P := by
    refine ⟨fun q hq => by have := hfar q hq; omega, fun a ha => ?_⟩
    have hmem : pathNode P a ∈ P.nodes := by
      rw [pathNode_eq_getElem P (by omega)]; exact List.getElem_mem _
    have hne : pathNode P a ≠ P.last := by
      intro h
      have h1 : pathPos P a = pathPos P (P.nodes.length - 1) := by
        rw [← last_fst_eq, ← h]; rfl
      have := pathPos_inj P (by omega) (by omega) h1
      omega
    exact heast _ hmem hne
  -- a westernmost tile of `σ ∪ asm(P)` (row 45a, relative coordinates)
  obtain ⟨q0, hq0⟩ := S.seed_isAssembly.nonempty
  set U : Finset (Position 2) :=
    S.seed_finite.toFinset ∪ (Finset.range P.nodes.length).image (pathPos P) with hU
  obtain ⟨qs, hqsU, hqsmin⟩ := U.exists_min_image (fun p => p 0)
    ⟨q0, Finset.mem_union_left _ (S.seed_finite.mem_toFinset.2 hq0)⟩
  have hqs : qs ∈ S.seed.support ∨ ∃ a, a < P.nodes.length ∧ pathPos P a = qs := by
    rcases Finset.mem_union.1 hqsU with h | h
    · exact Or.inl (S.seed_finite.mem_toFinset.1 h)
    · obtain ⟨a, ha, he⟩ := Finset.mem_image.1 h
      exact Or.inr ⟨a, Finset.mem_range.1 ha, he⟩
  have hlo : ∀ b, b < P.nodes.length → qs 0 ≤ pathPos P b 0 := fun b hb =>
    hqsmin _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hb)))
  have hlo0 : qs 0 ≤ q0 0 :=
    hqsmin _ (Finset.mem_union_left _ (S.seed_finite.mem_toFinset.2 hq0))
  have hfar0 := hfar q0 hq0
  -- Lemma 4.3 (row 42)
  rcases lemma_4_3 shieldLemma htemp hP hlast hqs with hPF | ⟨a, hla, ha, haE, hall⟩
  · exact hPF
  obtain ⟨hEfin, hEc⟩ := exceptionalColumns_card hP
  -- relative frame
  set aR := (a - qs 0).toNat with haRdef
  set XR := (P.last.1 0 - 1 - qs 0).toNat with hXRdef
  set ER : Finset ℕ := hEfin.toFinset.image (fun c => (c - qs 0).toNat) with hERdef
  have hERc : ER.card ≤ s := Finset.card_image_le.trans
    (by rw [← Set.ncard_eq_toFinset_card _ hEfin]; exact hEc)
  have hgoodE : ∀ u : ℕ, u ∉ ER → qs 0 + u ∉ exceptionalColumns S P := by
    intro u hu hE
    exact hu (Finset.mem_image.2 ⟨qs 0 + u, hEfin.mem_toFinset.2 hE, by omega⟩)
  have hgood : ∀ u, GoodColumn aR XR ER u → ∃ sn : ℕ × ℕ,
      SpanOnColumn S P sn.1 sn.2 (qs 0 + u) ∧ SpanPointsEast P sn.1 sn.2 := by
    rintro u ⟨h1, h2, h3⟩
    obtain ⟨s', n', hsp, he⟩ := hall (qs 0 + u) (by omega) (by omega) (hgoodE u h3)
    exact ⟨(s', n'), hsp, he⟩
  choose! f hf using hgood
  set Lc : Finset (Bool × GluePort Label) :=
    (Finset.univ : Finset Bool) ×ˢ (S.tileSet.image (fun T => T east)) with hLcdef
  have hLc : Lc.card ≤ 2 * t := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_left _ Finset.card_image_le
  have hcls : ∀ u, GoodColumn aR XR ER u → spanClass P (f u).1 (f u).2 ∈ Lc := by
    intro u hu
    obtain ⟨⟨⟨hvs, hvn, -⟩, -⟩, hes, hen⟩ := hf u hu
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, spanType_mem hP hvs.1 hvn.1 hes hen⟩
  have haR : aR ≤ t + s := by omega
  have hX : theorem46Bound t s ≤ XR + 1 := by omega
  rcases cone_count t s aR XR ht1 haR ER hERc (fun u => spanClass P (f u).1 (f u).2)
      (fun u => (spanHeight P (f u).1 (f u).2).toNat) Lc hLc hcls hX with
    ⟨x, y, gx, gy, hxy, hc, hh⟩ | ⟨x, hfirst, htall⟩
  · -- class repeat: Lemma 4.5 (row 44)
    obtain ⟨⟨hSx, hcx⟩, hex⟩ := hf x gx
    obtain ⟨⟨hSy, hcy⟩, hey⟩ := hf y gy
    have hh' : (spanHeight P (f x).1 (f x).2).toNat ≤ (spanHeight P (f y).1 (f y).2).toNat := hh
    have hnx := hSx.height_nonneg
    have hny := hSy.height_nonneg
    exact lemma_4_5 shieldLemma htemp hP hlast hSx hSy hex hey hc
      (by rw [← glueColumn_of_east hex.1, ← glueColumn_of_east hey.1, hcx, hcy]; omega)
      (by omega)
  · -- Case 1: a tall first occurrence
    have htall' : 4 * t ^ 2 * (x + 4 * s + 6) < (spanHeight P (f x).1 (f x).2).toNat := htall
    obtain ⟨⟨hSx, hcx⟩, hex⟩ := hf x hfirst.1
    have hax : aR ≤ x := hfirst.1.1
    -- the span on the first good column `a`
    obtain ⟨s0, n0, ⟨hS0, hc0⟩, he0⟩ := hall a le_rfl (by omega) (haE (by omega))
    have hcol0 : pathPos P s0 0 = qs 0 + aR := by
      rw [← glueColumn_of_east he0.1, hc0]; omega
    have hcolc : pathPos P (f x).1 0 = qs 0 + x := by
      rw [← glueColumn_of_east hex.1, hcx]
    by_cases hup : (f x).1 ≤ (f x).2
    · exact case1_up shieldLemma htemp hP hlast hlo hS0.1 he0.1 hcol0 haR hax hSx hex.1 hex.2
        hcolc hup htall'
    · apply pumpableOrFragile_of_map vflip
      refine case1_up (S := vflip.system S) (P := vflip.path P) shieldLemma htemp
        (producible_map vflip hP) (flip_lastUniqueEast hlast) (x_lo := qs 0) ?_
        (flip_glueVisible_north hS0.2.1) (flip_gluePoints_east he0.2) ?_ ?_ hax
        (flip_isSpan hSx) (flip_gluePoints_east hex.2) (flip_gluePoints_east hex.1) ?_
        (by omega) ?_
      · intro b hb
        rw [flip_pathPos_zero]
        exact hlo b (by rw [length_sys] at hb; exact hb)
      · rw [flip_pathPos_zero, span_x_eq hS0 he0.1 he0.2]; exact hcol0
      · rw [flip_card_tileSet, flip_ncard_seed]; exact haR
      · rw [flip_pathPos_zero, span_x_eq hSx hex.1 hex.2]; exact hcolc
      · rw [flip_card_tileSet, flip_ncard_seed, flip_spanHeight]; exact htall'

/-- **Row 45, node-37 form.**  The body of `Theorem46 Label` (branch `lean/mrw20-sl4`,
`Tile/MRW20/Main.lean`, line 220) verbatim, from the Lemma 3.1 interface. -/
theorem theorem_4_6_forall_of_shieldLemma (shieldLemma : ShieldLemmaStatement Label) :
    ∀ (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw),
      S.TemperatureOne → ProduciblePath S P →
      (∀ z ∈ P.nodes, z ≠ P.last → z.1 0 < P.last.1 0) →
      (∀ q ∈ S.seed.support,
        (theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) ≤ P.last.1 0 - q 0) →
      Pumpable S P ∨ FragilePath S P :=
  fun S P htemp hP heast hfar => theorem_4_6_of_shieldLemma shieldLemma S P htemp hP heast hfar

end MRW20
end Tile
