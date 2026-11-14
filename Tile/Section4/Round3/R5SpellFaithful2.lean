/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5SpellFaithful
import Tile.Section4.Round3.R5CdCoherence

/-!
# Faithful spellings, continued: every route family, the station families, the patched maps

Continues `R5SpellFaithful` (LIFT keyed route).  Everything is structural: literal prefixes are
compared by `simp` on `String.toList`, numerals and names are split at their delimiters
(`split_delim`, `split_avoid`, `rsplit_comma`); no stock or generated table is decided.

* §1 TDN keyed route `R5TdnRouteJ.spellGR`: `keyName_toList_inj`, `spellT_inj`,
  `spellFaithful_tdnRouteSys`, **`routeLawR_native`**.
* §2 TRAVEL keyed route `R5TravelJ.portSpell p k`: `portSpell_injective`,
  **`trvRouteLaw_native`** (`BtLawR` at `routeF (frameTileR r) p k`).
* §3 OUT `bterm` return `FamilySelectKeyedRouteStructural.spell side parity .bterm`:
  `spell_bterm_injective`, **`btermLaw_native`**.
* §4 C′/D′ `R5CdCoherence.spellCD`: `portName_injective`, `spellCD_eq` (a face map),
  **`cdLaw_native`**.  RET `R5RetNativeJ.fN`: `fN_eq` (a face map), **`retLaw_native`** from the
  carried `RetNameCodebook s` (distinctness of the 290 generated RET names after the side
  relabelling).
* §5 LIFT_1 station `R5Lift1J.spellG`: carried `LiftNameCodebook` (`stateName` injective,
  column `name` of `LiftLft1R5Control.rows`) and `LiftFinalCodebook` (a final key is carried
  by one state, column `finalKey`); proved: rendered names are free of `,` `]` and injective,
  `resetToken_inj`, `spellG_inj` on the canonical labels (the image of `tag'`; `ents_okL`,
  a check of the eight fixed station shapes), `spellFaithful_globSys`,
  **`liftLawS_native`**.
* §6 TRAVEL station `R5TravelJ.spellG`: the same with `TrvNameCodebook`, `TrvFinalCodebook`
  (table `TravelTrvR5Control.rows`): `trv_spellG_inj`, `spellFaithful_trvGlobSys`,
  **`travelLawS_native`**.
* §7–8 **`FaceRel` at the patched station maps** `fL`, `fT`: the stand-in is sent to the
  route's first tile, whose receiving face `ym` carries the route `resetStart (p, k)` (spelled
  exactly like the reset of the stand-in's state: `reset_match`, `trv_reset_match`) and whose
  only other face `zp` carries the route `tailEdge 0` (spelled like no station label:
  `tail_ne`, `trv_tail_ne`); **`liftLawS_patched`**, **`travelLawS_patched`**.

No `sorry`, `axiom` or `native_decide`; `decide` only on fixed local blocks, fixed station
shapes and literal strings and characters.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.R5RotatedRef
open Tile.Section4.Round3.R5SpellFaithful

/-! ## 1. The TDN keyed route -/

section Tdn

open Tile.Section4.Round3.R5Lift1RouteJ (LR)
open Tile.Section4.Round3.R5TdnRouteJ (spellT spellGR GR routeSys allE tagR stockR mem_stockR)
open Tile.Section4.Round3.R5Lift1J (relabel)
open Tile.Section4.U4.TdnStructuralCore (Pass keyName)

/-- **The TDN key names are injective.** -/
@[simp] theorem keyName_toList_inj (j j' : Pass) :
    (keyName j).toList = (keyName j').toList ↔ j = j' := by
  constructor
  · intro h
    unfold keyName at h
    split_ifs at h with h1 h2 h2
    · simp at h
      exact Fin.ext (by omega)
    · simp at h
    · simp at h
    · exact Fin.ext (by omega)
  · rintro rfl; rfl

theorem fin_val_succ_inj {j j' : Pass} (h : j.val + 1 = j'.val + 1) : j = j' := Fin.ext (by omega)

/-! ### Structural injectivity of the TDN route spelling

Each base spelling is `tag ++ body` with a literal `tag` fixed by the label constructor
(`tagsT`, indexed by `codeT`); the twelve tags are pairwise prefix-incomparable
(`tagsT_pairwise`, the only finite check, 66 literal pairs).  Equal spellings therefore come
from the same constructor (`sep_of_pairwise`, `codeT_eq`), and within one constructor the
fields separate structurally: the parity letter (`parityName_toList_append_inj`), the phase
word (`phaseWord_toList_append_inj`), numerals before a delimiter (`toDigits_append_cons`),
and the key suffix (`keyName_toList_inj`).  No spelling is ever unfolded by `simp [f]`,
`rw [f]` or `split` (under Lean 4.33 the equation lemmas of a definition with a long string
literal do not elaborate within budget); every unfolding is a `dsimp only`. -/

/-- **Separation by literal heads.**  If a list of literal tags is pairwise prefix-incomparable,
two tagged lists that agree are headed by the same tag. -/
theorem sep_of_pairwise {tags : List (List Char)}
    (hpw : tags.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a)
    {i j : ℕ} (hi : i < tags.length) (hj : j < tags.length) {r r' : List Char}
    (h : tags[i] ++ r = tags[j] ++ r') : i = j := by
  by_cases hne : i = j
  · exact hne
  exfalso
  have h1 : tags[i] <+: tags[j] ++ r' := h ▸ List.prefix_append _ _
  have h2 : tags[j] <+: tags[j] ++ r' := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix h1 h2 with h3 | h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).1 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).2 h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).2 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).1 h3

/-- The literal heads of the TDN route spellings, indexed by `codeT` (the shear head
`"c43-r1-shear["` is the twelfth). -/
def tagsT : List (List Char) :=
  ["c43-r1-reset-start[".toList, "c43-r1-edge[tail,".toList, "c43-r1-reset-tail-fork[".toList,
   "c43-r1-reset-lower[".toList, "c43-r1-edge[lower,".toList, "c43-r1-reset-west-in[".toList,
   "c43-r1-edge[west,".toList, "c43-r1-reset-arrive[".toList, "c43-r1-reset-upper[".toList,
   "c43-r1-edge[head,".toList, "c43-r1-north[".toList, "c43-r1-shear[".toList]

/-- The constructor code of a route label (its index in `tagsT`). -/
def codeT : LR → ℕ
  | .resetStart => 0
  | .tailEdge _ => 1
  | .tailFork => 2
  | .lowerStart _ => 3
  | .lowerEdge _ _ => 4
  | .westIn => 5
  | .westEdge _ => 6
  | .westArrive => 7
  | .upperStart => 8
  | .headEdge _ => 9
  | .launch => 10
  | .shear _ _ => 11
  | .missing => 12

/-- The twelve heads are pairwise incomparable (66 literal prefix checks). -/
theorem tagsT_pairwise : tagsT.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeT_lt {l : LR} (hl : Shallow l) : codeT l < tagsT.length := by
  cases l <;> first | exact absurd hl id | (dsimp only [codeT, tagsT]; decide)

/-- **Every shallow TDN spelling starts with the head of its constructor.** -/
theorem spellT_tag (j : Pass) (p : Bool) (l : LR) (hl : Shallow l) :
    ∃ r, (spellT j p l).toList = tagsT[codeT l]'(codeT_lt hl) ++ r := by
  cases l <;> first
    | exact absurd hl id
    | (dsimp only [spellT, tagsT, codeT, Tile.Section4.U4.TdnStructuralCore.resetStart,
        Tile.Section4.U4.TdnStructuralRoute.tailEdge, Tile.Section4.U4.TdnStructuralRoute.tailFork,
        Tile.Section4.U4.TdnStructuralRoute.lowerStart, Tile.Section4.U4.TdnStructuralRoute.lowerEdge,
        Tile.Section4.U4.TdnStructuralRoute.westIn, Tile.Section4.U4.TdnStructuralRoute.westEdge,
        Tile.Section4.U4.TdnStructuralRoute.westArrive, Tile.Section4.U4.TdnStructuralRoute.upperStart,
        Tile.Section4.U4.TdnStructuralRoute.headEdge, Tile.Section4.U4.TdnStructuralRoute.routeLabel,
        Tile.Section4.U4.TdnStructuralRoute.keyed, Tile.Section4.U4.TdnStructuralCore.shearSpelling,
        Tile.Section4.U4.TdnStructuralCore.nextLaunch, Tile.Section4.U4.TdnStructuralCore.lo,
        Tile.Section4.U4.TdnStructuralCore.q6serLaunch, Tile.Section4.U4.TdnStructuralCore.northBase,
        intercalate1, intercalate2, intercalate3, intercalate4]
       (try split) <;> simp <;> exact ⟨_, rfl⟩)

/-- **Equal shallow spellings come from the same constructor.** -/
theorem codeT_eq {j j' : Pass} {p p' : Bool} {l l' : LR} (hl : Shallow l) (hl' : Shallow l')
    (h : (spellT j p l).toList = (spellT j' p' l').toList) : codeT l = codeT l' := by
  obtain ⟨r, hr⟩ := spellT_tag j p l hl
  obtain ⟨r', hr'⟩ := spellT_tag j' p' l' hl'
  exact sep_of_pairwise tagsT_pairwise (codeT_lt hl) (codeT_lt hl') (hr ▸ hr' ▸ h)

theorem shallow_of_notShear {l : LR} (hl : NotShear l) : Shallow l := by
  cases l <;> first | exact absurd hl id | trivial

/-- The parity letter separates (no case split on the parities in the spelling lemmas). -/
theorem parityName_toList_append_inj (p p' : Bool) (r r' : List Char) :
    (Tile.Section4.U4.TdnStructuralCore.parityName p).toList ++ r =
      (Tile.Section4.U4.TdnStructuralCore.parityName p').toList ++ r' ↔ p = p' ∧ r = r' := by
  cases p <;> cases p' <;> dsimp only [Tile.Section4.U4.TdnStructuralCore.parityName] <;> simp

/-- The lower-phase word separates. -/
theorem phaseWord_toList_append_inj (f f' : Bool) (r r' : List Char) :
    (if f then "first" else "middle").toList ++ r =
      (if f' then "first" else "middle").toList ++ r' ↔ f = f' ∧ r = r' := by
  cases f <;> cases f' <;> simp

/-- **The gate launch spelling is injective in `(j, p)`**: `lo (j+1) (!p) 3` for `j < 11`,
`q6serLaunch (!p)` for the last pass; the parity letter and the numeral `j + 2` separate,
and `TDN.` against `Q6SER.` separates the two shapes. -/
theorem nextLaunch_toList_inj (j j' : Pass) (p p' : Bool)
    (h : (Tile.Section4.U4.TdnStructuralCore.nextLaunch j p).toList =
      (Tile.Section4.U4.TdnStructuralCore.nextLaunch j' p').toList) : j = j' ∧ p = p' := by
  cases p <;> cases p' <;>
  dsimp only [Tile.Section4.U4.TdnStructuralCore.nextLaunch, Tile.Section4.U4.TdnStructuralCore.lo,
    Tile.Section4.U4.TdnStructuralCore.q6serLaunch, Tile.Section4.U4.TdnStructuralCore.northBase,
    Tile.Section4.U4.TdnStructuralCore.stateName, Tile.Section4.U4.TdnStructuralCore.passName,
    Tile.Section4.U4.TdnStructuralCore.parityName] at h <;>
  by_cases hj : j.val < 11 <;> by_cases hj' : j'.val < 11 <;>
  simp only [hj, hj', dite_true, dite_false] at h <;>
  simp (disch := decide) at h ⊢ <;> exact Fin.ext (by omega)

/-- **Injectivity of the base TDN route spelling.** -/
theorem spellT_inj_base (j j' : Pass) (p p' : Bool) (l l' : LR) (hl : NotShear l)
    (hl' : NotShear l')
    (h : (spellT j p l).toList = (spellT j' p' l').toList) : j = j' ∧ p = p' ∧ l = l' := by
  have hc := codeT_eq (shallow_of_notShear hl) (shallow_of_notShear hl') h
  rcases l with _ | i | _ | f | ⟨f, i⟩ | _ | i | _ | _ | i | _ | ⟨l, kk⟩ | _ <;>
  rcases l' with _ | i' | _ | f' | ⟨f', i'⟩ | _ | i' | _ | _ | i' | _ | ⟨l', kk'⟩ | _
  case launch.launch =>
    have hjp := nextLaunch_toList_inj j j' p p' h
    exact ⟨hjp.1, hjp.2, rfl⟩
  all_goals first
    | exact absurd hl id
    | exact absurd hl' id
    | (dsimp only [codeT] at hc; omega)
    | ((dsimp only [spellT, Tile.Section4.U4.TdnStructuralCore.resetStart,
         Tile.Section4.U4.TdnStructuralRoute.tailEdge, Tile.Section4.U4.TdnStructuralRoute.tailFork,
         Tile.Section4.U4.TdnStructuralRoute.lowerStart, Tile.Section4.U4.TdnStructuralRoute.lowerEdge,
         Tile.Section4.U4.TdnStructuralRoute.westIn, Tile.Section4.U4.TdnStructuralRoute.westEdge,
         Tile.Section4.U4.TdnStructuralRoute.westArrive, Tile.Section4.U4.TdnStructuralRoute.upperStart,
         Tile.Section4.U4.TdnStructuralRoute.headEdge, Tile.Section4.U4.TdnStructuralRoute.routeLabel,
         Tile.Section4.U4.TdnStructuralRoute.keyed,
         intercalate1, intercalate2, intercalate3, intercalate4] at h) <;>
       simp (disch := decide) [parityName_toList_append_inj, phaseWord_toList_append_inj] at h ⊢ <;>
       first
         | exact h
         | exact ⟨h.2, h.1⟩
         | exact ⟨h.2.2, h.1, h.2.1⟩
         | simp_all)


theorem allE_shallowB : (allE.all fun en =>
    (Tile.Section4.Round3.R5OutBtermLiftJ.dirs.all fun e =>
      match en.t e with | some l => shallowB l | none => true)) = true := by
  decide +kernel

theorem allE_shallow (en : Tile.Section4.Round3.R5TdnRouteJ.EntR) (hen : en ∈ allE)
    (e : Direction 3) (l : LR) (hl : en.t e = some l) : Shallow l := by
  have h1 := List.all_eq_true.mp allE_shallowB en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Section4.Round3.R5OutBtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact shallow_of_B h2

/-- **Injectivity of the TDN route spelling on shallow labels.** -/
theorem spellT_inj (j j' : Pass) (p p' : Bool) (l l' : LR) (hl : Shallow l)
    (hl' : Shallow l') (h : spellT j p l = spellT j' p' l') : j = j' ∧ p = p' ∧ l = l' := by
  have h' := congrArg String.toList h
  have hc := codeT_eq hl hl' h'
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨a, i⟩ | _ <;>
  rcases l' with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨b, k⟩ | _
  all_goals first
    | exact absurd hl id
    | exact absurd hl' id
    | (dsimp only [codeT] at hc; omega)
    | exact spellT_inj_base j j' p p' _ _ trivial trivial h'
    | (have hs : (spellT j p a).toList ++ ',' :: (Nat.toDigits 10 i ++ [']']) =
          (spellT j' p' b).toList ++ ',' :: (Nat.toDigits 10 k ++ [']']) := by
          (dsimp only [spellT, Tile.Section4.U4.TdnStructuralCore.shearSpelling] at h' ⊢; simpa [] using h')
       obtain ⟨hab, rfl⟩ := rsplit_comma i k hs
       obtain ⟨rfl, rfl, rfl⟩ := spellT_inj_base j j' p p' a b hl hl' hab
       exact ⟨rfl, rfl, rfl⟩)

/-- Every face label of a reference TDN route stock tile is a tagged shallow label. -/
theorem stock_label {t : PhysicalTile 3 GR} (ht : t ∈ stockR) {d : Direction 3} {a : GR}
    (ha : t d = some a) : ∃ j p l, a = (j, p, l) ∧ Shallow l := by
  obtain ⟨⟨j, p⟩, -, hpk⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hpk)
  simp only [relabel] at ha
  cases hl : en.t d with
  | none => rw [hl] at ha; cases ha
  | some l =>
      rw [hl] at ha
      cases ha
      exact ⟨j, p, l, rfl, allE_shallow en hen d l hl⟩

/-- **The native TDN route spelling is faithful across faces**, every turn. -/
theorem spellFaithful_tdnRouteSys (r : ℕ) :
    SpellFaithful routeSys (fun l => renderR r (spellGR l)) (· ∈ routeSys.tileSet) := by
  intro u hu e t ht h
  cases ha : t e.opposite with
  | none =>
      cases hb : u e with
      | none => rfl
      | some b => rw [ha, hb] at h; cases h
  | some a =>
      cases hb : u e with
      | none => rw [ha, hb] at h; cases h
      | some b =>
          rw [ha, hb] at h
          have hg := renderR_injective r (Option.some.inj h)
          obtain ⟨j, p, l, rfl, hl⟩ := stock_label ht ha
          obtain ⟨j', p', l', rfl, hl'⟩ := stock_label hu hb
          obtain ⟨rfl, rfl, rfl⟩ := spellT_inj j j' p p' l l' hl hl' hg
          rfl

/-- **`RouteLawR` at the native unpatched TDN route map, every turn.** -/
theorem routeLawR_native (r : ℕ) :
    Tile.Section4.Round3.R5TdnRouteJ.RouteLawR
      (fun t => frameTileR r (relabel spellGR t)) (dirR r)
      (imageSys routeSys (fun t => frameTileR r (relabel spellGR t))) := by
  rw [frameTile_relabel_eq]
  have hF := faceRel_faceMap routeSys (dirR r) (dirR_opposite r) (fun l => renderR r (spellGR l))
    (· ∈ routeSys.tileSet) (spellFaithful_tdnRouteSys r)
  exact ⟨fun j p en hen e =>
    incoming_imageSys routeSys (fun _ => Nat.one_pos) hF (mem_stockR j p en hen) e⟩

end Tdn

/-! ## 2. The TRAVEL keyed route (`R5TravelJ.portSpell p k`) -/

section Travel

open Tile.Section4.U4.FamilySelectKeyedRouteStructural (Port)
open Tile.Section4.Round3.R5TravelJ (portSpell spellRL portRL routeF)
open Tile.Section4.Round3.R5Lift1J (relabel)

/-- Every TRAVEL launch starts `c43-r1-north`. -/
theorem trv_launch_prefix (p : Tile.Section4.Round3.R5TravelJ.Parity)
    (k : Tile.Section4.U4.TravelTrvR5Key.Key) :
    ∃ rest : List Char, (Tile.Section4.U4.TravelTrvR5Route.nextLaunch p k).toList =
      'c' :: '4' :: '3' :: '-' :: 'r' :: '1' :: '-' :: 'n' :: rest := by
  cases k <;>
  (dsimp only [Tile.Section4.U4.TravelTrvR5Route.nextLaunch, Tile.Section4.U4.TravelTrvR5Route.trvLaunch, Tile.Section4.U4.TravelTrvR5Route.delayLaunch, Tile.Section4.U4.TravelTrvR5Route.tdmLaunch, Tile.Section4.U4.TravelTrvR5Route.tdnLaunch, Tile.Section4.U4.TravelTrvR5Spelling.northPortSpell, Tile.Section4.U4.TravelTrvR5Spelling.northBase, Tile.Section4.U4.DelayStructuralNorthSpelling.spell, Tile.Section4.U4.DelayStructuralNorthSpelling.portSpell, Tile.Section4.U4.DelayStructuralNorthSpelling.northBase, Tile.Section4.U4.TdmStructuralNorth.lo, Tile.Section4.U4.TdmStructuralNorth.localLab, Tile.Section4.U4.TdmStructuralNorth.baseLab, Tile.Section4.U4.TdmStructuralCore.modeSpell] at ⊢) <;> simp []

/-! ### Structural injectivity of the TRAVEL port spelling

Same scheme as §1: a literal head per port constructor (`tagsP`, `codeP`), pairwise
incomparable (`tagsP_pairwise`, 45 literal pairs; the launch head `"c43-r1-n"` is
`trv_launch_prefix`), then field separation within one constructor
(`toDigits_append_cons`, the parity letter, the phase word). -/

/-- The literal heads of the TRAVEL keyed-return port spellings, indexed by `codeP`. -/
def tagsP : List (List Char) :=
  ["c43-r1-edge[tail,".toList, "c43-r1-reset-tail-fork[".toList, "c43-r1-reset-lower[".toList,
   "c43-r1-edge[lower,".toList, "c43-r1-reset-west-in[".toList, "c43-r1-edge[west,".toList,
   "c43-r1-reset-arrive[".toList, "c43-r1-reset-upper[".toList, "c43-r1-edge[head,".toList,
   "c43-r1-n".toList]

/-- The constructor code of a port (its index in `tagsP`). -/
def codeP : Port → ℕ
  | .tailEdge _ => 0
  | .tailFork => 1
  | .resetLower _ => 2
  | .lowerEdge _ _ => 3
  | .resetWestIn => 4
  | .westEdge _ => 5
  | .resetArrive => 6
  | .resetUpper => 7
  | .headEdge _ => 8
  | .launch => 9

/-- The ten heads are pairwise incomparable (45 literal prefix checks). -/
theorem tagsP_pairwise : tagsP.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeP_lt (a : Port) : codeP a < tagsP.length := by
  cases a <;> (dsimp only [codeP, tagsP]; decide)

/-- **Every port spelling starts with the head of its constructor.** -/
theorem portSpell_tag (p : Tile.Section4.Round3.R5TravelJ.Parity)
    (k : Tile.Section4.U4.TravelTrvR5Key.Key) (a : Port) :
    ∃ r, (portSpell p k a).toList = tagsP[codeP a]'(codeP_lt a) ++ r := by
  rcases a with i | _ | (_ | _) | ⟨_ | _, i⟩ | _ | i | _ | _ | i | _
  case launch =>
    obtain ⟨rest, hr⟩ := trv_launch_prefix p k
    exact ⟨rest, by dsimp only [portSpell, Function.comp, portRL, spellRL, tagsP, codeP]; rw [hr]; rfl⟩
  all_goals
    (dsimp only [portSpell, Function.comp, portRL, spellRL, tagsP, codeP,
      Tile.Section4.U4.TravelTrvR5Route.tailEdge, Tile.Section4.U4.TravelTrvR5Route.tailFork,
      Tile.Section4.U4.TravelTrvR5Route.lowerStart, Tile.Section4.U4.TravelTrvR5Route.lowerEdge,
      Tile.Section4.U4.TravelTrvR5Route.westIn, Tile.Section4.U4.TravelTrvR5Route.westEdge,
      Tile.Section4.U4.TravelTrvR5Route.westArrive, Tile.Section4.U4.TravelTrvR5Route.upperStart,
      Tile.Section4.U4.TravelTrvR5Route.headEdge, Tile.Section4.U4.TravelTrvR5Route.routeLabel,
      Tile.Section4.U4.TravelTrvR5Route.keyed, intercalate1, intercalate2, intercalate3, intercalate4]
     simp)

/-- **Equal port spellings come from the same constructor.** -/
theorem codeP_eq {p : Tile.Section4.Round3.R5TravelJ.Parity}
    {k : Tile.Section4.U4.TravelTrvR5Key.Key} {a b : Port}
    (h : (portSpell p k a).toList = (portSpell p k b).toList) : codeP a = codeP b := by
  obtain ⟨r, hr⟩ := portSpell_tag p k a
  obtain ⟨r', hr'⟩ := portSpell_tag p k b
  exact sep_of_pairwise tagsP_pairwise (codeP_lt a) (codeP_lt b) (hr ▸ hr' ▸ h)

/-- **The TRAVEL route spelling of one key is injective on the route ports.** -/
theorem portSpell_injective (p : Tile.Section4.Round3.R5TravelJ.Parity)
    (k : Tile.Section4.U4.TravelTrvR5Key.Key) : Function.Injective (portSpell p k) := by
  intro a b h
  have h' := congrArg String.toList h
  have hc := codeP_eq h'
  rcases a with i | _ | f | ⟨f, i⟩ | _ | i | _ | _ | i | _ <;>
  rcases b with i' | _ | f' | ⟨f', i'⟩ | _ | i' | _ | _ | i' | _ <;>
  first
    | rfl
    | (dsimp only [codeP] at hc; omega)
    | (cases p <;> (try cases f) <;> (try cases f') <;>
       (dsimp only [portSpell, Function.comp, portRL, spellRL,
         Tile.Section4.U4.TravelTrvR5Route.tailEdge, Tile.Section4.U4.TravelTrvR5Route.tailFork,
         Tile.Section4.U4.TravelTrvR5Route.lowerStart, Tile.Section4.U4.TravelTrvR5Route.lowerEdge,
         Tile.Section4.U4.TravelTrvR5Route.westIn, Tile.Section4.U4.TravelTrvR5Route.westEdge,
         Tile.Section4.U4.TravelTrvR5Route.westArrive, Tile.Section4.U4.TravelTrvR5Route.upperStart,
         Tile.Section4.U4.TravelTrvR5Route.headEdge, Tile.Section4.U4.TravelTrvR5Route.routeLabel,
         Tile.Section4.U4.TravelTrvR5Route.keyed, Tile.Section4.U4.TravelTrvR5Spelling.paritySpell,
         intercalate1, intercalate2, intercalate3, intercalate4] at h') <;>
       simp (disch := decide) at h' ⊢ <;>
       first | rfl | exact Fin.ext h' | exact Fin.ext (toDigits_inj h') | exact congrArg _ (Fin.ext h'))

end Travel

/-! ## 3. The OUT `bterm` return (`FamilySelectKeyedRouteStructural.spell`) -/

section Bterm

open Tile.Section4.U4.FamilySelectKeyedRouteStructural (Port spell launchSpell stem parityName
  keyName phaseName)
open Tile.Section4.Round3.R5Lift1J (relabel)

@[simp] theorem toString_str (s : String) : toString s = s := rfl

/-- The non-launch spelling: prefix, stem, key suffix. -/
theorem spell_nonlaunch (side : Fin 4) (parity : Bool)
    (key : Tile.Section4.U4.FamilySelectKeyedRouteStructural.Key) (a : Port) (ha : a ≠ .launch) :
    (spell side parity key a).toList =
      "c43-r1-BF".toList ++ (Nat.toDigits 10 side.val ++ (':' ::
        ((stem parity a).toList ++ ('#' :: (keyName key).toList)))) := by
  cases a <;> first | exact absurd rfl ha | simp [spell]

/-- Strip a literal prefix from a character list. -/
private def cutPre : List Char → List Char → Option (List Char)
  | [], r => some r
  | c :: p, d :: r => if c = d then cutPre p r else none
  | _ :: _, [] => none

/-- First success of two partial decoders. -/
private def alt {α : Type} : Option α → Option α → Option α
  | some a, _ => some a
  | none, b => b

/-- Read an `edge[...]` stem back: literal head, decimal index, closing bracket. -/
private def edgeDec (pre : String) (k : Nat) (mk : Fin k → Port) (l : List Char) : Option Port :=
  match cutPre pre.toList l with
  | some r => if h : Nat.ofDigitChars 10 r.dropLast 0 < k then some (mk ⟨_, h⟩) else none
  | none => none

/-- Read a literal stem back. -/
private def litDec (s : String) (a : Port) (l : List Char) : Option Port :=
  if l = s.toList then some a else none

/-- A left inverse of `stem parity` on the non-launch ports. -/
private def stemDec (parity : Bool) (l : List Char) : Option Port :=
  let q := parityName parity
  alt (edgeDec s!"edge[tail,{q}," 12 .tailEdge l) <|
  alt (edgeDec s!"edge[lower,{q},first," 46 (.lowerEdge .first) l) <|
  alt (edgeDec s!"edge[lower,{q},middle," 46 (.lowerEdge .middle) l) <|
  alt (edgeDec s!"edge[west,{q}," 29 .westEdge l) <|
  alt (edgeDec s!"edge[head,{q}," 50 .headEdge l) <|
  alt (litDec s!"reset-tail-fork[{q}]" .tailFork l) <|
  alt (litDec s!"reset-lower[{q},first]" (.resetLower .first) l) <|
  alt (litDec s!"reset-lower[{q},middle]" (.resetLower .middle) l) <|
  alt (litDec s!"reset-west-in[{q}]" .resetWestIn l) <|
  alt (litDec s!"reset-arrive[{q}]" .resetArrive l) <|
  litDec s!"reset-upper[{q}]" .resetUpper l

/-- `stemDec` decodes every non-launch stem (one goal per port and parity). -/
private theorem stemDec_stem (parity : Bool) (a : Port) (ha : a ≠ .launch) :
    stemDec parity (stem parity a).toList = some a := by
  cases parity <;> rcases a with _ | _ | (_ | _) | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
    (try exact absurd rfl ha) <;>
  simp (config := {decide := true}) [stemDec, stem, parityName, phaseName, edgeDec, litDec, alt,
    cutPre, String.toList_append, toString_str, Nat.ofDigitChars_ten_toDigits]

/-- **The stems are injective on the non-launch ports.** -/
theorem stem_inj (parity : Bool) (a b : Port) (ha : a ≠ .launch) (hb : b ≠ .launch)
    (h : (stem parity a).toList = (stem parity b).toList) : a = b := by
  have hb' := stemDec_stem parity b hb
  rw [← h, stemDec_stem parity a ha] at hb'
  exact Option.some.inj hb'

/-- **The OUT `bterm` keyed-return spelling is injective on the route ports** (every side and
parity). -/
theorem spell_bterm_injective (side : Fin 4) (parity : Bool) :
    Function.Injective (spell side parity .bterm) := by
  intro a b h
  have h' := congrArg String.toList h
  by_cases ha : a = .launch <;> by_cases hb : b = .launch
  · rw [ha, hb]
  · subst ha
    rw [spell_nonlaunch side parity _ b hb] at h'
    cases parity <;> simp [spell, launchSpell] at h'
  · subst hb
    rw [spell_nonlaunch side parity _ a ha] at h'
    cases parity <;> simp [spell, launchSpell] at h'
  · rw [spell_nonlaunch side parity _ a ha, spell_nonlaunch side parity _ b hb] at h'
    simp only [List.append_cancel_left_eq, List.cons.injEq, true_and, List.append_left_inj] at h'
    exact stem_inj parity a b ha hb h'

end Bterm

/-! ## 4. C′/D′ (`R5CdCoherence.spellCD`) and RET (`R5RetNativeJ.fN`) -/

section CdRet

open Tile.Section4.Round3.QT (rhoPow)
open Tile.Section4.U4.FrameAction (dirPerm)

/-- The direction permutation of side `s` then frozen frame `frame`. -/
def rotPerm (frame s : Fin 4) : Equiv.Perm (Direction 3) :=
  (dirPerm (rhoPow s.val)).trans (dirPerm (rhoPow frame.val))

theorem rotPerm_apply (frame s : Fin 4) (e : Direction 3) :
    rotPerm frame s e = Tile.Section4.Round3.R5RetNativeJ.rotD frame s e := rfl

theorem rotPerm_opposite (frame s : Fin 4) (e : Direction 3) :
    rotPerm frame s e.opposite = (rotPerm frame s e).opposite := by
  show (rhoPow frame.val).rotateDirection ((rhoPow s.val).rotateDirection e.opposite) = _
  rw [QuarterTurn.rotateDirection_opposite, QuarterTurn.rotateDirection_opposite]
  rfl

/-- **The C′/D′ port names are injective** (every side). -/
theorem portName_injective (s : Fin 4) :
    Function.Injective (Tile.Section4.Round3.R5CdCoherence.portName s) := by
  intro a b h
  have h' := congrArg String.toList h
  rcases a with _ | _ | _ | _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ | _ | _ | _ <;>
  (dsimp only [Tile.Section4.Round3.R5CdCoherence.portName] at h' ⊢) <;> simp (disch := decide) [] at h' ⊢ <;>
  (try exact Fin.ext h') <;> omega

/-- **`spellCD` is a face map.** -/
theorem spellCD_eq (frame s : Fin 4) :
    Tile.Section4.Round3.R5CdCoherence.spellCD frame s =
      faceMap (rotPerm frame s)
        (fun g => Tile.Section4.U4.FrozenFrames.label frame
          (Tile.Section4.Round3.R5CdCoherence.portName s g)) := by
  funext t d
  simp only [Tile.Section4.Round3.R5CdCoherence.spellCD, Tile.Section4.U4.FrozenFrames.tile,
    faceMap, rotPerm, Equiv.symm_trans_apply, Option.map_map]
  rfl

/-- **`CdLaw` at the native C′/D′ spelling, every side and frame.** -/
theorem cdLaw_native (frame s : Fin 4) :
    Tile.Section4.Round3.R5CdNativeJ.CdLaw (Tile.Section4.Round3.R5CdCoherence.spellCD frame s)
      (Tile.Section4.Round3.R5RetNativeJ.rotD frame s)
      (imageSys Tile.Section4.Round3.R5CdNativeJ.refSys
        (Tile.Section4.Round3.R5CdCoherence.spellCD frame s)) := by
  rw [spellCD_eq]
  exact cdLaw_faceMap (rotPerm frame s) (rotPerm_opposite frame s) _
    ((Tile.Section4.U4.FrozenFrames.label_injective frame).comp (portName_injective s))

/-- The RET label spelling of side `s` in frame `frame`. -/
def retSpell (frame s : Fin 4) (i : Tile.Section4.Round3.PassDriverReturnGenerated.Label) : String :=
  Tile.Section4.U4.FrozenFrames.label frame
    (if s = 0 then Tile.Section4.U4.ReturnStructural.repairName i
     else Tile.Section4.U4.ReturnSideStructural.sideLabel s
       (Tile.Section4.U4.ReturnStructural.repairName i))

/-- **Carried codebook fact (RET).**  The repaired RET names of the 290 generated labels
(`ReturnStructural.repairName = stripDriver (sourceName i) ++ "#side0"`, `sourceName` read from
the generated table `PassDriverReturnGenerated`), after the side relabelling
`ReturnSideStructural.sideLabel s` (a `String.replace` of `#side0`), are pairwise distinct.
Stated per side; not decided here (it is a fact about the generated name table). -/
def RetNameCodebook (s : Fin 4) : Prop :=
  Function.Injective fun i : Tile.Section4.Round3.PassDriverReturnGenerated.Label =>
    if s = 0 then Tile.Section4.U4.ReturnStructural.repairName i
    else Tile.Section4.U4.ReturnSideStructural.sideLabel s
      (Tile.Section4.U4.ReturnStructural.repairName i)

/-- **`fN` is a face map.** -/
theorem fN_eq (frame s : Fin 4) :
    Tile.Section4.Round3.R5RetNativeJ.fN frame s = faceMap (rotPerm frame s) (retSpell frame s) := by
  funext t d
  by_cases hs : s = 0
  · subst hs
    simp only [Tile.Section4.Round3.R5RetNativeJ.fN, Tile.Section4.Round3.R5RetNativeJ.sideImg,
      if_true, Tile.Section4.U4.FrozenFrames.tile, faceMap, rotPerm, Equiv.symm_trans_apply,
      GlueLift.liftTile_apply, Option.map_map, retSpell]
    congr 2
    show _ = (rhoPow (0 : Fin 4).val).inverse.rotateDirection _
    exact (Tile.Section4.Round3.R5RetNativeJ.rotateDirection_rhoPow_zero _).symm.trans rfl
  · simp only [Tile.Section4.Round3.R5RetNativeJ.fN, Tile.Section4.Round3.R5RetNativeJ.sideImg,
      if_neg hs, Tile.Section4.U4.ReturnSideStructural.sideTile, Tile.Section4.U4.FrozenFrames.tile,
      faceMap, rotPerm, Equiv.symm_trans_apply, GlueLift.liftTile_apply, Option.map_map]
    congr 1
    funext i
    simp [retSpell, hs]

/-- **`RetLaw` at the native unpatched RET map, from the RET name codebook.** -/
theorem retLaw_native (frame s : Fin 4) (hC : RetNameCodebook s) :
    Tile.Section4.Round3.R5RetNativeJ.RetLaw (Tile.Section4.Round3.R5RetNativeJ.rotD frame s)
      (Tile.Section4.Round3.R5RetNativeJ.fN frame s)
      (imageSys Tile.Section4.Round3.R5RetNativeJ.refRet (Tile.Section4.Round3.R5RetNativeJ.fN frame s))
      (fun _ _ => False) := by
  rw [fN_eq]
  exact retLaw_faceMap (rotPerm frame s) (rotPerm_opposite frame s) _
    ((Tile.Section4.U4.FrozenFrames.label_injective frame).comp hC)

end CdRet

/-! ## 5. The LIFT_1 station spelling (`R5Lift1J.spellG`)

The station labels carry the **source control state names**
(`LiftLft1R5Control.sourceStateName = renderStateName ∘ stateName`, read from the 161-row
generated table `LiftLft1R5Control.rows`) and the reset tokens
(`LiftLft1R5Spelling.resetTokenSpell`, which reads `finalKey` from the same table).  Two facts
about that table are carried, at the finest grain:

* `LiftNameCodebook`: `stateName` is injective on the states (the `name` column);
* `LiftFinalCodebook`: two states with the same productive or dormant-bad final key are equal
  (the `finalKey` column; `R5Lift23J.LiftKeyCodebook` is its `D`/`T` part).

The rendered names themselves are free of `,` and `]` and injective (`renderStateName`, proved
here), so every station label splits uniquely at its delimiters. -/

section LiftStation

open Tile.Section4.Round3.R5Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG
  ctxTiles t0Tile globSys mem_stockG_ctx isCur)
open Tile.Section4.U4.LiftLft1R5Control (State step written stateName finalKey renderStateName
  StateName renderFinalKey)

/-- **Carried (table `LiftLft1R5Control.rows`, column `name`)**: state names are distinct. -/
def LiftNameCodebook : Prop := Function.Injective stateName

/-- **Carried (table `LiftLft1R5Control.rows`, column `finalKey`)**: a final key is carried by
one state only. -/
def LiftFinalCodebook : Prop :=
  ∀ x x' : State, finalKey x = finalKey x' → (finalKey x).isSome → x = x'

/-- Two lists that avoid a delimiter class and are followed by delimiters split uniquely. -/
theorem split_avoid (P : Char → Prop) : ∀ {x y r r' : List Char} {c c' : Char},
    (∀ a ∈ x, ¬ P a) → (∀ a ∈ y, ¬ P a) → P c → P c' →
    (x ++ c :: r = y ++ c' :: r' ↔ x = y ∧ c = c' ∧ r = r')
  | [], [], _, _, _, _, _, _, _, _ => by simp
  | [], b :: y, _, _, c, _, _, hy, hc, _ => by
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hc) (hy b (by simp))
      · rintro ⟨h, -⟩; cases h
  | a :: x, [], _, _, _, c', hx, _, _, hc' => by
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hc') (hx a (by simp))
      · rintro ⟨h, -⟩; cases h
  | a :: x, b :: y, r, r', c, c', hx, hy, hc, hc' => by
      simp only [List.cons_append, List.cons.injEq]
      rw [split_avoid P (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) hc hc']
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, h.1⟩, h.2⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩; exact ⟨rfl, h1, h2⟩

/-- The delimiter class of the station spellings. -/
def Delim (c : Char) : Prop := c = ',' ∨ c = ']'

theorem name_avoid (n : StateName) : ∀ ch ∈ (renderStateName n).toList, ¬ Delim ch := by
  intro ch hch hd
  rcases n with i | _ | k
  · simp only [renderStateName, String.toList_append, List.mem_append] at hch
    rcases hch with h | h
    · have : ("LFT1.q".toList.all fun c => c != ',' && c != ']') = true := by decide
      have := List.all_eq_true.mp this ch h
      rcases hd with rfl | rfl <;> simp at this
    · have hdig := digits_isDigit i ch (by simpa using h)
      rcases hd with rfl | rfl <;> simp at hdig
  · have : ((renderStateName .header).toList.all fun c => c != ',' && c != ']') = true := by decide
    have := List.all_eq_true.mp this ch hch
    rcases hd with rfl | rfl <;> simp at this
  · have hall : ∀ k : Tile.Section4.U4.LiftLft1R5Control.FinalKey,
        ((renderStateName (.final k)).toList.all fun c => c != ',' && c != ']') = true := by
      intro k; cases k <;> decide
    have := List.all_eq_true.mp (hall k) ch hch
    rcases hd with rfl | rfl <;> simp at this

theorem renderStateName_inj {n n' : StateName}
    (h : (renderStateName n).toList = (renderStateName n').toList) : n = n' := by
  rcases n with i | _ | k <;> rcases n' with j | _ | k' <;>
  (try cases k) <;> (try cases k') <;>
  simp [renderStateName, renderFinalKey] at h ⊢ <;> omega

/-- **Names split at a delimiter** (from the name codebook). -/
theorem name_split (hN : LiftNameCodebook) (x x' : State) (c c' : Char) (r r' : List Char)
    (hc : c = ',' ∨ c = ']') (hc' : c' = ',' ∨ c' = ']') :
    (Tile.Section4.U4.LiftLft1R5Control.sourceStateName x).toList ++ c :: r =
      (Tile.Section4.U4.LiftLft1R5Control.sourceStateName x').toList ++ c' :: r' ↔
        x = x' ∧ c = c' ∧ r = r' := by
  unfold Tile.Section4.U4.LiftLft1R5Control.sourceStateName
  rw [split_avoid Delim (name_avoid _) (name_avoid _) hc hc']
  constructor
  · rintro ⟨h, h2, h3⟩
    exact ⟨hN (renderStateName_inj h), h2, h3⟩
  · rintro ⟨rfl, h2, h3⟩; exact ⟨rfl, h2, h3⟩

theorem name_head (x : State) : ∃ rest,
    (Tile.Section4.U4.LiftLft1R5Control.sourceStateName x).toList =
      'L' :: 'F' :: 'T' :: '1' :: '.' :: rest := by
  unfold Tile.Section4.U4.LiftLft1R5Control.sourceStateName
  rcases stateName x with i | _ | k
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩

/-- **The reset tokens are injective** (from both codebooks). -/
theorem resetToken_inj (hN : LiftNameCodebook) (hF : LiftFinalCodebook) (x x' : State) :
    (Tile.Section4.U4.LiftLft1R5Spelling.resetTokenSpell x).toList =
      (Tile.Section4.U4.LiftLft1R5Spelling.resetTokenSpell x').toList ↔ x = x' := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := name_head x
    obtain ⟨r', hr'⟩ := name_head x'
    unfold Tile.Section4.U4.LiftLft1R5Spelling.resetTokenSpell at h
    cases hk : finalKey x with
    | none =>
        cases hk' : finalKey x' with
        | none =>
            rw [hk, hk'] at h
            simp only [String.toList_append, List.append_cancel_left_eq] at h
            exact hN (renderStateName_inj h)
        | some k' => rw [hk, hk'] at h; cases k' <;> simp [hr] at h
    | some k =>
        cases hk' : finalKey x' with
        | none => rw [hk, hk'] at h; cases k <;> simp [hr'] at h
        | some k' =>
            rw [hk, hk'] at h
            cases k <;> cases k' <;> simp at h <;>
              exact hF x x' (by rw [hk, hk']) (by rw [hk]; rfl)
  · rintro rfl; rfl

@[simp] theorem parity_split (p p' : Tile.Section4.Round3.R5Lift1J.Parity) (r r' : List Char) :
    (Tile.Section4.U4.LiftLft1R5Spelling.paritySpell p).toList ++ r =
      (Tile.Section4.U4.LiftLft1R5Spelling.paritySpell p').toList ++ r' ↔ p = p' ∧ r = r' := by
  cases p <;> cases p' <;> simp [Tile.Section4.U4.LiftLft1R5Spelling.paritySpell]

@[simp] theorem bit_split (b b' : Bool) (r r' : List Char) :
    (Tile.Section4.U4.LiftLft1R5Spelling.bitSpell b).toList ++ r =
      (Tile.Section4.U4.LiftLft1R5Spelling.bitSpell b').toList ++ r' ↔ b = b' ∧ r = r' := by
  cases b <;> cases b' <;> simp [Tile.Section4.U4.LiftLft1R5Spelling.bitSpell]

@[simp] theorem bit_toList_inj (b b' : Bool) :
    (Tile.Section4.U4.LiftLft1R5Spelling.bitSpell b).toList =
      (Tile.Section4.U4.LiftLft1R5Spelling.bitSpell b').toList ↔ b = b' := by
  cases b <;> cases b' <;> simp [Tile.Section4.U4.LiftLft1R5Spelling.bitSpell]

/-- Private base labels (one transition). -/
def privBase : LL → Bool
  | .store _ | .northPath _ | .evenJog _ | .evenDrop _ | .oddRepair _ | .returnPath _
  | .bridge _ _ => true
  | _ => false

/-- **The canonical global labels** (the image of `tag'` on the station alphabet). -/
def CanonB : GLab → Bool
  | .rdr _ _ (.lo nxt _) => !nxt
  | .rdr _ _ (.guide _) => true
  | .rdr _ _ .reset => true
  | .rdr _ _ l => isCur l
  | .prv _ _ _ (.shear l _) => privBase l
  | .prv _ _ _ l => privBase l

/-- Not a shear label. -/
def NS : GLab → Bool
  | .prv _ _ _ (.shear _ _) => false
  | _ => true

/-! ### Constructor heads of the station spellings

Every canonical station spelling (LIFT and TRAVEL alike) starts with a literal head fixed by
its label constructor (`stationTags`, indexed by `codeG`); the nineteen heads are pairwise
prefix-incomparable, so equal spellings come from the same constructor and only the
same-constructor pairs are compared field by field. -/

/-- The literal heads of the station spellings. -/
private def stationTags : List (List Char) :=
  ["c43-r1-north[north17[base,lo[".toList, "c43-r1-north[north17[base,ln[".toList,
   "c43-r1-north[north17[base,bi[".toList, "c43-r1-north[north17[base,cp[".toList,
   "c43-r1-north[north17[base,branch[".toList, "c43-r1-north[north17[base,q[".toList,
   "c43-r1-north[north17[base,d[".toList, "c43-r1-north[north17[base,sa[".toList,
   "c43-r1-north[north17[base,store[".toList, "c43-r1-north[north17[base,np[".toList,
   "c43-r1-north[north17[base,even-jog[".toList, "c43-r1-north[north17[base,even-drop[".toList,
   "c43-r1-north[north17[base,odd-repair[".toList, "c43-r1-north[north17[base,return[".toList,
   "c43-r1-north[north17[bridge,".toList, "c43-r1-guide-in[".toList,
   "c43-r1-edge[guide,".toList, "c43-r1-guide-fork[".toList, "c43-r1-reset-start[".toList]

private theorem stationTags_pairwise :
    stationTags.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide +kernel

/-- The constructor code of a LIFT station label (its index in `stationTags`). -/
private def codeG : GLab → ℕ
  | .rdr _ _ (.lo _ _) => 0
  | .rdr _ _ (.ln _) => 1
  | .rdr _ _ .bi => 2
  | .rdr _ _ .cp => 3
  | .rdr _ _ (.branch _) => 4
  | .rdr _ _ (.q _) => 5
  | .rdr _ _ (.d _) => 6
  | .rdr _ _ (.sa _) => 7
  | .prv _ _ _ (.store _) => 8
  | .prv _ _ _ (.northPath _) => 9
  | .prv _ _ _ (.evenJog _) => 10
  | .prv _ _ _ (.evenDrop _) => 11
  | .prv _ _ _ (.oddRepair _) => 12
  | .prv _ _ _ (.returnPath _) => 13
  | .prv _ _ _ (.bridge _ _) => 14
  | .rdr _ _ (.guide .entrance) => 15
  | .rdr _ _ (.guide (.edge _)) => 16
  | .rdr _ _ (.guide .fork) => 17
  | .rdr _ _ .reset => 18
  | _ => 19

private theorem codeG_lt {a : GLab} (ha : CanonB a = true) (hs : NS a = true) :
    codeG a < stationTags.length := by
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonB, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [NS] at hs) <;> simp [] at hs; done)
  | (dsimp only [codeG, stationTags]; decide)

/-- Every canonical non-shear LIFT station spelling starts with the head of its constructor. -/
private theorem spellG_head (a : GLab) (ha : CanonB a = true) (hs : NS a = true) :
    ∃ r, (spellG a).toList = stationTags[codeG a]'(codeG_lt ha hs) ++ r := by
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonB, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [NS] at hs) <;> simp [] at hs; done)
  | ((dsimp only [spellG, spellC, spellW, baseL, codeG, stationTags, Tile.Section4.U4.LiftLft1R5Spelling.northPortSpell,
        Tile.Section4.U4.LiftLft1R5Spelling.northBase, Tile.Section4.U4.LiftLft1R5Spelling.guidePortSpell, Tile.Section4.U4.LiftLft1R5Spelling.resetStartSpell]) <;> simp <;> exact ⟨_, rfl⟩)

private theorem codeG_eq {a a' : GLab} (ha : CanonB a = true) (ha' : CanonB a' = true)
    (hs : NS a = true) (hs' : NS a' = true) (h : (spellG a).toList = (spellG a').toList) :
    codeG a = codeG a' := by
  obtain ⟨r, hr⟩ := spellG_head a ha hs
  obtain ⟨r', hr'⟩ := spellG_head a' ha' hs'
  exact sep_of_pairwise stationTags_pairwise (codeG_lt ha hs) (codeG_lt ha' hs') (hr ▸ hr' ▸ h)

/-- The fields a station label carries, uniformly (absent fields at a fixed default). -/
private structure StationFields (σ : Type) where
  p : Tile.Section4.U4.DelayStructuralControl.Parity
  x : σ
  b : Bool
  n : ℕ
  e : Fin 2
  bit : Bool
  se : Tile.Section4.U4.LiftLft1R5Spelling.StoreEdge
  gi : Fin 62

/-- The fields of a LIFT station label. -/
private def fieldsG : GLab → StationFields State
  | .rdr p x l => match l with
    | .lo nxt n => ⟨p, x, false, n, 0, nxt, .saSa2, 0⟩
    | .ln e => ⟨p, x, false, 0, e, false, .saSa2, 0⟩
    | .branch b' | .q b' | .d b' | .sa b' => ⟨p, x, false, 0, 0, b', .saSa2, 0⟩
    | .guide (.edge i) => ⟨p, x, false, 0, 0, false, .saSa2, i⟩
    | _ => ⟨p, x, false, 0, 0, false, .saSa2, 0⟩
  | .prv p s b l => match l with
    | .store e => ⟨p, s, b, 0, 0, false, e, 0⟩
    | .northPath n | .oddRepair n | .returnPath n => ⟨p, s, b, n, 0, false, .saSa2, 0⟩
    | .evenJog e | .evenDrop e => ⟨p, s, b, 0, e, false, .saSa2, 0⟩
    | .bridge k o => ⟨p, s, b, 0, k, o, .saSa2, 0⟩
    | _ => ⟨p, s, b, 0, 0, false, .saSa2, 0⟩

/-- The LIFT station label with constructor code `c` and fields `F`. -/
private def buildG : ℕ → StationFields State → GLab
  | 0, F => .rdr F.p F.x (.lo F.bit F.n)
  | 1, F => .rdr F.p F.x (.ln F.e)
  | 2, F => .rdr F.p F.x .bi
  | 3, F => .rdr F.p F.x .cp
  | 4, F => .rdr F.p F.x (.branch F.bit)
  | 5, F => .rdr F.p F.x (.q F.bit)
  | 6, F => .rdr F.p F.x (.d F.bit)
  | 7, F => .rdr F.p F.x (.sa F.bit)
  | 8, F => .prv F.p F.x F.b (.store F.se)
  | 9, F => .prv F.p F.x F.b (.northPath F.n)
  | 10, F => .prv F.p F.x F.b (.evenJog F.e)
  | 11, F => .prv F.p F.x F.b (.evenDrop F.e)
  | 12, F => .prv F.p F.x F.b (.oddRepair F.n)
  | 13, F => .prv F.p F.x F.b (.returnPath F.n)
  | 14, F => .prv F.p F.x F.b (.bridge F.e F.bit)
  | 15, F => .rdr F.p F.x (.guide .entrance)
  | 16, F => .rdr F.p F.x (.guide (.edge F.gi))
  | 17, F => .rdr F.p F.x (.guide .fork)
  | 18, F => .rdr F.p F.x .reset
  | _, F => .rdr F.p F.x .missing

/-- **The one inversion**: a canonical non-shear LIFT label is rebuilt from its code and its
fields (one case split, no spelling). -/
private theorem decompG (a : GLab) (ha : CanonB a = true) (hs : NS a = true) :
    a = buildG (codeG a) (fieldsG a) := by
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonB, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [NS] at hs) <;> simp [] at hs; done)
  | rfl

/-- The store edge names separate. -/
private theorem storeEdgeSpell_toList_append_inj (e e' : Tile.Section4.U4.LiftLft1R5Spelling.StoreEdge) (r r' : List Char) :
    (Tile.Section4.U4.LiftLft1R5Spelling.storeEdgeSpell e).toList ++ r = (Tile.Section4.U4.LiftLft1R5Spelling.storeEdgeSpell e').toList ++ r' ↔ e = e' ∧ r = r' := by
  cases e <;> cases e' <;> dsimp only [Tile.Section4.U4.LiftLft1R5Spelling.storeEdgeSpell] <;> simp

/-- The bridge direction words separate. -/
private theorem outIn_toList_append_inj (o o' : Bool) (r r' : List Char) :
    (if o then "out" else "in").toList ++ r = (if o' then "out" else "in").toList ++ r' ↔
      o = o' ∧ r = r' := by
  cases o <;> cases o' <;> simp

/-- The store edge names separate (whole word). -/
private theorem storeEdgeSpell_toList_inj (e e' : Tile.Section4.U4.LiftLft1R5Spelling.StoreEdge) :
    (Tile.Section4.U4.LiftLft1R5Spelling.storeEdgeSpell e).toList = (Tile.Section4.U4.LiftLft1R5Spelling.storeEdgeSpell e').toList ↔ e = e' := by
  cases e <;> cases e' <;> dsimp only [Tile.Section4.U4.LiftLft1R5Spelling.storeEdgeSpell] <;> simp

/-- The bridge direction words separate (whole word). -/
private theorem outIn_toList_inj (o o' : Bool) :
    (if o then "out" else "in").toList = (if o' then "out" else "in").toList ↔ o = o' := by
  cases o <;> cases o' <;> simp

/-- **Injectivity of the station spelling on canonical non-shear labels.**  Equal spellings have
equal heads, so `a'` is rebuilt from the code of `a` (`decompG`); then one case split on `a`
compares the fields. -/
theorem spellG_inj_base (hN : LiftNameCodebook) (hF : LiftFinalCodebook) (a a' : GLab)
    (ha : CanonB a = true) (ha' : CanonB a' = true) (hs : NS a = true) (hs' : NS a' = true)
    (h : (spellG a).toList = (spellG a').toList) : a = a' := by
  have hc := codeG_eq ha ha' hs hs' h
  have hd := decompG a' ha' hs'
  rw [← hc] at hd
  clear hc
  generalize fieldsG a' = F at hd
  subst hd
  obtain ⟨p', x', b', n', e', bit', se', gi'⟩ := F
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonB, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [NS] at hs) <;> simp [] at hs; done)
  | ((dsimp only [codeG, buildG, CanonB, NS, privBase, isCur] at h ha' hs' ⊢) <;>
     (simp only [spellG, spellC, spellW, baseL] at h) <;>
     ((dsimp only [spellG, spellC, spellW, baseL, Tile.Section4.U4.LiftLft1R5Spelling.northPortSpell, Tile.Section4.U4.LiftLft1R5Spelling.northBase, Tile.Section4.U4.LiftLft1R5Spelling.guidePortSpell, Tile.Section4.U4.LiftLft1R5Spelling.resetStartSpell, Tile.Section4.U4.LiftLft1R5Spelling.transitionTuple, Tile.Section4.U4.LiftLft1R5Spelling.sourceStateName] at h ⊢) <;> simp (disch := decide) [name_split hN, resetToken_inj hN hF, storeEdgeSpell_toList_append_inj, outIn_toList_append_inj, storeEdgeSpell_toList_inj, outIn_toList_inj] at h ⊢ <;>
       (try simp_all [Fin.ext_iff]) <;> (try omega) <;> tauto))

theorem shear_form {a : GLab} (hs : NS a = false) :
    ∃ p s b l k, a = .prv p s b (.shear l k) := by
  rcases a with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · simp [NS] at hs
  · rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first | (simp [NS] at hs; done) | exact ⟨p, s, b, l, k, rfl⟩

theorem shear_toList (p : Tile.Section4.Round3.R5Lift1J.Parity) (s : State) (b : Bool) (l : LL)
    (k : ℕ) : (spellG (.prv p s b (.shear l k))).toList =
      "c43-r1-shear[lft,".toList ++ ((spellG (.prv p s b l)).toList ++
        ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  (dsimp only [spellG, spellC, spellW, Tile.Section4.U4.LiftLft1R5Shear.shearLabel] at ⊢) <;> simp []

/-- A non-shear canonical label is not spelled like a shear label. -/
theorem shear_ne (a : GLab) (ha : CanonB a = true) (hs : NS a = true) (rest : List Char) :
    (spellG a).toList ≠ "c43-r1-shear[lft,".toList ++ rest := by
  intro h
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ |
    ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonB, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [NS] at hs) <;> simp [] at hs; done)
  | ((dsimp only [spellG, spellC, spellW, baseL, Tile.Section4.U4.LiftLft1R5Spelling.northPortSpell, Tile.Section4.U4.LiftLft1R5Spelling.northBase, Tile.Section4.U4.LiftLft1R5Spelling.guidePortSpell, Tile.Section4.U4.LiftLft1R5Spelling.resetStartSpell] at h) <;> simp [] at h)

/-- **The LIFT_1 station spelling is injective on the canonical labels** (from the two table
codebooks). -/
theorem spellG_inj (hN : LiftNameCodebook) (hF : LiftFinalCodebook) (a a' : GLab)
    (ha : CanonB a = true) (ha' : CanonB a' = true) (h : spellG a = spellG a') : a = a' := by
  have h' := congrArg String.toList h
  cases hs : NS a <;> cases hs' : NS a'
  · obtain ⟨p, s, b, l, k, rfl⟩ := shear_form hs
    obtain ⟨p', s', b', l', k', rfl⟩ := shear_form hs'
    rw [shear_toList, shear_toList] at h'
    have h2 := (List.append_cancel_left_eq _ _ _).mp h'
    obtain ⟨hab, rfl⟩ := rsplit_comma k k' h2
    have hl : privBase l = true := by simpa [CanonB] using ha
    have hl' : privBase l' = true := by simpa [CanonB] using ha'
    have hc : ∀ (p : Tile.Section4.Round3.R5Lift1J.Parity) (s : State) (b : Bool) (l : LL),
        privBase l = true → CanonB (.prv p s b l) = true ∧ NS (.prv p s b l) = true := by
      intro p s b l hl
      rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _ <;>
        simp_all [CanonB, NS, privBase]
    have := spellG_inj_base hN hF _ _ (hc p s b l hl).1 (hc p' s' b' l' hl').1 (hc p s b l hl).2
      (hc p' s' b' l' hl').2 hab
    cases this
    rfl
  · obtain ⟨p, s, b, l, k, rfl⟩ := shear_form hs
    rw [shear_toList] at h'
    exact absurd h'.symm (shear_ne a' ha' hs' _)
  · obtain ⟨p, s, b, l, k, rfl⟩ := shear_form hs'
    rw [shear_toList] at h'
    exact absurd h' (shear_ne a ha hs _)
  · exact spellG_inj_base hN hF a a' ha ha' hs hs' h'

/-- The station alphabet: no `missing`, shears only of private labels. -/
def okL : LL → Bool
  | .missing => false
  | .shear l _ => privBase l
  | _ => true

/-- **Every face label of the fixed local station blocks is in the alphabet** (eight fixed
station shapes, not a stock). -/
theorem ents_okL : ∀ (p : Tile.Section4.Round3.R5Lift1J.Parity) (b w : Bool),
    ((ents p b w).all fun en =>
      (Tile.Section4.Round3.R5OutBtermLiftJ.dirs.all fun e =>
        match en.t e with | some l => okL l | none => true)) = true := by
  intro p b w
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem tag_canon (p : Tile.Section4.Round3.R5Lift1J.Parity) (s : State) (b : Bool) (l : LL)
    (hl : okL l = true) : CanonB (tag p s b l) = true := by
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    ⟨l, k⟩ | _ <;>
  simp_all [tag, tag', CanonB, okL, isCur, privBase]

end LiftStation

/-! ## 6. The TRAVEL station spelling (`R5TravelJ.spellG`)

The same structure as §5 with the 649-row table `TravelTrvR5Control.rows`; TRAVEL stations
are not sheared.  Carried, at the finest grain:

* `TrvNameCodebook`: `TravelTrvR5Control.stateName` is injective (column `name`);
* `TrvFinalCodebook`: a final key (live key or dormant-bad) is carried by one state only
  (column `finalKey`). -/

section TrvStation

open Tile.Section4.Round3.R5TravelJ (GLab spellG spellT baseT tag tag' entsT stockG t0Tile
  globSys mem_stockG_ctx)
open Tile.Section4.Round3.R5Lift1J (LL isCur)
open Tile.Section4.U4.TravelTrvR5Control (State step written stateName finalKey renderStateName
  StateName renderFinalKey FinalKey)

/-- **Carried (table `TravelTrvR5Control.rows`, column `name`)**: state names are distinct. -/
def TrvNameCodebook : Prop := Function.Injective stateName

/-- **Carried (table `TravelTrvR5Control.rows`, column `finalKey`)**: a final key is carried by
one state only. -/
def TrvFinalCodebook : Prop :=
  ∀ x x' : State, finalKey x = finalKey x' → (finalKey x).isSome → x = x'

theorem trv_name_avoid (n : StateName) : ∀ ch ∈ (renderStateName n).toList, ¬ Delim ch := by
  intro ch hch hd
  have hall : ∀ s : String, (s.toList.all fun c => c != ',' && c != ']') = true →
      ch ∈ s.toList → False := by
    intro s hs hm
    have := List.all_eq_true.mp hs ch hm
    rcases hd with rfl | rfl <;> simp at this
  rcases n with i | m | k
  · simp only [renderStateName, String.toList_append, List.mem_append] at hch
    rcases hch with h | h
    · exact hall "TRV.q" (by decide) h
    · have hdig := digits_isDigit i ch (by simpa using h)
      rcases hd with rfl | rfl <;> simp at hdig
  · cases m
    · exact hall _ (by decide) hch
    · exact hall _ (by decide) hch
  · rcases k with k | _
    · cases k <;> exact hall _ (by decide) hch
    · exact hall _ (by decide) hch

theorem trv_renderStateName_inj {n n' : StateName}
    (h : (renderStateName n).toList = (renderStateName n').toList) : n = n' := by
  rcases n with i | m | k <;> rcases n' with j | m' | k' <;>
  (try cases m) <;> (try cases m') <;>
  (try rcases k with k | _) <;> (try rcases k' with k' | _) <;>
  (try cases k) <;> (try cases k') <;>
  simp [renderStateName, renderFinalKey, Tile.Section4.U4.TravelTrvR5Key.keyName] at h ⊢ <;> omega

theorem trv_name_split (hN : TrvNameCodebook) (x x' : State) (c c' : Char) (r r' : List Char)
    (hc : c = ',' ∨ c = ']') (hc' : c' = ',' ∨ c' = ']') :
    (Tile.Section4.U4.TravelTrvR5Control.sourceStateName x).toList ++ c :: r =
      (Tile.Section4.U4.TravelTrvR5Control.sourceStateName x').toList ++ c' :: r' ↔
        x = x' ∧ c = c' ∧ r = r' := by
  unfold Tile.Section4.U4.TravelTrvR5Control.sourceStateName
  rw [split_avoid Delim (trv_name_avoid _) (trv_name_avoid _) hc hc']
  constructor
  · rintro ⟨h, h2, h3⟩
    exact ⟨hN (trv_renderStateName_inj h), h2, h3⟩
  · rintro ⟨rfl, h2, h3⟩; exact ⟨rfl, h2, h3⟩

theorem trv_name_head (x : State) : ∃ rest,
    (Tile.Section4.U4.TravelTrvR5Control.sourceStateName x).toList =
      'T' :: 'R' :: 'V' :: '.' :: rest := by
  unfold Tile.Section4.U4.TravelTrvR5Control.sourceStateName
  rcases stateName x with i | m | k
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · cases m <;> exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩

theorem trv_keyName_head (k : Tile.Section4.U4.TravelTrvR5Key.Key) : ∃ rest,
    (Tile.Section4.U4.TravelTrvR5Key.keyName k).toList = 'T' :: 'R' :: 'V' :: rest := by
  cases k <;> exact ⟨_, by simp [Tile.Section4.U4.TravelTrvR5Key.keyName]; exact rfl⟩

theorem trv_resetToken_inj (hN : TrvNameCodebook) (hF : TrvFinalCodebook) (x x' : State) :
    (Tile.Section4.U4.TravelTrvR5Spelling.resetTokenSpell x).toList =
      (Tile.Section4.U4.TravelTrvR5Spelling.resetTokenSpell x').toList ↔ x = x' := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := trv_name_head x
    obtain ⟨r', hr'⟩ := trv_name_head x'
    unfold Tile.Section4.U4.TravelTrvR5Spelling.resetTokenSpell at h
    cases hk : finalKey x with
    | none =>
        cases hk' : finalKey x' with
        | none =>
            rw [hk, hk'] at h
            simp only [String.toList_append, List.append_cancel_left_eq] at h
            exact hN (trv_renderStateName_inj h)
        | some k' =>
            rw [hk, hk'] at h
            rcases k' with k' | _
            · obtain ⟨q, hq⟩ := trv_keyName_head k'
              simp [hr, hq] at h
            · simp [hr] at h
    | some k =>
        cases hk' : finalKey x' with
        | none =>
            rw [hk, hk'] at h
            rcases k with k | _
            · obtain ⟨q, hq⟩ := trv_keyName_head k
              simp [hr', hq] at h
            · simp [hr'] at h
        | some k' =>
            rw [hk, hk'] at h
            have hkk : k = k' := by
              rcases k with k | _ <;> rcases k' with k' | _ <;>
              (try cases k) <;> (try cases k') <;>
              simp [Tile.Section4.U4.TravelTrvR5Key.keyName] at h ⊢
            exact hF x x' (by rw [hk, hk', hkk]) (by rw [hk]; rfl)
  · rintro rfl; rfl

@[simp] theorem trv_bit_toList_inj (b b' : Bool) :
    (Tile.Section4.U4.TravelTrvR5Spelling.bitSpell b).toList =
      (Tile.Section4.U4.TravelTrvR5Spelling.bitSpell b').toList ↔ b = b' := by
  cases b <;> cases b' <;> simp [Tile.Section4.U4.TravelTrvR5Spelling.bitSpell]

@[simp] theorem trv_parity_split (p p' : Tile.Section4.Round3.R5TravelJ.Parity) (r r' : List Char) :
    (Tile.Section4.U4.TravelTrvR5Spelling.paritySpell p).toList ++ r =
      (Tile.Section4.U4.TravelTrvR5Spelling.paritySpell p').toList ++ r' ↔ p = p' ∧ r = r' := by
  cases p <;> cases p' <;> simp [Tile.Section4.U4.TravelTrvR5Spelling.paritySpell]

@[simp] theorem trv_bit_split (b b' : Bool) (r r' : List Char) :
    (Tile.Section4.U4.TravelTrvR5Spelling.bitSpell b).toList ++ r =
      (Tile.Section4.U4.TravelTrvR5Spelling.bitSpell b').toList ++ r' ↔ b = b' ∧ r = r' := by
  cases b <;> cases b' <;> simp [Tile.Section4.U4.TravelTrvR5Spelling.bitSpell]

/-- **The canonical TRAVEL labels** (no shear: TRAVEL is not sheared). -/
def CanonT : GLab → Bool
  | .rdr _ _ (.lo nxt _) => !nxt
  | .rdr _ _ (.guide _) => true
  | .rdr _ _ .reset => true
  | .rdr _ _ l => isCur l
  | .prv _ _ _ l => privBase l

/-- The constructor code of a TRAVEL station label (its index in `stationTags`). -/
private def codeTG : GLab → ℕ
  | .rdr _ _ (.lo _ _) => 0
  | .rdr _ _ (.ln _) => 1
  | .rdr _ _ .bi => 2
  | .rdr _ _ .cp => 3
  | .rdr _ _ (.branch _) => 4
  | .rdr _ _ (.q _) => 5
  | .rdr _ _ (.d _) => 6
  | .rdr _ _ (.sa _) => 7
  | .prv _ _ _ (.store _) => 8
  | .prv _ _ _ (.northPath _) => 9
  | .prv _ _ _ (.evenJog _) => 10
  | .prv _ _ _ (.evenDrop _) => 11
  | .prv _ _ _ (.oddRepair _) => 12
  | .prv _ _ _ (.returnPath _) => 13
  | .prv _ _ _ (.bridge _ _) => 14
  | .rdr _ _ (.guide .entrance) => 15
  | .rdr _ _ (.guide (.edge _)) => 16
  | .rdr _ _ (.guide .fork) => 17
  | .rdr _ _ .reset => 18
  | _ => 19

private theorem codeTG_lt {a : GLab} (ha : CanonT a = true) : codeTG a < stationTags.length := by
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonT, privBase, isCur] at ha) <;> simp [] at ha; done)
  | (dsimp only [codeTG, stationTags]; decide)

/-- Every canonical TRAVEL station spelling starts with the head of its constructor. -/
private theorem trv_spellG_head (a : GLab) (ha : CanonT a = true) :
    ∃ r, (spellG a).toList = stationTags[codeTG a]'(codeTG_lt ha) ++ r := by
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonT, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [spellG, spellT, Tile.Section4.Round3.R5Lift1J.spellW, baseT, codeTG,
        stationTags, baseT.guidePortT, Tile.Section4.U4.TravelTrvR5Spelling.northPortSpell, Tile.Section4.U4.TravelTrvR5Spelling.northBase, Tile.Section4.U4.TravelTrvR5Spelling.guidePortSpell,
        Tile.Section4.U4.TravelTrvR5Spelling.resetStartSpell]) <;> simp <;> exact ⟨_, rfl⟩)

private theorem codeTG_eq {a a' : GLab} (ha : CanonT a = true) (ha' : CanonT a' = true)
    (h : (spellG a).toList = (spellG a').toList) : codeTG a = codeTG a' := by
  obtain ⟨r, hr⟩ := trv_spellG_head a ha
  obtain ⟨r', hr'⟩ := trv_spellG_head a' ha'
  exact sep_of_pairwise stationTags_pairwise (codeTG_lt ha) (codeTG_lt ha') (hr ▸ hr' ▸ h)

/-- The fields of a TRAVEL station label. -/
private def fieldsTG : GLab → StationFields State
  | .rdr p x l => match l with
    | .lo nxt n => ⟨p, x, false, n, 0, nxt, .saSa2, 0⟩
    | .ln e => ⟨p, x, false, 0, e, false, .saSa2, 0⟩
    | .branch b' | .q b' | .d b' | .sa b' => ⟨p, x, false, 0, 0, b', .saSa2, 0⟩
    | .guide (.edge i) => ⟨p, x, false, 0, 0, false, .saSa2, i⟩
    | _ => ⟨p, x, false, 0, 0, false, .saSa2, 0⟩
  | .prv p s b l => match l with
    | .store e => ⟨p, s, b, 0, 0, false, e, 0⟩
    | .northPath n | .oddRepair n | .returnPath n => ⟨p, s, b, n, 0, false, .saSa2, 0⟩
    | .evenJog e | .evenDrop e => ⟨p, s, b, 0, e, false, .saSa2, 0⟩
    | .bridge k o => ⟨p, s, b, 0, k, o, .saSa2, 0⟩
    | _ => ⟨p, s, b, 0, 0, false, .saSa2, 0⟩

/-- The TRAVEL station label with constructor code `c` and fields `F`. -/
private def buildTG : ℕ → StationFields State → GLab
  | 0, F => .rdr F.p F.x (.lo F.bit F.n)
  | 1, F => .rdr F.p F.x (.ln F.e)
  | 2, F => .rdr F.p F.x .bi
  | 3, F => .rdr F.p F.x .cp
  | 4, F => .rdr F.p F.x (.branch F.bit)
  | 5, F => .rdr F.p F.x (.q F.bit)
  | 6, F => .rdr F.p F.x (.d F.bit)
  | 7, F => .rdr F.p F.x (.sa F.bit)
  | 8, F => .prv F.p F.x F.b (.store F.se)
  | 9, F => .prv F.p F.x F.b (.northPath F.n)
  | 10, F => .prv F.p F.x F.b (.evenJog F.e)
  | 11, F => .prv F.p F.x F.b (.evenDrop F.e)
  | 12, F => .prv F.p F.x F.b (.oddRepair F.n)
  | 13, F => .prv F.p F.x F.b (.returnPath F.n)
  | 14, F => .prv F.p F.x F.b (.bridge F.e F.bit)
  | 15, F => .rdr F.p F.x (.guide .entrance)
  | 16, F => .rdr F.p F.x (.guide (.edge F.gi))
  | 17, F => .rdr F.p F.x (.guide .fork)
  | 18, F => .rdr F.p F.x .reset
  | _, F => .rdr F.p F.x .missing

/-- **The one inversion**: a canonical TRAVEL label is rebuilt from its code and its fields. -/
private theorem decompTG (a : GLab) (ha : CanonT a = true) :
    a = buildTG (codeTG a) (fieldsTG a) := by
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonT, privBase, isCur] at ha) <;> simp [] at ha; done)
  | rfl

/-- The TRAVEL store edge names separate. -/
private theorem trv_storeEdgeSpell_toList_append_inj (e e' : Tile.Section4.U4.LiftLft1R5Spelling.StoreEdge) (r r' : List Char) :
    (Tile.Section4.U4.TravelTrvR5Spelling.storeEdgeSpell (baseT.storeEdgeT e)).toList ++ r =
      (Tile.Section4.U4.TravelTrvR5Spelling.storeEdgeSpell (baseT.storeEdgeT e')).toList ++ r' ↔ e = e' ∧ r = r' := by
  cases e <;> cases e' <;> dsimp only [baseT.storeEdgeT, Tile.Section4.U4.TravelTrvR5Spelling.storeEdgeSpell] <;> simp

/-- The TRAVEL store edge names separate (whole word). -/
private theorem trv_storeEdgeSpell_toList_inj (e e' : Tile.Section4.U4.LiftLft1R5Spelling.StoreEdge) :
    (Tile.Section4.U4.TravelTrvR5Spelling.storeEdgeSpell (baseT.storeEdgeT e)).toList =
      (Tile.Section4.U4.TravelTrvR5Spelling.storeEdgeSpell (baseT.storeEdgeT e')).toList ↔ e = e' := by
  cases e <;> cases e' <;> dsimp only [baseT.storeEdgeT, Tile.Section4.U4.TravelTrvR5Spelling.storeEdgeSpell] <;> simp

/-- **The TRAVEL station spelling is injective on the canonical labels** (from the two table
codebooks).  Equal spellings have equal heads, so `a'` is rebuilt from the code of `a`
(`decompTG`); then one case split on `a` compares the fields. -/
theorem trv_spellG_inj (hN : TrvNameCodebook) (hF : TrvFinalCodebook) (a a' : GLab)
    (ha : CanonT a = true) (ha' : CanonT a' = true) (h : spellG a = spellG a') : a = a' := by
  have h' := congrArg String.toList h
  clear h
  have hc := codeTG_eq ha ha' h'
  have hd := decompTG a' ha'
  rw [← hc] at hd
  clear hc
  generalize fieldsTG a' = F at hd
  subst hd
  obtain ⟨p', x', b', n', e', bit', se', gi'⟩ := F
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonT, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [codeTG, buildTG, CanonT, privBase, isCur] at h' ha' ⊢) <;>
     (simp only [spellG, spellT, Tile.Section4.Round3.R5Lift1J.spellW, baseT] at h') <;>
     ((dsimp only [spellG, spellT, Tile.Section4.Round3.R5Lift1J.spellW, baseT, Tile.Section4.U4.TravelTrvR5Spelling.northPortSpell, Tile.Section4.U4.TravelTrvR5Spelling.northBase, Tile.Section4.U4.TravelTrvR5Spelling.guidePortSpell, Tile.Section4.U4.TravelTrvR5Spelling.resetStartSpell, Tile.Section4.U4.TravelTrvR5Spelling.transitionTuple, Tile.Section4.U4.TravelTrvR5Spelling.sourceStateName] at h' ⊢) <;> simp (disch := decide) [baseT.guidePortT, trv_name_split hN, trv_resetToken_inj hN hF, trv_storeEdgeSpell_toList_append_inj, outIn_toList_append_inj, trv_storeEdgeSpell_toList_inj, outIn_toList_inj] at h' ⊢ <;>
       (try simp_all [Fin.ext_iff]) <;> (try omega) <;> tauto))

/-- The TRAVEL station alphabet: no `missing`, no shear. -/
def okT : LL → Bool
  | .missing => false
  | .shear _ _ => false
  | _ => true

theorem entsT_okT : ∀ (p : Tile.Section4.Round3.R5TravelJ.Parity) (b w : Bool),
    ((entsT p b w).all fun en =>
      (Tile.Section4.Round3.R5OutBtermLiftJ.dirs.all fun e =>
        match en.t e with | some l => okT l | none => true)) = true := by
  intro p b w
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem trv_tag_canon (p : Tile.Section4.Round3.R5TravelJ.Parity) (s : State) (b : Bool) (l : LL)
    (hl : okT l = true) : CanonT (tag p s b l) = true := by
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    ⟨l, k⟩ | _ <;>
  simp_all [tag, tag', CanonT, okT, isCur, privBase]

end TrvStation

/-! ## 7. `FaceRel` at the patched LIFT station map (`R5RotatedRef.fL`)

`fL r p q k next` sends the route stand-in `t0Tile p q` to the route's first tile, spelled by
the route spelling, and every other tile to its frame image.  The patched tile meets exactly
the faces the stand-in met:

* its receiving face `ym` carries the route `resetStart (p, k)`, which is the spelling of a
  station label exactly when that label is the reset of `q` (`reset_match`: the reset token of
  `q` is `routeKeyName k` when `finalRouteKey q = some k`, and the final-key codebook makes the
  token determine the state);
* its other face `zp` carries the route `tailEdge 0`, which no station label spells
  (`tail_ne`);
* the head tile has no other face (`headT_face`, a check of the fixed local route block). -/

section PatchLift

open Tile.Checker.TreeStock (ym zp)

open Tile.Section4.Round3.R5Lift1J (GLab LL spellG stockG t0Tile globSys mem_stockG_ctx ents
  relabel tag)
open Tile.Section4.Round3.R5Lift1RouteJ (LR spellR spellGR tagR headE eT luTileR)
open Tile.Section4.U4.LiftLft1R5Control (State finalKey)
open Tile.Section4.U4.LiftLft1R5Route (RouteKey)

/-- The faces of the LIFT route's first tile (fixed local block). -/
def headFaces (d : Direction 3) : Option LR :=
  if d = ym then some .resetStart else if d = zp then some (.tailEdge 0) else none

theorem headT_face : ∀ d : Direction 3, (headE eT).t d = headFaces d := by decide

theorem headT_ne_lu (p : Tile.Section4.Round3.R5Lift1J.Parity) (k : RouteKey) :
    relabel (tagR p k) (headE eT).t ≠ relabel (tagR p k) luTileR := by
  intro h
  have := congrFun h ym
  simp [relabel, headT_face, headFaces, luTileR] at this
  exact absurd this.1 (by decide)

/-- **No station label is spelled like the route's tail edge `0`.** -/
theorem tail_ne (p : Tile.Section4.Round3.R5Lift1J.Parity) (k : RouteKey) (a : GLab) :
    spellG a ≠ spellR p k (.tailEdge 0) := by
  intro h
  have h' := congrArg String.toList h
  rcases a with ⟨p', x, l⟩ | ⟨p', x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ |
    ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨l, _⟩ | _ <;>
  (dsimp only [spellG, Tile.Section4.Round3.R5Lift1J.spellC, Tile.Section4.Round3.R5Lift1J.spellW, Tile.Section4.Round3.R5Lift1J.baseL, spellR, Tile.Section4.Round3.R5Lift1RouteJ.spellWR, Tile.Section4.Round3.R5Lift1RouteJ.baseR, Tile.Section4.U4.LiftLft1R5Route.tailEdge, Tile.Section4.U4.LiftLft1R5Route.routeLabel, Tile.Section4.U4.LiftLft1R5Route.keyed, Tile.Section4.U4.LiftLft1R5Spelling.northPortSpell, Tile.Section4.U4.LiftLft1R5Spelling.northBase, Tile.Section4.U4.LiftLft1R5Spelling.guidePortSpell, Tile.Section4.U4.LiftLft1R5Spelling.resetStartSpell, Tile.Section4.U4.LiftLft1R5Shear.shearLabel] at h') <;> simp (disch := decide) [intercalate3] at h'

theorem dirR_symm_opp (r : ℕ) (e : Direction 3) : (dirR r).symm (dirR r e).opposite = e.opposite := by
  rw [← dirR_opposite, Equiv.symm_apply_apply]

/-- The station entries are never the route stand-in (every station tile has a face other than
`ym`: a check of the fixed local station blocks). -/
theorem ents_other_face : ∀ (p : Tile.Section4.Round3.R5Lift1J.Parity) (b w : Bool),
    ((ents p b w).all fun en =>
      (Tile.Section4.Round3.R5OutBtermLiftJ.dirs.any fun d => d != ym && (en.t d).isSome)) = true := by
  intro p b w
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem entry_ne_t0 (p : Tile.Section4.Round3.R5Lift1J.Parity) (s : State) (b : Bool)
    (en : Tile.Section4.Round3.R5Lift1J.Ent) (hen : en ∈ ents p b (Tile.Section4.U4.LiftLft1R5Control.written s b))
    (p' : Tile.Section4.Round3.R5Lift1J.Parity) (q : State) :
    relabel (tag p s b) en.t ≠ t0Tile p' q := by
  intro h
  have h1 := List.all_eq_true.mp (ents_other_face p b _) en hen
  obtain ⟨d, -, hd⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
  have := congrFun h d
  simp only [relabel, t0Tile, if_neg hd.1] at this
  rw [Option.map_eq_none_iff] at this
  simp [this] at hd

end PatchLift

/-! ## 8. `FaceRel` at the patched TRAVEL station map (`R5RotatedRef.fT`)

The same argument as §7: the stand-in `t0Tile p x` is sent to the reset-tail head
`tail0RL` spelled by `spellRL p k` (faces `ym` = `resetStart (p, k)`, `zp` = `tailEdge 0`). -/

section PatchTrv

open Tile.Checker.TreeStock (ym zp)
open Tile.Section4.Round3.R5TravelJ (GLab spellG stockG t0Tile globSys mem_stockG_ctx entsT
  tag liveKey spellRL tail0RL tail0J portSpell)
open Tile.Section4.Round3.R5Lift1J (LL relabel)
open Tile.Section4.U4.TravelTrvR5Control (State finalKey)

theorem tail0_ne_lu (p : Tile.Section4.Round3.R5TravelJ.Parity)
    (k : Tile.Section4.U4.TravelTrvR5Key.Key) :
    relabel (spellRL p k) tail0RL ≠ relabel (portSpell p k) Tile.Section4.Round3.R5OutBtermLiftJ.luTile := by
  intro h
  have := congrFun h ym
  simp [relabel, tail0RL, Tile.Section4.Round3.R5OutBtermLiftJ.luTile] at this
  exact absurd this.1 (by decide)

theorem trv_tail_ne (p : Tile.Section4.Round3.R5TravelJ.Parity)
    (k : Tile.Section4.U4.TravelTrvR5Key.Key) (a : GLab) :
    spellG a ≠ spellRL p k (.tailE 0) := by
  intro h
  have h' := congrArg String.toList h
  rcases a with ⟨p', x, l⟩ | ⟨p', x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ |
    ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨l, _⟩ | _ <;>
  (dsimp only [spellG, Tile.Section4.Round3.R5TravelJ.spellT, Tile.Section4.Round3.R5Lift1J.spellW, Tile.Section4.Round3.R5TravelJ.baseT, spellRL, Tile.Section4.U4.TravelTrvR5Route.tailEdge, Tile.Section4.U4.TravelTrvR5Route.routeLabel, Tile.Section4.U4.TravelTrvR5Route.keyed, Tile.Section4.U4.TravelTrvR5Spelling.northPortSpell, Tile.Section4.U4.TravelTrvR5Spelling.northBase, Tile.Section4.U4.TravelTrvR5Spelling.guidePortSpell, Tile.Section4.U4.TravelTrvR5Spelling.resetStartSpell, Tile.Section4.U4.LiftLft1R5Shear.shearLabel] at h') <;> simp (disch := decide) [Tile.Section4.Round3.R5TravelJ.baseT.guidePortT, intercalate3] at h'

theorem entsT_other_face : ∀ (p : Tile.Section4.Round3.R5TravelJ.Parity) (b w : Bool),
    ((entsT p b w).all fun en =>
      (Tile.Section4.Round3.R5OutBtermLiftJ.dirs.any fun d => d != ym && (en.t d).isSome)) = true := by
  intro p b w
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem trv_entry_ne_t0 (p : Tile.Section4.Round3.R5TravelJ.Parity) (s : State) (b : Bool)
    (en : Tile.Section4.Round3.R5Lift1J.Ent)
    (hen : en ∈ entsT p b (Tile.Section4.U4.TravelTrvR5Control.written s b))
    (p' : Tile.Section4.Round3.R5TravelJ.Parity) (x : State) :
    relabel (tag p s b) en.t ≠ t0Tile p' x := by
  intro h
  have h1 := List.all_eq_true.mp (entsT_other_face p b _) en hen
  obtain ⟨d, -, hd⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
  have := congrFun h d
  simp only [relabel, t0Tile, if_neg hd.1] at this
  rw [Option.map_eq_none_iff] at this
  simp [this] at hd

end PatchTrv

end Tile.Section4.Round3.R5SpellFaithful2

#print axioms Tile.Section4.Round3.R5SpellFaithful2.keyName_toList_inj
#print axioms Tile.Section4.Round3.R5SpellFaithful2.spellT_inj
#print axioms Tile.Section4.Round3.R5SpellFaithful2.spellFaithful_tdnRouteSys
#print axioms Tile.Section4.Round3.R5SpellFaithful2.routeLawR_native
#print axioms Tile.Section4.Round3.R5SpellFaithful2.portSpell_injective
#print axioms Tile.Section4.Round3.R5SpellFaithful2.spell_bterm_injective
#print axioms Tile.Section4.Round3.R5SpellFaithful2.portName_injective
#print axioms Tile.Section4.Round3.R5SpellFaithful2.cdLaw_native
#print axioms Tile.Section4.Round3.R5SpellFaithful2.fN_eq
#print axioms Tile.Section4.Round3.R5SpellFaithful2.retLaw_native
#print axioms Tile.Section4.Round3.R5SpellFaithful2.spellG_inj
#print axioms Tile.Section4.Round3.R5SpellFaithful2.trv_spellG_inj