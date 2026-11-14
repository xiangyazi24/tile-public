/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5SpellFaithful2

/-!
# Faithful spellings, part 3: the TDN station, its patch, and the route patches

* §1 **TDN station spelling** `R5TdnStructJ.spellG`, faithful **outright**: the TDN state
  name is `parityName p ++ ":k" ++ passName j` (no generated table), so the pass `j` is
  separated by its numeral and `keyName_toList_inj`.  `spellN_inj`, `stockN_canon`,
  `spellFaithful_tdnGlobSys`, **`tdnLawR_native`**.
* §2 **`FaceRel` at the patched TDN station map** `R5TdnSeam.fnD`: the stand-in `t0Tile j p` is
  sent to the route's first tile, whose `ym` face carries the route `resetStart j p`, the very
  string of the station reset of `(j, p)`, and whose `zp` face carries the route `tailEdge 0`,
  spelled like no station label.  **`tdnLawR_patched`**.
* §3 **`faceRel_patch_single`**: generic `FaceRel` for a face map patched at a one-face exit
  stand-in, from (N1) the patch target's turned face spells the launch, (N2) none of its other
  faces is met by a reference tile, (N3) it does not meet itself.
* §4 **TDN route patch `fRnD`**: `faceRel_fRnD`, **`routeLawR_patched`**, from the spelled
  launch seam `nextLaunch j p = lo jn pn 3` (N2: `routeN_ne_ln`; N3: `readerLU_opp`).
* §5 **TRAVEL route patch `fTR`**: `routeF_fTR`, `faceRel_fTR`, **`trvRouteLaw_patched`**, from
  the named conditions `NextLU r p k next` on the next pass's first tile.
* §6 **World-system transfer**: `FamilyLocal U S f σ Dom` (the world system contains the image
  tiles, bonds by unit-strength equality, and no foreign tile bonds to a family face) and
  **`incoming_of_local`**; `tdnLawR_world`, `routeLawR_world`: the `LegD` law fields `hL`, `hR`
  in the world system from `FamilyLocal` (and the launch seam).

No `sorry`, `axiom` or `native_decide`; `decide` only on fixed local blocks, fixed station
shapes and literal characters.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.R5RotatedRef
open Tile.Section4.Round3.R5SpellFaithful
open Tile.Section4.Round3.R5SpellFaithful2

theorem intercalate5 (s a b c d e : String) :
    String.intercalate s [a, b, c, d, e] = a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e := rfl
theorem intercalate6 (s a b c d e f : String) :
    String.intercalate s [a, b, c, d, e, f] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f := rfl
theorem intercalate7 (s a b c d e f g : String) :
    String.intercalate s [a, b, c, d, e, f, g] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f ++ s ++ g := rfl

/-! ## 1. The TDN station spelling -/

section TdnStation

open Tile.Section4.Round3.R5TdnStructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile
  globSys mem_stockG_ctx)
open Tile.Section4.Round3.R5Lift1J (LL isCur relabel)
open Tile.Section4.U4.TdnStructuralCore (Pass keyName)
open Tile.Checker.TreeStock (ym zp)

/-- The canonical TDN station labels (the image of `tag` on the station alphabet). -/
def CanonN : GLab → Bool
  | .rdr _ _ (.lo nxt _) => !nxt
  | .rdr _ _ (.guide _) => true
  | .rdr _ _ .reset => true
  | .rdr _ _ l => isCur l
  | .prv _ _ _ (.shear l _) => privBase l
  | .prv _ _ _ l => privBase l

/-- Not a shear label. -/
def NSN : GLab → Bool
  | .prv _ _ _ (.shear _ _) => false
  | _ => true

@[simp] theorem tdn_bit_toList_inj (b b' : Bool) :
    (Tile.Section4.U4.TdnStructuralCore.bitName b).toList =
      (Tile.Section4.U4.TdnStructuralCore.bitName b').toList ↔ b = b' := by
  cases b <;> cases b' <;> simp [Tile.Section4.U4.TdnStructuralCore.bitName]

@[simp] theorem tdn_bit_split (b b' : Bool) (r r' : List Char) :
    (Tile.Section4.U4.TdnStructuralCore.bitName b).toList ++ r =
      (Tile.Section4.U4.TdnStructuralCore.bitName b').toList ++ r' ↔ b = b' ∧ r = r' := by
  cases b <;> cases b' <;> simp [Tile.Section4.U4.TdnStructuralCore.bitName]

/-! ### Structural injectivity of the TDN station spelling

Every station spelling `spellG a` is `tag ++ body` with a literal `tag` fixed by the label
constructor (`tagsN`, indexed by `codeG`; the shear head `"c43-r1-shear[tdn,"` and the
placeholder `"<missing-crossing>"` are the last two).  The twenty-one tags are pairwise
prefix-incomparable (`tagsN_pairwise`, the only finite check, 210 literal pairs), so equal
spellings come from the same constructor (`sep_of_pairwise`, `codeG_eq`); the canonical shape of
a label of each code is listed once (`Shp`, `shp_of_code`), so the injectivity proof is linear in
the constructors, and on the diagonal the fields separate structurally: the parity letter
(`parityName_toList_append_inj`), the bit (`tdn_bit_split`), numerals before a delimiter
(`toDigits_append_cons`), the store edge (`storeEdge_toList_append_inj`), the bridge direction
(`inout_toList_append_inj`) and the key (`keyName_toList_inj`).  No spelling is unfolded by
`simp [f]` or `rw [f]` (under Lean 4.33 the equation lemmas of a definition with a long string
literal do not elaborate within budget); every unfolding is a `dsimp only`. -/

/-- The literal heads of the TDN station spellings, indexed by `codeG`. -/
def tagsN : List (List Char) :=
  ["c43-r1-north[north17[base,lo[".toList, "c43-r1-north[north17[base,ln[".toList,
   "c43-r1-north[north17[base,bi[".toList, "c43-r1-north[north17[base,cp[".toList,
   "c43-r1-north[north17[base,branch[".toList, "c43-r1-north[north17[base,q[".toList,
   "c43-r1-north[north17[base,d[".toList, "c43-r1-north[north17[base,sa[".toList,
   "c43-r1-north[north17[base,store[".toList, "c43-r1-north[north17[base,np[".toList,
   "c43-r1-north[north17[base,even-jog[".toList, "c43-r1-north[north17[base,even-drop[".toList,
   "c43-r1-north[north17[base,odd-repair[".toList, "c43-r1-north[north17[base,return[".toList,
   "c43-r1-north[north17[bridge,".toList, "c43-r1-guide-in[".toList, "c43-r1-edge[guide,".toList,
   "c43-r1-guide-fork[".toList, "c43-r1-reset-start[".toList, "c43-r1-shear[tdn,".toList,
   "<missing-crossing>".toList]

/-- The constructor code of a local label (its index in `tagsN`). -/
def codeL : LL → ℕ
  | .lo _ _ => 0
  | .ln _ => 1
  | .bi => 2
  | .cp => 3
  | .branch _ => 4
  | .q _ => 5
  | .d _ => 6
  | .sa _ => 7
  | .store _ => 8
  | .northPath _ => 9
  | .evenJog _ => 10
  | .evenDrop _ => 11
  | .oddRepair _ => 12
  | .returnPath _ => 13
  | .bridge _ _ => 14
  | .guide .entrance => 15
  | .guide (.edge _) => 16
  | .guide .fork => 17
  | .reset => 18
  | .shear _ _ => 19
  | .missing => 20

/-- The constructor code of a station label (the code of its local label). -/
def codeG : GLab → ℕ
  | .rdr _ _ l => codeL l
  | .prv _ _ _ l => codeL l

/-- The twenty-one heads are pairwise incomparable (210 literal prefix checks). -/
theorem tagsN_pairwise : tagsN.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeL_lt (l : LL) : codeL l < tagsN.length := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
    (dsimp only [codeL, tagsN]; decide)

theorem codeG_lt (a : GLab) : codeG a < tagsN.length := by
  cases a <;> exact codeL_lt _

/-- **Every local spelling starts with the head of its constructor** (any label, any context;
the shear and `missing` spellings included). -/
theorem spellN_head (j : Pass) (p b : Bool) (l : LL) :
    ∃ r, (spellN j p b l).toList = tagsN[codeL l]'(codeL_lt l) ++ r := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
  (dsimp only [spellN, spellBase, tagsN, codeL,
     Tile.Section4.U4.TdnStructuralCore.lo, Tile.Section4.U4.TdnStructuralCore.northBase,
     Tile.Section4.U4.TdnStructuralCore.guideIn, Tile.Section4.U4.TdnStructuralCore.guideEdge,
     Tile.Section4.U4.TdnStructuralCore.guideFork, Tile.Section4.U4.TdnStructuralCore.resetStart,
     Tile.Section4.U4.TdnStructuralCore.shearSpelling,
     Tile.Section4.U4.TdnStructuralStation.localLab, Tile.Section4.U4.TdnStructuralStation.transitionLab,
     Tile.Section4.U4.TdnStructuralStation.bridgeLab, Tile.Section4.U4.TdnStructuralStation.sa,
     Tile.Section4.U4.TdnStructuralStation.baseLab, Tile.Section4.U4.TdnStructuralStation.rawLab]
   simp) <;> exact ⟨_, rfl⟩

/-- **Every station spelling starts with the head of its constructor.** -/
theorem spellG_head (a : GLab) : ∃ r, (spellG a).toList = tagsN[codeG a]'(codeG_lt a) ++ r := by
  cases a <;> exact spellN_head _ _ _ _

/-- **Equal station spellings come from the same constructor.** -/
theorem codeG_eq {a a' : GLab} (h : (spellG a).toList = (spellG a').toList) :
    codeG a = codeG a' := by
  obtain ⟨r, hr⟩ := spellG_head a
  obtain ⟨r', hr'⟩ := spellG_head a'
  exact sep_of_pairwise tagsN_pairwise (codeG_lt a) (codeG_lt a') (hr ▸ hr' ▸ h)

/-- The store edge separates. -/
theorem storeEdge_toList_inj (e e' : Tile.Section4.U4.LiftLft1R5Spelling.StoreEdge) :
    (Tile.Section4.U4.LiftLft1R5Spelling.storeEdgeSpell e).toList =
      (Tile.Section4.U4.LiftLft1R5Spelling.storeEdgeSpell e').toList ↔ e = e' := by
  cases e <;> cases e' <;> dsimp only [Tile.Section4.U4.LiftLft1R5Spelling.storeEdgeSpell] <;> simp

theorem storeEdge_toList_append_inj (e e' : Tile.Section4.U4.LiftLft1R5Spelling.StoreEdge)
    (r r' : List Char) :
    (Tile.Section4.U4.LiftLft1R5Spelling.storeEdgeSpell e).toList ++ r =
      (Tile.Section4.U4.LiftLft1R5Spelling.storeEdgeSpell e').toList ++ r' ↔ e = e' ∧ r = r' := by
  cases e <;> cases e' <;> dsimp only [Tile.Section4.U4.LiftLft1R5Spelling.storeEdgeSpell] <;> simp

/-- The bridge direction separates. -/
theorem inout_toList_inj (o o' : Bool) :
    (if o then "out" else "in").toList = (if o' then "out" else "in").toList ↔ o = o' := by
  cases o <;> cases o' <;> simp

theorem inout_toList_append_inj (o o' : Bool) (r r' : List Char) :
    (if o then "out" else "in").toList ++ r = (if o' then "out" else "in").toList ++ r' ↔
      o = o' ∧ r = r' := by
  cases o <;> cases o' <;> simp

/-- The canonical non-shear station labels of each code (the shapes that `CanonN` and `NSN`
leave; the codes of `shear`, `missing` and of the non-canonical labels do not occur). -/
def Shp : ℕ → GLab → Prop
  | 0, a => ∃ j p n, a = .rdr j p (.lo false n)
  | 1, a => ∃ j p e, a = .rdr j p (.ln e)
  | 2, a => ∃ j p, a = .rdr j p .bi
  | 3, a => ∃ j p, a = .rdr j p .cp
  | 4, a => ∃ j p v, a = .rdr j p (.branch v)
  | 5, a => ∃ j p v, a = .rdr j p (.q v)
  | 6, a => ∃ j p v, a = .rdr j p (.d v)
  | 7, a => ∃ j p v, a = .rdr j p (.sa v)
  | 8, a => ∃ j p b e, a = .prv j p b (.store e)
  | 9, a => ∃ j p b k, a = .prv j p b (.northPath k)
  | 10, a => ∃ j p b e, a = .prv j p b (.evenJog e)
  | 11, a => ∃ j p b e, a = .prv j p b (.evenDrop e)
  | 12, a => ∃ j p b k, a = .prv j p b (.oddRepair k)
  | 13, a => ∃ j p b k, a = .prv j p b (.returnPath k)
  | 14, a => ∃ j p b k o, a = .prv j p b (.bridge k o)
  | 15, a => ∃ j p, a = .rdr j p (.guide .entrance)
  | 16, a => ∃ j p i, a = .rdr j p (.guide (.edge i))
  | 17, a => ∃ j p, a = .rdr j p (.guide .fork)
  | 18, a => ∃ j p, a = .rdr j p .reset
  | _, _ => True

/-- A canonical non-shear label has the shape of its code. -/
theorem shp_of_code (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) : Shp (codeG a) a := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) |
    _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [Shp, codeG, codeL]
     first
     | exact ⟨_, _, rfl⟩
     | exact ⟨_, _, _, rfl⟩
     | exact ⟨_, _, _, _, rfl⟩
     | exact ⟨_, _, _, _, _, rfl⟩)

set_option linter.unusedSimpArgs false in
/-- **Injectivity of the base TDN station spelling** on canonical non-shear labels. -/
theorem spellN_inj_base (a a' : GLab) (ha : CanonN a = true) (ha' : CanonN a' = true)
    (hs : NSN a = true) (hs' : NSN a' = true)
    (h : (spellG a).toList = (spellG a').toList) : a = a' := by
  have hsh := shp_of_code a' ha' hs'
  rw [← codeG_eq h] at hsh
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) |
    _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [Shp, codeG, codeL] at hsh
     first
     | obtain ⟨_, _, rfl⟩ := hsh
     | obtain ⟨_, _, _, rfl⟩ := hsh
     | obtain ⟨_, _, _, _, rfl⟩ := hsh
     | obtain ⟨_, _, _, _, _, rfl⟩ := hsh
     dsimp only [spellG, spellN, spellBase,
       Tile.Section4.U4.TdnStructuralCore.lo, Tile.Section4.U4.TdnStructuralCore.northBase,
       Tile.Section4.U4.TdnStructuralCore.stateName, Tile.Section4.U4.TdnStructuralCore.passName,
       Tile.Section4.U4.TdnStructuralCore.guideIn, Tile.Section4.U4.TdnStructuralCore.guideEdge,
       Tile.Section4.U4.TdnStructuralCore.guideFork, Tile.Section4.U4.TdnStructuralCore.resetStart,
       Tile.Section4.U4.TdnStructuralStation.localLab,
       Tile.Section4.U4.TdnStructuralStation.transitionLab,
       Tile.Section4.U4.TdnStructuralStation.transitionFields,
       Tile.Section4.U4.TdnStructuralStation.bridgeLab, Tile.Section4.U4.TdnStructuralStation.sa,
       Tile.Section4.U4.TdnStructuralStation.baseLab, Tile.Section4.U4.TdnStructuralStation.rawLab,
       List.cons_append, List.nil_append,
       intercalate1, intercalate2, intercalate3, intercalate4, intercalate5, intercalate6,
       intercalate7] at h
     simp (disch := decide) [parityName_toList_append_inj, storeEdge_toList_inj,
       storeEdge_toList_append_inj, inout_toList_inj, inout_toList_append_inj] at h ⊢
     simp_all [Fin.ext_iff])

theorem shearN_form {a : GLab} (hs : NSN a = false) :
    ∃ j p b l k, a = .prv j p b (.shear l k) := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · exact absurd hs (by simp [NSN])
  · rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first
      | exact ⟨j, p, b, l, k, rfl⟩
      | exact absurd hs (Bool.eq_true_iff_ne_false.mp rfl)
      | (simp [NSN] at hs)

theorem shearN_toList (j : Pass) (p b : Bool) (l : LL) (k : ℕ) :
    (spellG (.prv j p b (.shear l k))).toList =
      "c43-r1-shear[tdn,".toList ++ ((spellG (.prv j p b l)).toList ++
        ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  dsimp only [spellG, spellN, Tile.Section4.U4.TdnStructuralCore.shearSpelling]
  simp

/-- The shear code is the code of a shear label only (a reader shear is not canonical, a
private shear is excluded by `NSN`). -/
theorem code_ne_shear (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) : codeG a ≠ 19 := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [codeG, codeL]; omega)

theorem shearN_ne (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) (rest : List Char) :
    (spellG a).toList ≠ "c43-r1-shear[tdn,".toList ++ rest := by
  intro h
  obtain ⟨r, hr⟩ := spellG_head a
  have h19 : tagsN[19]'(by decide) = "c43-r1-shear[tdn,".toList := by
    dsimp only [tagsN]; simp
  have h2 : tagsN[codeG a]'(codeG_lt a) ++ r = tagsN[19]'(by decide) ++ rest := by
    rw [h19, ← hr, h]
  exact code_ne_shear a ha hs (sep_of_pairwise tagsN_pairwise (codeG_lt a) (by decide) h2)

/-- **The TDN station spelling is injective on the canonical labels** (outright). -/
theorem spellN_inj (a a' : GLab) (ha : CanonN a = true) (ha' : CanonN a' = true)
    (h : spellG a = spellG a') : a = a' := by
  have h' := congrArg String.toList h
  cases hs : NSN a <;> cases hs' : NSN a'
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    obtain ⟨j', p', b', l', k2, rfl⟩ := shearN_form hs'
    rw [shearN_toList, shearN_toList] at h'
    have h2 := (List.append_cancel_left_eq _ _ _).mp h'
    obtain ⟨hab, rfl⟩ := rsplit_comma k k2 h2
    have hc : ∀ (j : Pass) (p b : Bool) (l : LL) (k : ℕ),
        CanonN (.prv j p b (.shear l k)) = true →
        CanonN (.prv j p b l) = true ∧ NSN (.prv j p b l) = true := by
      intro j p b l k h
      rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _ <;>
        simp_all [CanonN, NSN, privBase]
    have := spellN_inj_base _ _ (hc j p b l k ha).1 (hc j' p' b' l' k ha').1 (hc j p b l k ha).2
      (hc j' p' b' l' k ha').2 hab
    cases this
    rfl
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    rw [shearN_toList] at h'
    exact absurd h'.symm (shearN_ne a' ha' hs' _)
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs'
    rw [shearN_toList] at h'
    exact absurd h' (shearN_ne a ha hs _)
  · exact spellN_inj_base a a' ha ha' hs hs' h'

/-- The TDN station alphabet: no `missing`, shears only of private labels. -/
def okN : LL → Bool
  | .missing => false
  | .shear l _ => privBase l
  | _ => true

theorem entsN_okN : ∀ p b : Bool,
    ((entsN p b).all fun en =>
      (Tile.Section4.Round3.R5OutBtermLiftJ.dirs.all fun e =>
        match en.t e with | some l => okN l | none => true)) = true := by
  intro p b
  cases p <;> cases b <;> decide +kernel

theorem tagN_canon (j : Pass) (p b : Bool) (l : LL) (hl : okN l = true) :
    CanonN (tag j p b l) = true := by
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    ⟨l, k⟩ | _ <;>
  simp_all [tag, CanonN, okN, isCur, privBase]

theorem stockN_canon {t : PhysicalTile 3 GLab} (ht : t ∈ stockG) {d : Direction 3} {a : GLab}
    (ha : t d = some a) : CanonN a = true := by
  unfold stockG at ht
  rcases Finset.mem_union.mp ht with h | h
  · obtain ⟨⟨j, p, b⟩, -, hc⟩ := Finset.mem_biUnion.mp h
    obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    simp only [relabel] at ha
    cases hl : en.t d with
    | none => rw [hl] at ha; cases ha
    | some l =>
        rw [hl] at ha
        cases ha
        have h1 := List.all_eq_true.mp (entsN_okN p b) en hen
        have h2 := List.all_eq_true.mp h1 d (Tile.Section4.Round3.R5OutBtermLiftJ.mem_dirs d)
        rw [hl] at h2
        exact tagN_canon j p b l h2
  · obtain ⟨⟨j, p⟩, -, rfl⟩ := Finset.mem_image.mp h
    simp only [t0Tile] at ha
    split_ifs at ha
    · cases ha; rfl

/-- **The native TDN station spelling is faithful across faces**, every turn (no codebook). -/
theorem spellFaithful_tdnGlobSys (r : ℕ) :
    SpellFaithful globSys (fun l => renderR r (spellG l)) (· ∈ globSys.tileSet) := by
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
          rw [Tile.Section4.Round3.R5TdnStructJ.globSys_tileSet] at ht hu
          rw [spellN_inj a b (stockN_canon ht ha) (stockN_canon hu hb) hg]

/-- **`TdnLawR` at the native unpatched TDN station map**, every turn, outright. -/
theorem tdnLawR_native (r : ℕ) :
    Tile.Section4.Round3.R5TdnRouteJ.TdnLawR (fun t => frameTileR r (relabel spellG t)) (dirR r)
      (imageSys globSys (fun t => frameTileR r (relabel spellG t))) := by
  rw [frameTile_relabel_eq]
  have hF := faceRel_faceMap globSys (dirR r) (dirR_opposite r) (fun l => renderR r (spellG l))
    (· ∈ globSys.tileSet) (spellFaithful_tdnGlobSys r)
  exact ⟨rfl, fun j p b en hen e =>
    incoming_imageSys globSys (fun _ => Nat.one_pos) hF
      (by rw [Tile.Section4.Round3.R5TdnStructJ.globSys_tileSet]; exact mem_stockG_ctx j p b en hen) e⟩

end TdnStation

/-! ## 2. `FaceRel` at the patched TDN station map `R5TdnSeam.fnD` -/

section PatchTdn

open Tile.Section4.Round3.R5TdnStructJ (GLab spellG stockG t0Tile globSys mem_stockG_ctx entsN tag)
open Tile.Section4.Round3.R5TdnRouteJ (spellT headE eT)
open Tile.Section4.Round3.R5Lift1J (relabel)
open Tile.Section4.Round3.R5Lift1RouteJ (LR)
open Tile.Section4.U4.TdnStructuralCore (Pass)
open Tile.Checker.TreeStock (ym zp)
open Tile.Section4.Round3.R5NativeKeyParams (frameTile)

def headFacesN (d : Direction 3) : Option LR :=
  if d = ym then some .resetStart else if d = zp then some (.tailEdge 0) else none

theorem headTN_face : ∀ d : Direction 3, (headE eT).t d = headFacesN d := by decide

theorem resetN_match (j : Pass) (p : Bool) (a : GLab) (ha : CanonN a = true) :
    spellG a = spellT j p .resetStart ↔ a = .rdr j p .reset := by
  have hr : spellT j p .resetStart = spellG (.rdr j p .reset) := rfl
  rw [hr]
  exact ⟨fun h => spellN_inj a _ ha rfl h, fun h => h ▸ rfl⟩

/-- **A tagged list never agrees with a list headed by a tag incomparable with every tag.** -/
theorem ne_of_all_incomp {tags : List (List Char)} {X : List Char}
    (hX : ∀ t ∈ tags, ¬ t <+: X ∧ ¬ X <+: t) {i : ℕ} (hi : i < tags.length) {r r' : List Char} :
    tags[i] ++ r ≠ X ++ r' := by
  intro h
  have h1 : tags[i] <+: X ++ r' := h ▸ List.prefix_append _ _
  have h2 : X <+: X ++ r' := List.prefix_append _ _
  have hm := hX tags[i] (List.getElem_mem hi)
  rcases List.prefix_or_prefix_of_prefix h1 h2 with h3 | h3
  · exact hm.1 h3
  · exact hm.2 h3

/-- The literal heads of the TDN route spellings of **every** label, indexed by `codeT`
(`R5SpellFaithful2.codeT`): the launch head is refined to the `lo` station head
`"c43-r1-north[north17[base,lo["`, the shear head to `"c43-r1-shear[tdn,"`, and the
placeholder `"<missing-crossing>"` is the thirteenth. -/
def tagsR : List (List Char) :=
  ["c43-r1-reset-start[".toList, "c43-r1-edge[tail,".toList, "c43-r1-reset-tail-fork[".toList,
   "c43-r1-reset-lower[".toList, "c43-r1-edge[lower,".toList, "c43-r1-reset-west-in[".toList,
   "c43-r1-edge[west,".toList, "c43-r1-reset-arrive[".toList, "c43-r1-reset-upper[".toList,
   "c43-r1-edge[head,".toList, "c43-r1-north[north17[base,lo[".toList, "c43-r1-shear[tdn,".toList,
   "<missing-crossing>".toList]

theorem codeT_ltR (l : LR) : codeT l < tagsR.length := by
  cases l <;> (dsimp only [codeT, tagsR]; decide)

/-- **Every TDN route spelling starts with the head of its constructor** (any label). -/
theorem spellT_head (j : Pass) (p : Bool) (l : LR) :
    ∃ r, (spellT j p l).toList = tagsR[codeT l]'(codeT_ltR l) ++ r := by
  cases l <;>
  (dsimp only [spellT, tagsR, codeT, Tile.Section4.U4.TdnStructuralCore.resetStart,
     Tile.Section4.U4.TdnStructuralRoute.tailEdge, Tile.Section4.U4.TdnStructuralRoute.tailFork,
     Tile.Section4.U4.TdnStructuralRoute.lowerStart, Tile.Section4.U4.TdnStructuralRoute.lowerEdge,
     Tile.Section4.U4.TdnStructuralRoute.westIn, Tile.Section4.U4.TdnStructuralRoute.westEdge,
     Tile.Section4.U4.TdnStructuralRoute.westArrive, Tile.Section4.U4.TdnStructuralRoute.upperStart,
     Tile.Section4.U4.TdnStructuralRoute.headEdge, Tile.Section4.U4.TdnStructuralRoute.routeLabel,
     Tile.Section4.U4.TdnStructuralRoute.keyed, Tile.Section4.U4.TdnStructuralCore.shearSpelling,
     Tile.Section4.U4.TdnStructuralCore.nextLaunch, Tile.Section4.U4.TdnStructuralCore.lo,
     Tile.Section4.U4.TdnStructuralCore.q6serLaunch, Tile.Section4.U4.TdnStructuralCore.northBase,
     intercalate1, intercalate2, intercalate3, intercalate4]
   (try split) <;> simp) <;> exact ⟨_, rfl⟩

/-- No station label is spelled like the route `tailEdge 0` (its head `"c43-r1-edge[tail,"` is
incomparable with every station head). -/
theorem tailN_ne (j : Pass) (p : Bool) (a : GLab) : spellG a ≠ spellT j p (.tailEdge 0) := by
  intro h
  obtain ⟨r, hr⟩ := spellG_head a
  obtain ⟨r', hr'⟩ := spellT_head j p (.tailEdge 0)
  have hX : ∀ t ∈ tagsN, ¬ t <+: "c43-r1-edge[tail,".toList ∧
      ¬ "c43-r1-edge[tail,".toList <+: t := by decide
  have h1 : tagsR[codeT (.tailEdge 0)]'(codeT_ltR _) = "c43-r1-edge[tail,".toList := by
    dsimp only [tagsR, codeT]; simp
  rw [h1] at hr'
  exact ne_of_all_incomp hX (codeG_lt a) (hr.symm.trans ((congrArg String.toList h).trans hr'))

theorem frameTile_side (s : Tile.ATAM.R5Service.Side) (t : PhysicalTile 3 String) :
    frameTile s t = frameTileR s.val t := by
  have : sideOf s.val = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
  simp only [frameTileR, this]

theorem entsN_other_face : ∀ p b : Bool,
    ((entsN p b).all fun en =>
      (Tile.Section4.Round3.R5OutBtermLiftJ.dirs.any fun d => d != ym && (en.t d).isSome)) = true := by
  intro p b
  cases p <;> cases b <;> decide +kernel

theorem entryN_ne_t0 (j : Pass) (p b : Bool) (en : Tile.Section4.Round3.R5Lift1J.Ent)
    (hen : en ∈ entsN p b) (j' : Pass) (p' : Bool) : relabel (tag j p b) en.t ≠ t0Tile j' p' := by
  intro h
  have h1 := List.all_eq_true.mp (entsN_other_face p b) en hen
  obtain ⟨d, -, hd⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
  have := congrFun h d
  simp only [relabel, t0Tile, if_neg hd.1] at this
  rw [Option.map_eq_none_iff] at this
  simp [this] at hd

end PatchTdn

/-! ## 3. Route patches: a generic `FaceRel` for a one-face stand-in

A route's exit stand-in `a` has a single face `dz` (the launch).  Patching the face map `F` at
`a` by a tile `N` keeps `FaceRel` when (N1) `N`'s turned `dz` face spells the launch, (N2) no
other face of `N` is met by any reference tile, and (N3) `N` does not meet itself across a
face. -/

section PatchGeneric

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

theorem perm_symm_opp (σ : Equiv.Perm (Direction 3)) (hopp : ∀ e, σ e.opposite = (σ e).opposite)
    (e : Direction 3) : σ.symm (σ e).opposite = e.opposite := by
  rw [← hopp, Equiv.symm_apply_apply]

theorem faceRel_patch_single (S : System 3 La) (σ : Equiv.Perm (Direction 3))
    (hopp : ∀ e, σ e.opposite = (σ e).opposite) (g : La → Lb)
    (hg : SpellFaithful S g (· ∈ S.tileSet)) (a : PhysicalTile 3 La) (haS : a ∈ S.tileSet)
    (dz : Direction 3) (lam : La) (ha : ∀ d, a d = if d = dz then some lam else none)
    (N : PhysicalTile 3 Lb) (N1 : N (σ dz) = some (g lam))
    (N2 : ∀ d, d ≠ σ dz → ∀ c, N d = some c → ∀ t ∈ S.tileSet, faceMap σ g t d.opposite ≠ some c)
    (N3 : ∀ d, N d.opposite = N d → N d = none) :
    FaceRel S (patch (faceMap σ g) a N) σ (· ∈ S.tileSet) := by
  have hF := faceRel_faceMap S σ hopp g (· ∈ S.tileSet) hg
  have hpa : patch (faceMap σ g) a N a = N := patch_self _ _ _
  have hpt : ∀ t, t ≠ a → patch (faceMap σ g) a N t = faceMap σ g t := fun t h => patch_ne _ _ _ h
  have hFa : ∀ e, faceMap σ g a (σ e) = (a e).map g := by
    intro e; simp [faceMap]
  intro u hu e t ht
  by_cases hua : u = a <;> by_cases hta : t = a
  · -- both patched
    rw [hua, hta, hpa]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := N3 (σ e) (by rw [← hopp] at h1 ⊢; exact h1)
      rw [h3] at h2; cases h2
    · rintro ⟨h1, h2⟩
      have hd : e = dz := by
        by_contra hne; rw [ha, if_neg hne] at h2; cases h2
      have hne : e.opposite ≠ dz := by rw [hd]; exact Direction.opposite_ne_self dz
      rw [ha, ha, if_pos hd, if_neg hne] at h1
      cases h1
  · -- u patched, t not
    rw [hua, hpa, hpt t hta]
    by_cases hd : e = dz
    · have hN : N (σ e) = faceMap σ g a (σ e) := by
        rw [hFa, ha, if_pos hd, hd, N1]; rfl
      rw [hN]
      exact hF a haS e t ht
    · have hae : a e = none := by rw [ha, if_neg hd]
      rw [hae]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h2
        exact (N2 (σ e) (fun h => hd (σ.injective h)) c hc t ht (h1.trans hc)).elim
      · rintro ⟨-, h2⟩; cases h2
  · -- t patched, u not
    rw [hta, hpa, hpt u hua]
    by_cases hd : e.opposite = dz
    · have hN : N (σ e).opposite = faceMap σ g a (σ e).opposite := by
        rw [← hopp, hFa, ha, if_pos hd, hd, N1]; rfl
      rw [hN]
      exact hF u hu e a haS
    · have hae : a e.opposite = none := by rw [ha, if_neg hd]
      rw [hae]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h2
        have hne : (σ e).opposite ≠ σ dz := by
          rw [← hopp]; exact fun h => hd (σ.injective h)
        have := N2 (σ e).opposite hne c (h1.trans hc) u hu
        rw [Direction.opposite_opposite] at this
        exact (this hc).elim
      · rintro ⟨h1, h2⟩
        rw [← h1] at h2; cases h2
  · rw [hpt u hua, hpt t hta]
    exact hF u hu e t ht

end PatchGeneric

/-! ## 4. The TDN route patch `R5TdnSeam.fRnD`

The exit stand-in `luTileR` of `(j, p)` (single face `zm`, label `launch`) is sent to the next
pass's first reader LU, station-spelled.  (N1) is the spelled launch seam
`TdnStructuralCore.nextLaunch j p = lo jn pn 3` (a hypothesis of the pass pairing: `jn = j + 1`,
`pn = !p` below pass 12); (N2) the LU's other face `xp` carries a station `ln` label, spelled
like no TDN route label (`routeN_ne_ln`); (N3) the LU has no two opposite faces. -/

section PatchTdnRoute

open Tile.Section4.Round3.R5TdnRouteJ (spellT spellGR GR routeSys tagR luTileR luE luE_mem
  mem_stockR stockR)
open Tile.Section4.Round3.R5Lift1J (relabel readerTileL)
open Tile.Section4.U4.TdnStructuralCore (Pass)
open Tile.Checker.TreeStock (zm xp)
open Tile.Section4.Round3.R5NativeKeyParams (frameTile)

/-- No TDN route label is spelled like a station `ln` label (the station head
`"c43-r1-north[north17[base,ln["` is incomparable with every route head, the launch head
`"c43-r1-north[north17[base,lo["` included). -/
theorem routeN_ne_ln (j : Pass) (p : Bool) (l : Tile.Section4.Round3.R5Lift1RouteJ.LR)
    (jn : Pass) (pn : Bool) :
    spellT j p l ≠ Tile.Section4.Round3.R5TdnStructJ.spellG (.rdr jn pn (.ln 0)) := by
  intro h
  obtain ⟨r, hr⟩ := spellT_head j p l
  obtain ⟨r', hr'⟩ := spellG_head (.rdr jn pn (.ln 0))
  have hX : ∀ t ∈ tagsR, ¬ t <+: "c43-r1-north[north17[base,ln[".toList ∧
      ¬ "c43-r1-north[north17[base,ln[".toList <+: t := by decide
  have h1 : tagsN[codeG (.rdr jn pn (.ln 0))]'(codeG_lt _) =
      "c43-r1-north[north17[base,ln[".toList := by
    dsimp only [tagsN, codeG, codeL]; simp
  rw [h1] at hr'
  exact ne_of_all_incomp hX (codeT_ltR l) (hr.symm.trans ((congrArg String.toList h).trans hr'))

theorem readerLU_opp : ∀ e : Direction 3,
    (readerTileL false .lu e).isSome = true → readerTileL false .lu e.opposite = none := by decide

end PatchTdnRoute

/-! ## 5. The TRAVEL route patch `R5RotatedRef.fTR`

Through `routeF`, the patched string map is the face map of `portSpell p k` patched at the
reference exit stand-in `luTile` (single face `zm`, port `launch`).  The conditions (N1)–(N3)
on the next pass's first tile are named (`NextLU`). -/

section PatchTrvRoute

open Tile.Section4.Round3.R5TravelJ (routeF portSpell)
open Tile.Section4.Round3.R5OutBtermLiftJ (luTile refSys tileOf_mem)
open Tile.Section4.Round3.R5Lift1J (relabel)
open Tile.Section4.U4.FamilySelectKeyedRouteStructural (Port zm)

theorem relabel_injective {α β : Type} {g : α → β} (hg : Function.Injective g) :
    Function.Injective (relabel g : PhysicalTile 3 α → PhysicalTile 3 β) := by
  intro a b h
  funext d
  exact Option.map_injective hg (congrFun h d)

theorem routeF_fTR (r : ℕ) (p : Tile.Section4.Round3.R5TravelJ.Parity)
    (k : Tile.Section4.U4.TravelTrvR5Key.Key) (next : PhysicalTile 3 String) :
    routeF (fTR r p k next) p k =
      patch (faceMap (dirR r) (fun l => renderR r (portSpell p k l))) luTile next := by
  funext t
  unfold routeF fTR patch
  by_cases h : t = luTile
  · subst h; simp
  · have h2 : relabel (portSpell p k) t ≠ relabel (portSpell p k) luTile :=
      fun e => h (relabel_injective (portSpell_injective p k) e)
    rw [if_neg h2, if_neg h]
    exact congrFun (frameTile_relabel_eq r (portSpell p k)) t

/-- **The next pass's first tile, as a patch target** for the exit stand-in of key `k`
(conditions (N1)–(N3) of `faceRel_patch_single`). -/
structure NextLU (r : ℕ) (p : Tile.Section4.Round3.R5TravelJ.Parity)
    (k : Tile.Section4.U4.TravelTrvR5Key.Key) (N : PhysicalTile 3 String) : Prop where
  launch : N (dirR r zm) = some (renderR r (portSpell p k .launch))
  apart : ∀ d, d ≠ dirR r zm → ∀ c, N d = some c → ∀ t ∈ refSys.tileSet,
    faceMap (dirR r) (fun l => renderR r (portSpell p k l)) t d.opposite ≠ some c
  noSelf : ∀ d, N d.opposite = N d → N d = none

/-- **`FaceRel` at the patched TRAVEL route map.** -/
theorem faceRel_fTR (r : ℕ) (p : Tile.Section4.Round3.R5TravelJ.Parity)
    (k : Tile.Section4.U4.TravelTrvR5Key.Key) (next : PhysicalTile 3 String)
    (hN : NextLU r p k next) :
    FaceRel refSys (routeF (fTR r p k next) p k) (dirR r) (· ∈ refSys.tileSet) := by
  rw [routeF_fTR]
  exact faceRel_patch_single refSys (dirR r) (dirR_opposite r) _
    (spellFaithful_of_injective _ ((renderR_injective r).comp (portSpell_injective p k)) _)
    luTile (tileOf_mem .lu) zm .launch
    (fun d => by by_cases h : d = zm <;> simp [luTile, h]) next hN.launch hN.apart hN.noSelf

end PatchTrvRoute

/-! ## 6. From the image system to the world system

The law witnesses above live in image systems.  A law in the world system `U` (the native
simulator) follows from the same `FaceRel` once `U` agrees with the image system on the
receivers that matter: `U` contains the image tiles and **no other tile of `U` bonds to a
patched or unpatched family tile across a family face** (`FamilyLocal`).  This is a fact about
the whole platform stock (foreign families carry no family label), stated here by name. -/

section Transfer

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

/-- **Family locality in a world system `U`**: every `U` tile that bonds to `f u` across `σ e`
is an image tile, and every image tile is a `U` tile; `U` bonds are unit-strength equalities. -/
structure FamilyLocal (U : System 3 Lb) (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 Lb)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop) : Prop where
  bond : ∀ a b, 0 < U.glue.interactionLaw.strength a b ↔ a = b ∧ b.isSome
  sub : S.tileSet.image f ⊆ U.tileSet
  local_ : ∀ u, Dom u → ∀ e, ∀ x ∈ U.tileSet,
    0 < U.glue.interactionLaw.strength (x (σ e).opposite) (f u (σ e)) → x ∈ S.tileSet.image f

/-- **The receivers in `U` are the image receivers** under family locality. -/
theorem incoming_of_local (U : System 3 Lb) (S : System 3 La) (hS : ∀ l, 0 < S.glue.strength l)
    {f : PhysicalTile 3 La → PhysicalTile 3 Lb} {σ : Direction 3 → Direction 3}
    {Dom : PhysicalTile 3 La → Prop} (h : FaceRel S f σ Dom) (hL : FamilyLocal U S f σ Dom)
    {u : PhysicalTile 3 La} (hu : Dom u) (e : Direction 3) :
    incomingTiles U (f u) (σ e) = (incomingTiles S u e).image f := by
  rw [← incoming_imageSys S hS h hu e]
  ext x
  simp only [incomingTiles, Finset.mem_filter, imageSys_tileSet]
  constructor
  · rintro ⟨hx, hpos⟩
    refine ⟨hL.local_ u hu e x hx hpos, ?_⟩
    exact (pos_bond_iff unitGlue (fun _ => Nat.one_pos) _ _).mpr ((hL.bond _ _).mp hpos)
  · rintro ⟨hx, hpos⟩
    exact ⟨hL.sub hx, (hL.bond _ _).mpr ((pos_bond_iff unitGlue (fun _ => Nat.one_pos) _ _).mp hpos)⟩

end Transfer

end Tile.Section4.Round3.R5SpellFaithful3

#print axioms Tile.Section4.Round3.R5SpellFaithful3.spellN_inj_base
#print axioms Tile.Section4.Round3.R5SpellFaithful3.spellN_inj
#print axioms Tile.Section4.Round3.R5SpellFaithful3.spellFaithful_tdnGlobSys
#print axioms Tile.Section4.Round3.R5SpellFaithful3.tdnLawR_native
#print axioms Tile.Section4.Round3.R5SpellFaithful3.faceRel_patch_single
#print axioms Tile.Section4.Round3.R5SpellFaithful3.faceRel_fTR
#print axioms Tile.Section4.Round3.R5SpellFaithful3.incoming_of_local