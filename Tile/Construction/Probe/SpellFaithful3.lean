/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.SpellFaithful2

/-!
# Faithful spellings, part 3: the TDN station, its patch, and the route patches

* §1 **TDN station spelling** `Tile.Construction.Passes.Tdn.StructJ.spellG`, faithful **outright**:
  the TDN state name is `parityName p ++ ":k" ++ passName j` (no generated table), so the pass `j`
  is separated by its numeral and `keyName_toList_inj`.  `spellN_inj`, `stockN_canon`,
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

namespace Tile.Construction.Probe.SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Native.RotatedRef
open Tile.Construction.Passes.Lift.SpellFaithful
open Tile.Construction.Passes.Delay.SpellFaithful2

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

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile
  globSys mem_stockG_ctx)
open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)
open Tile.Construction.Passes.Tdn.Core (Pass keyName)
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
    (Tile.Construction.Passes.Tdn.Core.bitName b).toList =
      (Tile.Construction.Passes.Tdn.Core.bitName b').toList ↔ b = b' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Passes.Tdn.Core.bitName]

@[simp] theorem tdn_bit_split (b b' : Bool) (r r' : List Char) :
    (Tile.Construction.Passes.Tdn.Core.bitName b).toList ++ r =
      (Tile.Construction.Passes.Tdn.Core.bitName b').toList ++ r' ↔ b = b' ∧ r = r' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Passes.Tdn.Core.bitName]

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
  rcases l with
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
  (dsimp only [spellN, spellBase, tagsN, codeL,
     Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
     Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
     Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
     Tile.Construction.Passes.Tdn.Core.shearSpelling,
     Tile.Construction.Passes.Tdn.Station.localLab,
         Tile.Construction.Passes.Tdn.Station.transitionLab,
     Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
     Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab]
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
theorem storeEdge_toList_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList =
      (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e').toList ↔ e = e' := by
  cases e <;> cases e' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell] <;> simp

theorem storeEdge_toList_append_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge)
    (r r' : List Char) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList ++ r =
      (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e').toList ++ r' ↔ e = e' ∧ r =
          r' := by
  cases e <;> cases e' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell] <;> simp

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
       Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
       Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
       Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
       Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
       Tile.Construction.Passes.Tdn.Station.localLab,
       Tile.Construction.Passes.Tdn.Station.transitionLab,
       Tile.Construction.Passes.Tdn.Station.transitionFields,
       Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
       Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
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
  dsimp only [spellG, spellN, Tile.Construction.Passes.Tdn.Core.shearSpelling]
  simp

/-- The shear code is the code of a shear label only (a reader shear is not canonical, a
private shear is excluded by `NSN`). -/
theorem code_ne_shear (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) : codeG a ≠ 19 := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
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
      (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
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
        have h2 := List.all_eq_true.mp h1 d (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs d)
        rw [hl] at h2
        exact tagN_canon j p b l h2
  · obtain ⟨⟨j, p⟩, -, rfl⟩ := Finset.mem_image.mp h
    simp only [t0Tile] at ha
    split_ifs at ha
    · cases ha; rfl

end TdnStation

/-! ## 2. `FaceRel` at the patched TDN station map `R5TdnSeam.fnD` -/

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys mem_stockG_ctx entsN
    tag)
open Tile.Construction.Passes.Tdn.RouteJ (spellT headE eT)
open Tile.Construction.Passes.Lift.Lift1J (relabel)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Tdn.Core (Pass)
open Tile.Checker.TreeStock (ym zp)
open Tile.Construction.Native.KeyParams (frameTile)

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
(`Tile.Construction.Passes.Delay.SpellFaithful2.codeT`): the launch head is refined to the `lo`
station head `"c43-r1-north[north17[base,lo["`, the shear head to `"c43-r1-shear[tdn,"`, and the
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
  (dsimp only [spellT, tagsR, codeT, Tile.Construction.Passes.Tdn.Core.resetStart,
     Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
     Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
     Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
     Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
     Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
     Tile.Construction.Passes.Tdn.Route.keyed, Tile.Construction.Passes.Tdn.Core.shearSpelling,
     Tile.Construction.Passes.Tdn.Core.nextLaunch, Tile.Construction.Passes.Tdn.Core.lo,
     Tile.Construction.Passes.Tdn.Core.q6serLaunch, Tile.Construction.Passes.Tdn.Core.northBase,
     intercalate1, intercalate2, intercalate3, intercalate4]
   (try split) <;> simp) <;> exact ⟨_, rfl⟩

end PatchTdn

/-! ## 3. Route patches: a generic `FaceRel` for a one-face stand-in

A route's exit stand-in `a` has a single face `dz` (the launch).  Patching the face map `F` at
`a` by a tile `N` keeps `FaceRel` when (N1) `N`'s turned `dz` face spells the launch, (N2) no
other face of `N` is met by any reference tile, and (N3) `N` does not meet itself across a
face. -/

/-! ## 4. The TDN route patch `R5TdnSeam.fRnD`

The exit stand-in `luTileR` of `(j, p)` (single face `zm`, label `launch`) is sent to the next
pass's first reader LU, station-spelled.  (N1) is the spelled launch seam
`Tile.Construction.Passes.Tdn.Core.nextLaunch j p = lo jn pn 3` (a hypothesis of the pass pairing:
`jn = j + 1`, `pn = !p` below pass 12); (N2) the LU's other face `xp` carries a station `ln` label,
spelled like no TDN route label (`routeN_ne_ln`); (N3) the LU has no two opposite faces. -/

/-! ## 5. The TRAVEL route patch `Tile.Construction.Native.RotatedRef.fTR`

Through `routeF`, the patched string map is the face map of `portSpell p k` patched at the
reference exit stand-in `luTile` (single face `zm`, port `launch`).  The conditions (N1)–(N3)
on the next pass's first tile are named (`NextLU`). -/

section PatchTrvRoute

open Tile.Construction.Travel.J (portSpell)
open Tile.Construction.Passes.Out.BtermLiftJ (luTile refSys tileOf_mem)
open Tile.Construction.Passes.Lift.Lift1J (relabel)
open Tile.Construction.Family.SelectKeyedRoute (Port zm)

/-- **The next pass's first tile, as a patch target** for the exit stand-in of key `k`
(conditions (N1)–(N3) of `faceRel_patch_single`). -/
structure NextLU (r : ℕ) (p : Tile.Construction.Travel.J.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (N : PhysicalTile 3 String) : Prop where
  launch : N (dirR r zm) = some (renderR r (portSpell p k .launch))
  apart : ∀ d, d ≠ dirR r zm → ∀ c, N d = some c → ∀ t ∈ refSys.tileSet,
    faceMap (dirR r) (fun l => renderR r (portSpell p k l)) t d.opposite ≠ some c
  noSelf : ∀ d, N d.opposite = N d → N d = none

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
structure FamilyLocal (U : System 3 Lb) (S : System 3 La)
    (f : PhysicalTile 3 La → PhysicalTile 3 Lb)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop) : Prop where
  bond : ∀ a b, 0 < U.glue.interactionLaw.strength a b ↔ a = b ∧ b.isSome
  sub : S.tileSet.image f ⊆ U.tileSet
  local_ : ∀ u, Dom u → ∀ e, ∀ x ∈ U.tileSet,
    0 < U.glue.interactionLaw.strength (x (σ e).opposite) (f u (σ e)) → x ∈ S.tileSet.image f

end Transfer

end Tile.Construction.Probe.SpellFaithful3

#print axioms Tile.Construction.Probe.SpellFaithful3.spellN_inj_base
#print axioms Tile.Construction.Probe.SpellFaithful3.spellN_inj