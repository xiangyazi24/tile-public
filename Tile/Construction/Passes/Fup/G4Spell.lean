/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.G4Codec
public import Tile.Construction.Passes.Fup.G4SpellInj
import all Tile.Construction.Passes.Fup.G4Codec
import all Tile.Construction.Passes.Fup.G4SpellInj
import all Init.Prelude
import all Init.Core
import all Init.Data.Bool
import all Init.Data.Zero
import all Init.Data.Cast
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.Int.Basic
import all Init.Data.Fin.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas
import all Init.Data.List.FinRange
import all Init.Data.List.OfFn
import all Init.Data.Array.Basic
import all Init.Data.Array.DecidableEq
import all Init.GetElem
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

@[expose] public section


/-!
# G4 step 3: `labelName` from `fupSpell`

The FUP{side} name of code `i` is the construction's spelling of the label the codec decodes:

  `labelNameG side i := Tile.Construction.Passes.Fup.TypedFamily.fupSpell side (dec i)`.

`FupSpellingData` (the 254 blocks of pinned names and their order certificates) and `tailName` are
not read.

* **Shape** (`labelNameG_eq`): FAN's two launch codes `7884`/`7885` (`enc (.fan p)`) keep the FAN
  namespace (`fanEvenG`/`fanOddG`, as `Tile.Construction.Passes.Fup.String.fanEven`/`fanOdd`); every
  other code is `fupPrefixG side ++ tailG i`, `tailG i := tailT (dec i)`.  This is
  `Tile.Construction.Passes.Fup.String.labelName`'s shape with `tailName` replaced by `tailG` and
  the numerals `4574`/`4611` by `7884`/`7885`, so the consumers that unfold `labelName` keep their
  proofs.
* **Every decoded code is a family member** (`dec_fam`): `dec c = toLab f` for some `f : Fam`, block
  by block from the decoders (`rdrOf`, `fixOf`, `prvOf`, `termOf`, `routeOf` by its branch lemmas),
  no label list read.
* **Injectivity** (`labelNameG_injective`): the namespaces separate FAN from FUP (`apart_ne`), and
  on the FUP codes `tailG a = tailG b` gives the same family member
  (`Tile.Construction.Passes.Fup.G4SpellInj.spellFam_injective`, the grammar lemma G4-d), hence `dec
  a = dec b`, hence `a = b` (`enc_dec`).

Plain file, not imported by `Tile` (the consumers move in step 4).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Spell

open Tile.Construction.Passes.Lift.Lift1J (Parity LL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)
open Tile.Construction.Passes.Fup.TypedFamily (FupLab)
open Tile.Construction.Passes.Fup.G4Codec
open Tile.Construction.Passes.Fup.G4SpellInj (Fam toLab tailT spellFam spellFam_injective)
open Tile.Construction.Passes.Fan.SpellInj (Apart apart_ne)

/-! ## 1. The codec is a bijection onto `0 … 7887` -/

theorem enc_dec (c : ℕ) (hc : c < 7888) : enc (dec c) = c := by
  unfold dec
  split_ifs
  · show 876 * (c / 876) + enc0 (dec0 (c % 876)) = c
    rw [enc0_dec0 _ (Nat.mod_lt _ (by decide))]
    omega
  · show 7884 + parityBit .even = c
    simp only [parityBit]
    omega
  · show 7884 + parityBit .odd = c
    simp only [parityBit]
    omega
  · show 7886 + parityBit .even = c
    simp only [parityBit]
    omega
  · show 7886 + parityBit .odd = c
    simp only [parityBit]
    omega

/-! ## 2. Every decoded code is a family member -/

/-- Try every family constructor as the witness. -/
macro "fam_wit" : tactic => `(tactic| first
  | exact ⟨.lo _ _ _, rfl⟩
  | exact ⟨.ln _ _ _, rfl⟩
  | exact ⟨.bi _ _, rfl⟩
  | exact ⟨.cp _ _, rfl⟩
  | exact ⟨.branch _ _ _, rfl⟩
  | exact ⟨.q _ _ _, rfl⟩
  | exact ⟨.d _ _ _, rfl⟩
  | exact ⟨.sa _ _ _, rfl⟩
  | exact ⟨.gIn _ _, rfl⟩
  | exact ⟨.gEdge _ _ _, rfl⟩
  | exact ⟨.gFork _ _, rfl⟩
  | exact ⟨.reset _ _, rfl⟩
  | exact ⟨.store _ _ _ _, rfl⟩
  | exact ⟨.np _ _ _ _, rfl⟩
  | exact ⟨.jog _ _ _ _, rfl⟩
  | exact ⟨.drop _ _ _ _, rfl⟩
  | exact ⟨.rep _ _ _ _, rfl⟩
  | exact ⟨.ret _ _ _ _, rfl⟩
  | exact ⟨.bridge _ _ _ _ _, rfl⟩
  | exact ⟨.shNp _ _ _ _ _, rfl⟩
  | exact ⟨.shRet _ _ _ _ _, rfl⟩
  | exact ⟨.tEdge _ _ _, rfl⟩
  | exact ⟨.tFork _ _, rfl⟩
  | exact ⟨.lStart _ _ _, rfl⟩
  | exact ⟨.lEdge _ _ _ _, rfl⟩
  | exact ⟨.wIn _ _, rfl⟩
  | exact ⟨.wEdge _ _ _, rfl⟩
  | exact ⟨.wArr _ _, rfl⟩
  | exact ⟨.uStart _ _, rfl⟩
  | exact ⟨.hEdge _ _ _, rfl⟩
  | exact ⟨.shLow _ _ _ _ _, rfl⟩
  | exact ⟨.shHead _ _ _ _, rfl⟩
  | exact ⟨.fanLn _, rfl⟩)

theorem fixOf_fam (j : Fin 9) (p : Parity) (k : ℕ) :
    ∃ f, toLab f = .pass j (.inl (.rdr p idS (fixOf k))) := by
  unfold fixOf
  split <;> fam_wit

theorem rdrOf_fam (j : Fin 9) (p : Parity) (r : ℕ) :
    ∃ f, toLab f = .pass j (.inl (.rdr p idS (rdrOf p r))) := by
  unfold rdrOf
  split_ifs
  all_goals first
    | fam_wit
    | exact fixOf_fam j p _

theorem prvOf_fam (j : Fin 9) (p : Parity) (b : Bool) (r : ℕ) :
    ∃ f, toLab f = .pass j (.inl (.prv p idS b (prvOf p b r))) := by
  unfold prvOf
  split_ifs
  all_goals first
    | fam_wit
    | (cases p <;> dsimp only [termOf] <;> (try split_ifs) <;> fam_wit)

theorem routeOf_fam (j : Fin 9) (p : Parity) (r : ℕ) :
    ∃ f, toLab f = .pass j (.inr (p, .D, routeOf r)) := by
  rcases route_cases r with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h
  · rw [routeOf_tail r h]
    fam_wit
  · rw [routeOf_west r h1 h2]
    fam_wit
  · rw [routeOf_lowerT r h1 h2]
    fam_wit
  · rw [routeOf_lowerF r h1 h2]
    fam_wit
  · rw [routeOf_head r h1 h2]
    fam_wit
  · rw [routeOf_shLT10 r h1 h2]
    fam_wit
  · rw [routeOf_shLT35 r h1 h2]
    fam_wit
  · rw [routeOf_shLF10 r h1 h2]
    fam_wit
  · rw [routeOf_shLF35 r h1 h2]
    fam_wit
  · rw [routeOf_shH r h1 h2]
    fam_wit
  · rw [routeOf_218 r h]
    fam_wit
  · rw [routeOf_219 r h]
    fam_wit
  · rw [routeOf_220 r h]
    fam_wit
  · rw [routeOf_221 r h]
    fam_wit
  · rw [routeOf_222 r h]
    fam_wit
  · rw [routeOf_westIn r h]
    fam_wit

theorem decP_fam (j : Fin 9) (p : Parity) (r : ℕ) : ∃ f, toLab f = .pass j (decP p r) := by
  unfold decP
  split_ifs
  all_goals first
    | exact rdrOf_fam j p _
    | exact prvOf_fam j p _ _
    | exact routeOf_fam j p _

theorem dec0_fam (j : Fin 9) (n : ℕ) : ∃ f, toLab f = .pass j (dec0 n) := by
  unfold dec0
  split_ifs
  all_goals exact decP_fam j _ _

/-- **Every code but FAN's two launch codes decodes to a family member.** -/
theorem dec_fam (c : ℕ) (hc : c < 7888) (h1 : c ≠ 7884) (h2 : c ≠ 7885) : ∃ f, toLab f = dec c := by
  unfold dec
  split_ifs
  all_goals first
    | exact dec0_fam _ _
    | (exfalso; omega)
    | fam_wit

/-! ## 3. The names -/

/-- The spelling of code `i` after the FUP namespace (`FupSpellingData.tailName`'s role). -/
def tailG (i : Fin 7888) : String := tailT (dec i.val)

/-! ## 4. Injectivity -/

/-- **`tailG` is injective on the FUP codes** (G4-d through the decoder). -/
theorem tailG_inj (a b : Fin 7888) (ha1 : a.val ≠ 7884) (ha2 : a.val ≠ 7885) (hb1 : b.val ≠ 7884)
    (hb2 : b.val ≠ 7885) (h : tailG a = tailG b) : a = b := by
  obtain ⟨f, hf⟩ := dec_fam a.val a.isLt ha1 ha2
  obtain ⟨g, hg⟩ := dec_fam b.val b.isLt hb1 hb2
  unfold tailG at h
  rw [← hf, ← hg] at h
  have hfg : f = g := @spellFam_injective f g h
  subst hfg
  have hd : dec a.val = dec b.val := hf.symm.trans hg
  have he := congrArg enc hd
  rw [enc_dec _ a.isLt, enc_dec _ b.isLt] at he
  exact Fin.ext he

end Tile.Construction.Passes.Fup.G4Spell
