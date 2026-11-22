/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.CodeBuilderSeedInput
import Tile.Construction.Native.ExecutableDecoder
import Tile.Construction.Seed.CarriedWordPrimrec
import Tile.Simulation.BoundedLengthSearch

/-!
# The native seed's branch words and mask are primitive recursive

The singleton seed input fixes the branch words `input.words hcode` and the
productive-side mask `input.mask hcode` through the Figure-13 flag table.  This
module gives total versions `wordsRaw code`, `maskRaw code` that read the code
only through first-order data (`Tile.Construction.Seed.CarriedWordSelectionPrimrec.codeTabRaw` and
the head of the seed list), proves that they equal the installed ones on every
valid singleton code (`words_eq_raw`, `mask_eq_raw`), and that they are
primitive recursive (`wordsRaw_primrec`, `maskRaw_primrec`).

The code-independent fields (`seedCB`, `seedProbe`) depend only on the tile
count; `R5Params.paddedBitsLE` is restated as a digit map (`paddedBitsLE_eq`).
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.WordsPrimrec

open Tile.Simulation
open Tile.Construction.Encoding.SideEncoder (Mark)
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Seed.CarriedWordSelectionPrimrec
open Tile.Construction.Seed.CarriedWordPrimrec
open Tile.Construction.Seed.MacroSeedWord
open Tile.Construction.Seed.MacroSeedLane (sideIdx)
open Tile.Construction.Select.SiteIndex (bits)

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Model.Scale.scaleR5

/-! ## 1. Code-independent fields -/

theorem paddedBitsLE_eq (w : ℕ) : ∀ v : ℕ,
    Tile.Construction.Model.Params.paddedBitsLE w v = (List.range w).map fun j => v / 2 ^ j % 2 ==
        1 := by
  induction w with
  | zero => intro v; rfl
  | succ w ih =>
      intro v
      change (v % 2 == 1) :: Tile.Construction.Model.Params.paddedBitsLE w (v / 2) = _
      rw [ih (v / 2), List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp
      · apply List.map_congr_left
        intro j _
        change (v / 2 / 2 ^ j % 2 == 1) = (v / 2 ^ (j + 1) % 2 == 1)
        rw [pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]

theorem paddedBitsLE_primrec : Primrec₂ Tile.Construction.Model.Params.paddedBitsLE := by
  have h : Primrec₂ (fun w v : ℕ => (List.range w).map fun j => v / 2 ^ j % 2 == 1) :=
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
      (Primrec.beq.comp
        (Primrec.nat_mod.comp
          (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
            (BoundedLengthSearch.nat_pow_primrec.comp (Primrec.const 2) Primrec.snd))
          (Primrec.const 2))
        (Primrec.const 1)).to₂).to₂
  exact h.of_eq fun w v => (paddedBitsLE_eq w v).symm

/-- `h(n)` at the fixed widths. -/
abbrev hgt (n : ℕ) : ℕ := Tile.Construction.Model.Scale.heightR5 n

theorem hgt_primrec : Primrec hgt := Tile.Construction.Native.ExecutableDecoder.heightR5_primrec

theorem seedCounters_eq (n : ℕ) : seedCounters n =
    [2 * hgt n + 1 - Tile.Construction.Model.Scale.passRows n, 2, 0, 0, 0,
      hgt n - Tile.Construction.Model.Scale.passRows n + 1, hgt n + 4, 2, 0, 0,
      hgt n - Tile.Construction.Model.Scale.passRows n + 3, 3, 3, hgt n + 15, 2] := rfl

theorem seedCounters_primrec : Primrec seedCounters := by
  have hh := hgt_primrec
  have hR := Tile.Construction.Platform.ExecutableScale.passRows_primrec
  have c : ∀ k : ℕ, Primrec (fun _ : ℕ => k) := fun k => Primrec.const k
  have e1 : Primrec (fun n => 2 * hgt n + 1 - Tile.Construction.Model.Scale.passRows n) :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (c 2) hh) (c 1)) hR
  have e2 : Primrec (fun n => hgt n - Tile.Construction.Model.Scale.passRows n + 1) :=
    Primrec.nat_add.comp (Primrec.nat_sub.comp hh hR) (c 1)
  have e3 : Primrec (fun n => hgt n + 4) := Primrec.nat_add.comp hh (c 4)
  have e4 : Primrec (fun n => hgt n - Tile.Construction.Model.Scale.passRows n + 3) :=
    Primrec.nat_add.comp (Primrec.nat_sub.comp hh hR) (c 3)
  have e5 : Primrec (fun n => hgt n + 15) := Primrec.nat_add.comp hh (c 15)
  have cons : ∀ {f : ℕ → ℕ} {g : ℕ → List ℕ}, Primrec f → Primrec g →
      Primrec (fun n => f n :: g n) := fun hf hg => Primrec.list_cons.comp hf hg
  refine (cons e1 (cons (c 2) (cons (c 0) (cons (c 0) (cons (c 0)
    (cons e2 (cons e3 (cons (c 2) (cons (c 0) (cons (c 0)
    (cons e4 (cons (c 3) (cons (c 3) (cons e5 (cons (c 2)
      (Primrec.const [])))))))))))))))).of_eq fun n => ?_
  rw [seedCounters_eq]

theorem seedCB_primrec : Primrec seedCB := by
  have hw : Primrec (fun p : ℕ × ℕ => (Tile.Construction.Model.Scale.widths p.1).1) :=
    Primrec.fst.comp (Tile.Construction.Platform.ExecutableScale.widths_primrec.comp Primrec.fst)
  have hb := paddedBitsLE_primrec.comp hw Primrec.snd
  have hm := Primrec.list_map hb (Primrec.pair Primrec.snd Primrec.snd).to₂
  have hall := Primrec.list_map seedCounters_primrec hm.to₂
  unfold seedCB
  exact hall

theorem seedProbe_primrec : Primrec seedProbe := by
  unfold seedProbe
  have hcomp := paddedBitsLE_primrec.comp
    (Primrec.snd.comp Tile.Construction.Platform.ExecutableScale.widths_primrec) hgt_primrec
  exact hcomp

/-! ## 2. Raw words and mask -/

/-- The seed content over the raw flag table. -/
def seedContentRaw (code : CanonicalTargetCode 2) (n : ℕ) : Content :=
  ⟨code.tiles.length, (false, false), seedCB n, codeTabRaw code, seedProbe n⟩

theorem seedContent_eq_raw (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ) :
    seedContent code hcode n = seedContentRaw code n := by
  unfold seedContent Tile.Construction.Select.CarriedWordSelection.codeContent seedContentRaw
  congr 1
  funext r s
  exact codeTab_eq_raw code hcode r s

/-- The seed word over the raw flag table. -/
def seedWordRaw (code : CanonicalTargetCode 2) (n r : ℕ) (d : Fin 4) : List Bool :=
  true :: bits (render (seedContentRaw code n) (seedMarks r d))

theorem seedWord_eq_raw (code : CanonicalTargetCode 2) (hcode : code.Valid) (n r : ℕ)
    (d : Fin 4) : seedWord code hcode n r d = seedWordRaw code n r d := by
  unfold seedWord seedWordRaw
  rw [seedContent_eq_raw]

/-- The target tile id of the first seed entry. -/
def headTileId (code : CanonicalTargetCode 2) : ℕ := (code.seed.headD (⟨[]⟩, 0)).2

theorem tileId_eq (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1) :
    (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).tileId =
        headTileId code := by
  unfold headTileId Tile.Construction.Seed.CodeBuilderSeedInput.Input.tileId
  rw [(Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).seed_eq]
  rfl

/-- The branch words, read from raw data. -/
def wordsRaw (code : CanonicalTargetCode 2) (k : Fin 4) : List Bool :=
  seedWordRaw code code.tiles.length (headTileId code + 1) (sideIdx k)

/-- The productive-side mask, read from raw data. -/
def maskRaw (code : CanonicalTargetCode 2) (k : Fin 4) : Bool :=
  (codeTabRaw code (headTileId code + 1) (sideIdx k)).any (· != Mark.n)

theorem words_eq_raw (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).words hcode =
        wordsRaw code := by
  funext k
  unfold Tile.Construction.Seed.CodeBuilderSeedInput.Input.words
      Tile.Construction.Seed.Input.r5SeedWords wordsRaw
  rw [tileId_eq, seedWord_eq_raw]

theorem mask_eq_raw (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).mask hcode =
        maskRaw code := by
  funext k
  unfold Tile.Construction.Seed.CodeBuilderSeedInput.Input.mask Tile.Construction.Seed.Input.r5Mask
      maskRaw
  rw [tileId_eq, codeTab_eq_raw]

/-! ## 3. Primitive recursion -/

theorem headTileId_primrec : Primrec headTileId := by
  have hdata : Primrec (CanonicalTargetCode.equivData 2) := by
    rw [← Primrec.encode_iff]
    exact Primrec.encode
  have hseed : Primrec (fun code : CanonicalTargetCode 2 => code.seed) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hdata))
  refine (Primrec.snd.comp (Primrec.option_getD.comp (Primrec.list_head?.comp hseed)
    (Primrec.const ((⟨[]⟩ : PositionCode), 0)))).of_eq fun code => ?_
  unfold headTileId
  cases code.seed <;> rfl

theorem seedMarks_primrec :
    Primrec (fun p : ℕ × Fin 4 => seedMarks p.1 p.2) :=
  (marksEquiv_symm_primrec.comp (Primrec.pair (Primrec.const none)
    (Primrec.pair (Primrec.const none) (Primrec.pair (Primrec.const none)
      (Primrec.pair (Primrec.option_some.comp Primrec.id)
        (Primrec.pair (Primrec.const none) (Primrec.const none))))))).of_eq fun _ => rfl

theorem seedWordRaw_primrec :
    Primrec (fun x : CanonicalTargetCode 2 × ℕ × ℕ × Fin 4 =>
      seedWordRaw x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hrender : Primrec (fun x : CanonicalTargetCode 2 × ℕ × ℕ × Fin 4 =>
      render (seedContentRaw x.1 x.2.1) (seedMarks x.2.2.1 x.2.2.2)) :=
    render_primrec (c := fun x : CanonicalTargetCode 2 × ℕ × ℕ × Fin 4 => seedContentRaw x.1 x.2.1)
      (mk := fun x => seedMarks x.2.2.1 x.2.2.2)
      (Tile.Construction.Platform.ExecutableScale.tilesLength_primrec.comp Primrec.fst)
      (Primrec.const (false, false))
      (seedCB_primrec.comp (Primrec.fst.comp Primrec.snd))
      (codeTabRaw_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (seedProbe_primrec.comp (Primrec.fst.comp Primrec.snd))
      (seedMarks_primrec.comp (Primrec.snd.comp Primrec.snd))
  unfold seedWordRaw bits
  exact Primrec.list_cons.comp (Primrec.const true)
    (flatMap_sym_primrec Tile.Construction.Select.Select.encF hrender)

theorem wordsRaw_primrec : Primrec (fun x : CanonicalTargetCode 2 × Fin 4 => wordsRaw x.1 x.2) := by
  have harg : Primrec (fun x : CanonicalTargetCode 2 × Fin 4 =>
      (x.1, x.1.tiles.length, headTileId x.1 + 1, sideIdx x.2)) :=
    Primrec.pair Primrec.fst (Primrec.pair
      (Tile.Construction.Platform.ExecutableScale.tilesLength_primrec.comp Primrec.fst)
      (Primrec.pair (Primrec.nat_add.comp (headTileId_primrec.comp Primrec.fst) (Primrec.const 1))
        ((Primrec.dom_finite sideIdx).comp Primrec.snd)))
  have hcomp := seedWordRaw_primrec.comp harg
  exact hcomp.of_eq fun x => by unfold wordsRaw; rfl

private theorem any_eq_foldr {β : Type*} (p : β → Bool) :
    ∀ l : List β, l.any p = l.foldr (fun a acc => p a || acc) false
  | [] => rfl
  | a :: l => by rw [List.any_cons, List.foldr_cons, any_eq_foldr p l]

theorem maskRaw_primrec : Primrec (fun x : CanonicalTargetCode 2 × Fin 4 => maskRaw x.1 x.2) := by
  have htab : Primrec (fun x : CanonicalTargetCode 2 × Fin 4 =>
      codeTabRaw x.1 (headTileId x.1 + 1) (sideIdx x.2)) :=
    codeTabRaw_primrec.comp (Primrec.pair Primrec.fst (Primrec.pair
      (Primrec.nat_add.comp (headTileId_primrec.comp Primrec.fst) (Primrec.const 1))
      ((Primrec.dom_finite sideIdx).comp Primrec.snd)))
  refine (Primrec.list_foldr htab (Primrec.const false)
    (Primrec.or.comp
      (Primrec.not.comp (Primrec.beq.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.const Mark.n)))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun x => ?_
  unfold maskRaw
  rw [any_eq_foldr]
  rfl

#print axioms paddedBitsLE_primrec
#print axioms seedCB_primrec
#print axioms seedProbe_primrec
#print axioms words_eq_raw
#print axioms mask_eq_raw
#print axioms wordsRaw_primrec
#print axioms maskRaw_primrec

end Tile.Construction.Seed.WordsPrimrec
