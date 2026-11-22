/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Fits
public import Tile.Construction.Model.Params
public import Tile.Construction.Select.CarriedWordSelection

@[expose] public section


/-!
# P13: the seed's carried words

**The code → word compiler** (the source analysis §1.2–§1.4).  The word the macroseed plants in the
branch toward side `d` (Figure-13 segment order N, E, S, W) for the target seed tile of
record `r = i₀ + 1` is

```
seedWord code hcode n r d = 1 :: bits (render (codeContent code hcode (0,0) (seedCB n) (seedProbe n))
                                               (seedMarks r d))
```

* the content is `Tile.Construction.Select.CarriedWordSelection.codeContent`: record `r` is tile
  `r - 1`, each segment the Figure-13 mark column of that tile's side (`codeTab`, the B table from
  the code's glue physics);
* digits `D(0) D(0)` (relative turn zero);
* `CB₀ CB₁ CB₃` from the margin-17 `Tile.Construction.Model.Scale.counters`, each padded to five
  fields with zeros, every counter as `paddedBitsLE w` pairs with working = pristine (`seedCB`);
* `P` = `paddedBitsLE wh h` (`seedProbe`, the same field as `R5Params.probeDs`);
* the only mark is `LIVE = (r, d)` (`seedMarks`): no `S*`, `B*`, `B†`, `EM`, `T`;
* the leading raw header bit `1`; each symbol is `Tile.Construction.Select.SiteIndex.bits` (`encF`).

`seedWord_length`: its length is `wordLengthR5 n` when the code has `n` tiles
(`Tile.Construction.Select.Fits.len_render`).

**The decoder** is A7's `Tile.Construction.Select.Payload.decodePayload` (one decoder downstream):
`Tile.Construction.Seed.Input.seedWord_encodes` shows the seed word is A7's `rowWord` and `Encodes`
its `LIVE` mark.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedWord

open Tile.Simulation
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Select.CarriedWordSelection (codeContent codeTab recTile)
open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil)
open Tile.Construction.Select.Select (enc encF)
open Tile.Construction.Encoding.SideEncoder (TargetTile tileAt)

/-! ## 1. The seed word -/

/-- Pad a counter list to five fields with zeros. -/
def pad5 (l : List ℕ) : List ℕ := l ++ List.replicate (5 - l.length) 0

/-- The fifteen stored counter values `CB₀ CB₁ CB₃`, each block padded to five. -/
def seedCounters (n : ℕ) : List ℕ :=
  let w := (Tile.Construction.Model.Scale.widths n).1
  let wh := (Tile.Construction.Model.Scale.widths n).2
  pad5 (Tile.Construction.Model.Scale.counters n w wh 0) ++
      pad5 (Tile.Construction.Model.Scale.counters n w wh 1) ++
    pad5 (Tile.Construction.Model.Scale.counters n w wh 3)

/-- The fifteen counters as `(pristine, working)` digit pairs, working = pristine. -/
def seedCB (n : ℕ) : List (List (Bool × Bool)) :=
  (seedCounters n).map fun v =>
    (Tile.Construction.Model.Params.paddedBitsLE (Tile.Construction.Model.Scale.widths n).1 v).map
        fun b => (b, b)

/-- The probe field: the bits of `h`, least significant first. -/
def seedProbe (n : ℕ) : List Bool :=
  Tile.Construction.Model.Params.paddedBitsLE (Tile.Construction.Model.Scale.widths n).2
    (Tile.Construction.Model.Scale.height n (Tile.Construction.Model.Scale.widths n).1
        (Tile.Construction.Model.Scale.widths n).2)

/-- The only working mark of a seed word: `LIVE = (r, d)`. -/
def seedMarks (r : ℕ) (d : Fin 4) : Marks := ⟨none, none, none, some (r, d), none, none⟩

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- The seed word's content. -/
def seedContent (n : ℕ) : Content := codeContent code hcode (false, false) (seedCB n) (seedProbe n)

/-- **The seed word** of record `r` toward segment `d`. -/
def seedWord (n r : ℕ) (d : Fin 4) : List Bool :=
  true :: bits (render (seedContent code hcode n) (seedMarks r d))

theorem seedCounters_length (n : ℕ) : (seedCounters n).length = 15 := by
  simp [seedCounters, pad5, Tile.Construction.Model.Scale.counters]

/-- **The seed word has the R5 word length.** -/
theorem seedWord_length (n r : ℕ) (d : Fin 4) (hn : code.tiles.length = n) :
    (seedWord code hcode n r d).length = Tile.Construction.Model.Scale.wordLengthR5 n := by
  have h := Tile.Construction.Select.Fits.len_render (seedContent code hcode n)
    (Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode _ _ _)
        (Tile.Construction.Model.Scale.widths n).1
    (by simp [seedContent, codeContent, seedCB, seedCounters_length])
    (by
      intro x hx
      simp only [seedContent, codeContent, seedCB, List.mem_map] at hx
      obtain ⟨v, -, rfl⟩ := hx
      simp)
    (seedMarks r d)
  have hp : (seedContent code hcode n).probe.length =
      (Tile.Construction.Model.Scale.widths n).2 := by
    simp [seedContent, codeContent, seedProbe]
  have hc : (seedContent code hcode n).n = n := by simp [seedContent, codeContent, hn]
  rw [hp, hc] at h
  simp only [seedWord, List.length_cons]
  rw [Tile.Construction.Model.Scale.wordLengthR5]
  omega

end Tile.Construction.Seed.MacroSeedWord

#print axioms Tile.Construction.Seed.MacroSeedWord.seedWord_length
