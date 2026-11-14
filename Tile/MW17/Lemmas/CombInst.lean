/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Combination
import Tile.MW17.Lemmas.LemmaT
import Tile.MW17.Lemmas.LemmaN
import Tile.MW17.Lemmas.LemmaS
import Tile.MW17.Lemmas.ReplayOk
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F17: Theorem C in the MW17 instance

`combination` is `combination_of_lemmas` with the proved lemmas REPLAY (`replay_ok`), T, N, S
plugged in (ANSWER-d8 §15 L3).
-/

namespace MW17.Comb

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile MW17.LemmaS

variable {Label : Type*} [DecidableEq Label]

theorem combination (S : System 2 Label) (htemp : S.TemperatureOne) (m : ℕ+)
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hfin : {P : List (PTile Label) | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P)) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 < hHeight m) ∧
      ∀ P, HSuccessful S m P → ConflictsWith P α.1 :=
  combination_of_lemmas S htemp m hbelow hfin hrec
    (fun ht hb {α} hα hlow {E} hE hElow =>
      MW17.LemmaTN.replay_ok (m := m) ht hb hα hlow hE hElow)
    (fun hb {P} R {X} hX hpre hsucc hvis hl =>
      MW17.LemmaTN.lemma_T hb R hX hpre hsucc hvis hl)
    (fun hb {α w tie L P} R hfirst hP htw hLP hF {X} hX hXP =>
      MW17.LemmaTN.lemma_N R hb hfirst hP htw hLP hF hX hXP)
    (MW17.LemmaS.lemma_S S m)

end MW17.Comb
