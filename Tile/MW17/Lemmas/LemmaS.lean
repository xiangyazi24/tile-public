/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.CombStmt
import Tile.MW17.Lemmas.SOrient
import Tile.MW17.Lemmas.SSetup
import Tile.MW17.Lemmas.SCase1
import Tile.MW17.Lemmas.SCase2
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Lemma S (F16)

Assembly of Lemma S from its four pieces (orientation entry, line setup, line case 1, line case 2).
-/

namespace MW17.LemmaS

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile

theorem lemma_S {Label : Type*} [DecidableEq Label] (S : System 2 Label) (m : ℕ+) :
    MW17.Comb.StmtS S m := by
  intro α w tie L P R Y P' R' F' hc he hentry
  rcases hentry with ho | ⟨s1, hl⟩
  · exact orient_case hc he ho
  · rcases line_setup hc he hl with hd | hd
    · exact line_case2 hc he hl hd
    · exact line_case1 hc hd

end MW17.LemmaS
