/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Q6SER STOCK CHECK, BY RULE (refactor F1). -/
module
public import Tile.Construction.Prefix.ReaderCheckBase

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Xp : (stock.bucket xp).wfB = true := stock_ok_gen.bucket_wf xp

theorem stock_bucket_size_Xp : (stock.bucket xp).size ≤ labelCount := stock_ok_gen.bucket_size xp

theorem stock_sound_Xp :
    ∀ c i, i ∈ stock.bucketAt xp c → i < stock.count ∧ (stock.rowAt i).code xp = c + 1 :=
  stock_ok_gen.sound xp

theorem stock_complete_Xp :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code xp = c + 1 → i ∈ stock.bucketAt xp c :=
  stock_ok_gen.complete xp

end Tile.Construction.Prefix.Q6serGen
