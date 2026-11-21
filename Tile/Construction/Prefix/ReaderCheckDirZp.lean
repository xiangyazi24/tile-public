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

theorem stock_bucket_wf_Zp : (stock.bucket zp).wfB = true := stock_ok_gen.bucket_wf zp

theorem stock_bucket_size_Zp : (stock.bucket zp).size ≤ labelCount := stock_ok_gen.bucket_size zp

theorem stock_sound_Zp :
    ∀ c i, i ∈ stock.bucketAt zp c → i < stock.count ∧ (stock.rowAt i).code zp = c + 1 :=
  stock_ok_gen.sound zp

theorem stock_complete_Zp :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code zp = c + 1 → i ∈ stock.bucketAt zp c :=
  stock_ok_gen.complete zp

end Tile.Construction.Prefix.Q6serGen
