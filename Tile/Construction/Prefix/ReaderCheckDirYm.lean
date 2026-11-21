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

theorem stock_bucket_wf_Ym : (stock.bucket ym).wfB = true := stock_ok_gen.bucket_wf ym

theorem stock_bucket_size_Ym : (stock.bucket ym).size ≤ labelCount := stock_ok_gen.bucket_size ym

theorem stock_sound_Ym :
    ∀ c i, i ∈ stock.bucketAt ym c → i < stock.count ∧ (stock.rowAt i).code ym = c + 1 :=
  stock_ok_gen.sound ym

theorem stock_complete_Ym :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code ym = c + 1 → i ∈ stock.bucketAt ym c :=
  stock_ok_gen.complete ym

end Tile.Construction.Prefix.Q6serGen
