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

theorem stock_bucket_wf_Zm : (stock.bucket zm).wfB = true := stock_ok_gen.bucket_wf zm

theorem stock_bucket_size_Zm : (stock.bucket zm).size ≤ labelCount := stock_ok_gen.bucket_size zm

theorem stock_sound_Zm :
    ∀ c i, i ∈ stock.bucketAt zm c → i < stock.count ∧ (stock.rowAt i).code zm = c + 1 :=
  stock_ok_gen.sound zm

theorem stock_complete_Zm :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code zm = c + 1 → i ∈ stock.bucketAt zm c :=
  stock_ok_gen.complete zm

end Tile.Construction.Prefix.Q6serGen
