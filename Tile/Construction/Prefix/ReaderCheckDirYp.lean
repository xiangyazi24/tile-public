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

theorem stock_bucket_wf_Yp : (stock.bucket yp).wfB = true := stock_ok_gen.bucket_wf yp

theorem stock_bucket_size_Yp : (stock.bucket yp).size ≤ labelCount := stock_ok_gen.bucket_size yp

theorem stock_sound_Yp :
    ∀ c i, i ∈ stock.bucketAt yp c → i < stock.count ∧ (stock.rowAt i).code yp = c + 1 :=
  stock_ok_gen.sound yp

theorem stock_complete_Yp :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code yp = c + 1 → i ∈ stock.bucketAt yp c :=
  stock_ok_gen.complete yp

end Tile.Construction.Prefix.Q6serGen
