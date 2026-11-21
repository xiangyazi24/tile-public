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

theorem stock_bucket_wf_Xm : (stock.bucket xm).wfB = true := stock_ok_gen.bucket_wf xm

theorem stock_bucket_size_Xm : (stock.bucket xm).size ≤ labelCount := stock_ok_gen.bucket_size xm

theorem stock_sound_Xm :
    ∀ c i, i ∈ stock.bucketAt xm c → i < stock.count ∧ (stock.rowAt i).code xm = c + 1 :=
  stock_ok_gen.sound xm

theorem stock_complete_Xm :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code xm = c + 1 → i ∈ stock.bucketAt xm c :=
  stock_ok_gen.complete xm

end Tile.Construction.Prefix.Q6serGen
