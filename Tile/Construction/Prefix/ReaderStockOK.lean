/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED Q6SER STOCK CERTIFICATE. DO NOT EDIT BY HAND. -/
module
public import Tile.Construction.Prefix.ReaderCheckBase
public import Tile.Construction.Prefix.ReaderCheckDirXm
public import Tile.Construction.Prefix.ReaderCheckDirXp
public import Tile.Construction.Prefix.ReaderCheckDirYm
public import Tile.Construction.Prefix.ReaderCheckDirYp
public import Tile.Construction.Prefix.ReaderCheckDirZm
public import Tile.Construction.Prefix.ReaderCheckDirZp

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

/-- **The stock certificate**: tree sizes exact, and in each of the six
directions every bucket entry carries its label and every labelled face is in
its bucket. -/
theorem stock_ok : stock.OK (N := labelCount) where
  rows_wf := stock_rows_wf
  bucket_wf := Tile.Checker.TreeStock.Stock.dir_cases _ stock_bucket_wf_Xm stock_bucket_wf_Xp stock_bucket_wf_Ym stock_bucket_wf_Yp stock_bucket_wf_Zm stock_bucket_wf_Zp
  bucket_size := Tile.Checker.TreeStock.Stock.dir_cases _ stock_bucket_size_Xm stock_bucket_size_Xp stock_bucket_size_Ym stock_bucket_size_Yp stock_bucket_size_Zm stock_bucket_size_Zp
  sound := Tile.Checker.TreeStock.Stock.dir_cases _ stock_sound_Xm stock_sound_Xp stock_sound_Ym stock_sound_Yp stock_sound_Zm stock_sound_Zp
  complete := Tile.Checker.TreeStock.Stock.dir_cases _ stock_complete_Xm stock_complete_Xp stock_complete_Ym stock_complete_Yp stock_complete_Zm stock_complete_Zp

/-- The tree receiver index is exactly the port graph of the stock. -/
theorem portIndex_check : (stock.portIndex (N := labelCount)).checkB tileSet = true :=
  Tile.Checker.TreeStock.Stock.portIndex_check stock_ok

#print axioms stock_ok
#print axioms portIndex_check

end Tile.Construction.Prefix.Q6serGen
