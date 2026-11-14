/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FupRestrictAnchorPart00
public import Tile.Section4.U4.FupRestrictAnchorPart01
public import Tile.Section4.U4.FupRestrictAnchorPart02
public import Tile.Section4.U4.FupRestrictAnchorPart03
public import Tile.Section4.U4.FupRestrictAnchorPart04
public import Tile.Section4.U4.FupRestrictAnchorPart05
public import Tile.Section4.U4.FupRestrictAnchorPart06
public import Tile.Section4.U4.FupRestrictAnchorPart07
public import Tile.Section4.U4.FupRestrictAnchorPart08
public import Tile.Section4.U4.FupRestrictAnchorPart09

@[expose] public section


/-! Exact, bounded proof that all generated FUP row anchors are different. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FupRestrictAnchorCert

open Tile.Section4.Round3.PassDriverFUPPieceGenerated
open Tile.Section4.U4.FupRestrictCodeCore
open Tile.Section4.U4.FupRestrictBucketCore
open Tile.Section4.U4.FupRestrictAnchorData

theorem anchorKeys_nodup : anchorKeys.Nodup := by
  apply nodup_of_quotient_buckets anchorKeys 256 149
  · intro x hx
    exact of_decide_eq_true
      (List.all_eq_true.mp anchorKeys_boundB x hx)
  · intro k hk
    by_cases h0 : k < 16
    · exact bucketCheck_sound anchorKeys 256 0 16 k
        FupRestrictAnchorPart00.buckets_checked (by omega) (by omega)
    by_cases h1 : k < 32
    · exact bucketCheck_sound anchorKeys 256 16 16 k
        FupRestrictAnchorPart01.buckets_checked (by omega) (by omega)
    by_cases h2 : k < 48
    · exact bucketCheck_sound anchorKeys 256 32 16 k
        FupRestrictAnchorPart02.buckets_checked (by omega) (by omega)
    by_cases h3 : k < 64
    · exact bucketCheck_sound anchorKeys 256 48 16 k
        FupRestrictAnchorPart03.buckets_checked (by omega) (by omega)
    by_cases h4 : k < 80
    · exact bucketCheck_sound anchorKeys 256 64 16 k
        FupRestrictAnchorPart04.buckets_checked (by omega) (by omega)
    by_cases h5 : k < 96
    · exact bucketCheck_sound anchorKeys 256 80 16 k
        FupRestrictAnchorPart05.buckets_checked (by omega) (by omega)
    by_cases h6 : k < 112
    · exact bucketCheck_sound anchorKeys 256 96 16 k
        FupRestrictAnchorPart06.buckets_checked (by omega) (by omega)
    by_cases h7 : k < 128
    · exact bucketCheck_sound anchorKeys 256 112 16 k
        FupRestrictAnchorPart07.buckets_checked (by omega) (by omega)
    by_cases h8 : k < 144
    · exact bucketCheck_sound anchorKeys 256 128 16 k
        FupRestrictAnchorPart08.buckets_checked (by omega) (by omega)
    exact bucketCheck_sound anchorKeys 256 144 5 k
      FupRestrictAnchorPart09.buckets_checked (by omega) (by omega)

theorem generated_anchor_nodup : (tileRows.map anchorCode).Nodup := by
  rw [← anchorKeys_exact]
  exact anchorKeys_nodup

end Tile.Section4.U4.FupRestrictAnchorCert

#print axioms Tile.Section4.U4.FupRestrictAnchorCert.generated_anchor_nodup
