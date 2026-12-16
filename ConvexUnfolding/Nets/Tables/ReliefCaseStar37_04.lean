module
public import ConvexUnfolding.Nets.Tables.ReliefLookupPair
public import ConvexUnfolding.Nets.Tables.ReliefIndexedCorners
public import ConvexUnfolding.Nets.Tables.ReliefCoverageNeighbor
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
private theorem partners20385_17365 : (List.range' 17365 5).all (neighborCheck 20385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20385_17370 : (List.range' 17370 10).all (neighborCheck 20385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20385_17380 : (List.range' 17380 10).all (neighborCheck 20385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20385_17390 : (List.range' 17390 10).all (neighborCheck 20385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20385_17400 : (List.range' 17400 10).all (neighborCheck 20385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20385_17410 : (List.range' 17410 10).all (neighborCheck 20385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20385_17420 : (List.range' 17420 10).all (neighborCheck 20385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20385_17430 : (List.range' 17430 10).all (neighborCheck 20385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20385_17440 : (List.range' 17440 10).all (neighborCheck 20385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20385_17450 : (List.range' 17450 10).all (neighborCheck 20385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20385 : (List.range' 20385 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20385 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners20385_17365 partners20385_17370)
      (checked_append 17380 10 20
        partners20385_17380
        (checked_append 17390 10 10 partners20385_17390 partners20385_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners20385_17410 partners20385_17420)
      (checked_append 17430 10 20
        partners20385_17430
        (checked_append 17440 10 10 partners20385_17440 partners20385_17450)))))

theorem coverRun20385 : (List.range' 20385 1).all checkCoverage=true :=
  cornerCoverage20385
set_option maxRecDepth 20000 in
theorem coverRun20386 : (List.range' 20386 2).all checkCoverage=true := indexed_coverage_range 20386 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20388_17365 : (List.range' 17365 5).all (neighborCheck 20388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20388_17370 : (List.range' 17370 10).all (neighborCheck 20388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20388_17380 : (List.range' 17380 10).all (neighborCheck 20388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20388_17390 : (List.range' 17390 10).all (neighborCheck 20388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20388_17400 : (List.range' 17400 10).all (neighborCheck 20388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20388_17410 : (List.range' 17410 10).all (neighborCheck 20388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20388_17420 : (List.range' 17420 10).all (neighborCheck 20388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20388_17430 : (List.range' 17430 10).all (neighborCheck 20388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20388_17440 : (List.range' 17440 10).all (neighborCheck 20388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20388_17450 : (List.range' 17450 10).all (neighborCheck 20388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20388 : (List.range' 20388 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20388 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners20388_17365 partners20388_17370)
      (checked_append 17380 10 20
        partners20388_17380
        (checked_append 17390 10 10 partners20388_17390 partners20388_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners20388_17410 partners20388_17420)
      (checked_append 17430 10 20
        partners20388_17430
        (checked_append 17440 10 10 partners20388_17440 partners20388_17450)))))

theorem coverRun20388 : (List.range' 20388 1).all checkCoverage=true :=
  cornerCoverage20388
set_option maxRecDepth 20000 in
theorem coverRun20389 : (List.range' 20389 2).all checkCoverage=true := indexed_coverage_range 20389 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20391_12649 : (List.range' 12649 8).all (neighborCheck 20391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20391_12657 : (List.range' 12657 10).all (neighborCheck 20391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20391_12667 : (List.range' 12667 10).all (neighborCheck 20391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20391_12677 : (List.range' 12677 10).all (neighborCheck 20391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20391_12687 : (List.range' 12687 10).all (neighborCheck 20391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20391_12697 : (List.range' 12697 10).all (neighborCheck 20391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20391_12707 : (List.range' 12707 7).all (neighborCheck 20391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20391 : (List.range' 20391 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20391 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20391_12649
      (checked_append 12657 10 10 partners20391_12657 partners20391_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20391_12677 partners20391_12687)
      (checked_append 12697 10 7 partners20391_12697 partners20391_12707))))

theorem coverRun20391 : (List.range' 20391 1).all checkCoverage=true :=
  cornerCoverage20391
set_option maxRecDepth 20000 in
theorem coverRun20392 : (List.range' 20392 2).all checkCoverage=true := indexed_coverage_range 20392 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20394_12649 : (List.range' 12649 8).all (neighborCheck 20394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20394_12657 : (List.range' 12657 10).all (neighborCheck 20394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20394_12667 : (List.range' 12667 10).all (neighborCheck 20394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20394_12677 : (List.range' 12677 10).all (neighborCheck 20394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20394_12687 : (List.range' 12687 10).all (neighborCheck 20394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20394_12697 : (List.range' 12697 10).all (neighborCheck 20394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20394_12707 : (List.range' 12707 7).all (neighborCheck 20394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20394 : (List.range' 20394 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20394 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20394_12649
      (checked_append 12657 10 10 partners20394_12657 partners20394_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20394_12677 partners20394_12687)
      (checked_append 12697 10 7 partners20394_12697 partners20394_12707))))

theorem coverRun20394 : (List.range' 20394 1).all checkCoverage=true :=
  cornerCoverage20394
set_option maxRecDepth 20000 in
theorem coverRun20395 : (List.range' 20395 2).all checkCoverage=true := indexed_coverage_range 20395 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20397_12649 : (List.range' 12649 8).all (neighborCheck 20397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20397_12657 : (List.range' 12657 10).all (neighborCheck 20397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20397_12667 : (List.range' 12667 10).all (neighborCheck 20397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20397_12677 : (List.range' 12677 10).all (neighborCheck 20397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20397_12687 : (List.range' 12687 10).all (neighborCheck 20397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20397_12697 : (List.range' 12697 10).all (neighborCheck 20397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20397_12707 : (List.range' 12707 7).all (neighborCheck 20397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20397 : (List.range' 20397 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20397 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20397_12649
      (checked_append 12657 10 10 partners20397_12657 partners20397_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20397_12677 partners20397_12687)
      (checked_append 12697 10 7 partners20397_12697 partners20397_12707))))

theorem coverRun20397 : (List.range' 20397 1).all checkCoverage=true :=
  cornerCoverage20397
set_option maxRecDepth 20000 in
theorem coverRun20398 : (List.range' 20398 2).all checkCoverage=true := indexed_coverage_range 20398 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20400_12649 : (List.range' 12649 8).all (neighborCheck 20400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20400_12657 : (List.range' 12657 10).all (neighborCheck 20400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20400_12667 : (List.range' 12667 10).all (neighborCheck 20400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20400_12677 : (List.range' 12677 10).all (neighborCheck 20400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20400_12687 : (List.range' 12687 10).all (neighborCheck 20400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20400_12697 : (List.range' 12697 10).all (neighborCheck 20400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20400_12707 : (List.range' 12707 7).all (neighborCheck 20400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20400 : (List.range' 20400 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20400 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20400_12649
      (checked_append 12657 10 10 partners20400_12657 partners20400_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20400_12677 partners20400_12687)
      (checked_append 12697 10 7 partners20400_12697 partners20400_12707))))

theorem coverRun20400 : (List.range' 20400 1).all checkCoverage=true :=
  cornerCoverage20400
set_option maxRecDepth 20000 in
theorem coverRun20401 : (List.range' 20401 2).all checkCoverage=true := indexed_coverage_range 20401 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20403_12649 : (List.range' 12649 8).all (neighborCheck 20403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20403_12657 : (List.range' 12657 10).all (neighborCheck 20403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20403_12667 : (List.range' 12667 10).all (neighborCheck 20403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20403_12677 : (List.range' 12677 10).all (neighborCheck 20403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20403_12687 : (List.range' 12687 10).all (neighborCheck 20403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20403_12697 : (List.range' 12697 10).all (neighborCheck 20403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20403_12707 : (List.range' 12707 7).all (neighborCheck 20403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20403 : (List.range' 20403 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20403 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20403_12649
      (checked_append 12657 10 10 partners20403_12657 partners20403_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20403_12677 partners20403_12687)
      (checked_append 12697 10 7 partners20403_12697 partners20403_12707))))

theorem coverRun20403 : (List.range' 20403 1).all checkCoverage=true :=
  cornerCoverage20403
set_option maxRecDepth 20000 in
theorem coverRun20404 : (List.range' 20404 2).all checkCoverage=true := indexed_coverage_range 20404 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20406_12649 : (List.range' 12649 8).all (neighborCheck 20406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20406_12657 : (List.range' 12657 10).all (neighborCheck 20406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20406_12667 : (List.range' 12667 10).all (neighborCheck 20406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20406_12677 : (List.range' 12677 10).all (neighborCheck 20406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20406_12687 : (List.range' 12687 10).all (neighborCheck 20406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20406_12697 : (List.range' 12697 10).all (neighborCheck 20406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20406_12707 : (List.range' 12707 7).all (neighborCheck 20406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20406 : (List.range' 20406 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20406 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20406_12649
      (checked_append 12657 10 10 partners20406_12657 partners20406_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20406_12677 partners20406_12687)
      (checked_append 12697 10 7 partners20406_12697 partners20406_12707))))

theorem coverRun20406 : (List.range' 20406 1).all checkCoverage=true :=
  cornerCoverage20406
set_option maxRecDepth 20000 in
theorem coverRun20407 : (List.range' 20407 2).all checkCoverage=true := indexed_coverage_range 20407 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar37_4 (a : Nat) (lo : 20385≤a) (hi : a<20409) : checkCoverage a=true := by
  by_cases s20397 : a<20397
  ·
    by_cases s20391 : a<20391
    ·
      by_cases s20388 : a<20388
      ·
        by_cases s20386 : a<20386
        ·
          exact List.all_eq_true.mp coverRun20385 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20386 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20389 : a<20389
        ·
          exact List.all_eq_true.mp coverRun20388 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20389 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20394 : a<20394
      ·
        by_cases s20392 : a<20392
        ·
          exact List.all_eq_true.mp coverRun20391 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20392 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20395 : a<20395
        ·
          exact List.all_eq_true.mp coverRun20394 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20395 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s20403 : a<20403
    ·
      by_cases s20400 : a<20400
      ·
        by_cases s20398 : a<20398
        ·
          exact List.all_eq_true.mp coverRun20397 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20401 : a<20401
        ·
          exact List.all_eq_true.mp coverRun20400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20401 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20406 : a<20406
      ·
        by_cases s20404 : a<20404
        ·
          exact List.all_eq_true.mp coverRun20403 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20404 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20407 : a<20407
        ·
          exact List.all_eq_true.mp coverRun20406 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20407 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
