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
private theorem partners20409_12649 : (List.range' 12649 8).all (neighborCheck 20409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20409_12657 : (List.range' 12657 10).all (neighborCheck 20409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20409_12667 : (List.range' 12667 10).all (neighborCheck 20409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20409_12677 : (List.range' 12677 10).all (neighborCheck 20409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20409_12687 : (List.range' 12687 10).all (neighborCheck 20409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20409_12697 : (List.range' 12697 10).all (neighborCheck 20409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20409_12707 : (List.range' 12707 7).all (neighborCheck 20409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20409 : (List.range' 20409 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20409 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20409_12649
      (checked_append 12657 10 10 partners20409_12657 partners20409_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20409_12677 partners20409_12687)
      (checked_append 12697 10 7 partners20409_12697 partners20409_12707))))

theorem coverRun20409 : (List.range' 20409 1).all checkCoverage=true :=
  cornerCoverage20409
set_option maxRecDepth 20000 in
theorem coverRun20410 : (List.range' 20410 2).all checkCoverage=true := indexed_coverage_range 20410 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20412_12649 : (List.range' 12649 8).all (neighborCheck 20412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20412_12657 : (List.range' 12657 10).all (neighborCheck 20412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20412_12667 : (List.range' 12667 10).all (neighborCheck 20412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20412_12677 : (List.range' 12677 10).all (neighborCheck 20412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20412_12687 : (List.range' 12687 10).all (neighborCheck 20412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20412_12697 : (List.range' 12697 10).all (neighborCheck 20412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20412_12707 : (List.range' 12707 7).all (neighborCheck 20412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20412 : (List.range' 20412 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20412 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20412_12649
      (checked_append 12657 10 10 partners20412_12657 partners20412_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20412_12677 partners20412_12687)
      (checked_append 12697 10 7 partners20412_12697 partners20412_12707))))

theorem coverRun20412 : (List.range' 20412 1).all checkCoverage=true :=
  cornerCoverage20412
set_option maxRecDepth 20000 in
theorem coverRun20413 : (List.range' 20413 2).all checkCoverage=true := indexed_coverage_range 20413 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20415_12649 : (List.range' 12649 8).all (neighborCheck 20415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20415_12657 : (List.range' 12657 10).all (neighborCheck 20415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20415_12667 : (List.range' 12667 10).all (neighborCheck 20415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20415_12677 : (List.range' 12677 10).all (neighborCheck 20415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20415_12687 : (List.range' 12687 10).all (neighborCheck 20415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20415_12697 : (List.range' 12697 10).all (neighborCheck 20415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20415_12707 : (List.range' 12707 7).all (neighborCheck 20415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20415 : (List.range' 20415 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20415 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20415_12649
      (checked_append 12657 10 10 partners20415_12657 partners20415_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20415_12677 partners20415_12687)
      (checked_append 12697 10 7 partners20415_12697 partners20415_12707))))

theorem coverRun20415 : (List.range' 20415 1).all checkCoverage=true :=
  cornerCoverage20415
set_option maxRecDepth 20000 in
theorem coverRun20416 : (List.range' 20416 2).all checkCoverage=true := indexed_coverage_range 20416 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20418_12649 : (List.range' 12649 8).all (neighborCheck 20418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20418_12657 : (List.range' 12657 10).all (neighborCheck 20418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20418_12667 : (List.range' 12667 10).all (neighborCheck 20418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20418_12677 : (List.range' 12677 10).all (neighborCheck 20418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20418_12687 : (List.range' 12687 10).all (neighborCheck 20418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20418_12697 : (List.range' 12697 10).all (neighborCheck 20418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20418_12707 : (List.range' 12707 7).all (neighborCheck 20418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20418 : (List.range' 20418 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20418 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20418_12649
      (checked_append 12657 10 10 partners20418_12657 partners20418_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20418_12677 partners20418_12687)
      (checked_append 12697 10 7 partners20418_12697 partners20418_12707))))

theorem coverRun20418 : (List.range' 20418 1).all checkCoverage=true :=
  cornerCoverage20418
set_option maxRecDepth 20000 in
theorem coverRun20419 : (List.range' 20419 2).all checkCoverage=true := indexed_coverage_range 20419 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20421_12649 : (List.range' 12649 8).all (neighborCheck 20421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20421_12657 : (List.range' 12657 10).all (neighborCheck 20421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20421_12667 : (List.range' 12667 10).all (neighborCheck 20421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20421_12677 : (List.range' 12677 10).all (neighborCheck 20421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20421_12687 : (List.range' 12687 10).all (neighborCheck 20421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20421_12697 : (List.range' 12697 10).all (neighborCheck 20421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20421_12707 : (List.range' 12707 7).all (neighborCheck 20421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20421 : (List.range' 20421 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20421 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20421_12649
      (checked_append 12657 10 10 partners20421_12657 partners20421_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20421_12677 partners20421_12687)
      (checked_append 12697 10 7 partners20421_12697 partners20421_12707))))

theorem coverRun20421 : (List.range' 20421 1).all checkCoverage=true :=
  cornerCoverage20421
set_option maxRecDepth 20000 in
theorem coverRun20422 : (List.range' 20422 2).all checkCoverage=true := indexed_coverage_range 20422 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20424_12649 : (List.range' 12649 8).all (neighborCheck 20424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20424_12657 : (List.range' 12657 10).all (neighborCheck 20424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20424_12667 : (List.range' 12667 10).all (neighborCheck 20424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20424_12677 : (List.range' 12677 10).all (neighborCheck 20424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20424_12687 : (List.range' 12687 10).all (neighborCheck 20424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20424_12697 : (List.range' 12697 10).all (neighborCheck 20424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20424_12707 : (List.range' 12707 7).all (neighborCheck 20424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20424 : (List.range' 20424 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20424 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20424_12649
      (checked_append 12657 10 10 partners20424_12657 partners20424_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20424_12677 partners20424_12687)
      (checked_append 12697 10 7 partners20424_12697 partners20424_12707))))

theorem coverRun20424 : (List.range' 20424 1).all checkCoverage=true :=
  cornerCoverage20424
set_option maxRecDepth 20000 in
theorem coverRun20425 : (List.range' 20425 2).all checkCoverage=true := indexed_coverage_range 20425 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20427_12649 : (List.range' 12649 8).all (neighborCheck 20427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20427_12657 : (List.range' 12657 10).all (neighborCheck 20427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20427_12667 : (List.range' 12667 10).all (neighborCheck 20427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20427_12677 : (List.range' 12677 10).all (neighborCheck 20427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20427_12687 : (List.range' 12687 10).all (neighborCheck 20427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20427_12697 : (List.range' 12697 10).all (neighborCheck 20427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20427_12707 : (List.range' 12707 7).all (neighborCheck 20427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20427 : (List.range' 20427 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20427 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20427_12649
      (checked_append 12657 10 10 partners20427_12657 partners20427_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20427_12677 partners20427_12687)
      (checked_append 12697 10 7 partners20427_12697 partners20427_12707))))

theorem coverRun20427 : (List.range' 20427 1).all checkCoverage=true :=
  cornerCoverage20427
set_option maxRecDepth 20000 in
theorem coverRun20428 : (List.range' 20428 2).all checkCoverage=true := indexed_coverage_range 20428 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20430_12649 : (List.range' 12649 8).all (neighborCheck 20430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20430_12657 : (List.range' 12657 10).all (neighborCheck 20430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20430_12667 : (List.range' 12667 10).all (neighborCheck 20430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20430_12677 : (List.range' 12677 10).all (neighborCheck 20430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20430_12687 : (List.range' 12687 10).all (neighborCheck 20430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20430_12697 : (List.range' 12697 10).all (neighborCheck 20430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20430_12707 : (List.range' 12707 7).all (neighborCheck 20430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20430 : (List.range' 20430 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20430 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20430_12649
      (checked_append 12657 10 10 partners20430_12657 partners20430_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20430_12677 partners20430_12687)
      (checked_append 12697 10 7 partners20430_12697 partners20430_12707))))

theorem coverRun20430 : (List.range' 20430 1).all checkCoverage=true :=
  cornerCoverage20430
set_option maxRecDepth 20000 in
theorem coverRun20431 : (List.range' 20431 2).all checkCoverage=true := indexed_coverage_range 20431 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20433_12649 : (List.range' 12649 8).all (neighborCheck 20433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20433_12657 : (List.range' 12657 10).all (neighborCheck 20433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20433_12667 : (List.range' 12667 10).all (neighborCheck 20433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20433_12677 : (List.range' 12677 10).all (neighborCheck 20433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20433_12687 : (List.range' 12687 10).all (neighborCheck 20433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20433_12697 : (List.range' 12697 10).all (neighborCheck 20433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20433_12707 : (List.range' 12707 7).all (neighborCheck 20433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20433 : (List.range' 20433 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20433 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20433_12649
      (checked_append 12657 10 10 partners20433_12657 partners20433_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20433_12677 partners20433_12687)
      (checked_append 12697 10 7 partners20433_12697 partners20433_12707))))

theorem coverRun20433 : (List.range' 20433 1).all checkCoverage=true :=
  cornerCoverage20433
set_option maxRecDepth 20000 in
theorem coverRun20434 : (List.range' 20434 16).all checkCoverage=true := indexed_coverage_range 20434 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20450 : (List.range' 20450 16).all checkCoverage=true := indexed_coverage_range 20450 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20466 : (List.range' 20466 16).all checkCoverage=true := indexed_coverage_range 20466 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20482 : (List.range' 20482 16).all checkCoverage=true := indexed_coverage_range 20482 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20498 : (List.range' 20498 16).all checkCoverage=true := indexed_coverage_range 20498 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20514 : (List.range' 20514 6).all checkCoverage=true := indexed_coverage_range 20514 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar37_5 (a : Nat) (lo : 20409≤a) (hi : a<20520) : checkCoverage a=true := by
  by_cases s20425 : a<20425
  ·
    by_cases s20416 : a<20416
    ·
      by_cases s20412 : a<20412
      ·
        by_cases s20410 : a<20410
        ·
          exact List.all_eq_true.mp coverRun20409 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20410 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20413 : a<20413
        ·
          exact List.all_eq_true.mp coverRun20412 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20415 : a<20415
          ·
            exact List.all_eq_true.mp coverRun20413 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun20415 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20421 : a<20421
      ·
        by_cases s20418 : a<20418
        ·
          exact List.all_eq_true.mp coverRun20416 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20419 : a<20419
          ·
            exact List.all_eq_true.mp coverRun20418 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun20419 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20422 : a<20422
        ·
          exact List.all_eq_true.mp coverRun20421 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20424 : a<20424
          ·
            exact List.all_eq_true.mp coverRun20422 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun20424 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s20434 : a<20434
    ·
      by_cases s20430 : a<20430
      ·
        by_cases s20427 : a<20427
        ·
          exact List.all_eq_true.mp coverRun20425 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20428 : a<20428
          ·
            exact List.all_eq_true.mp coverRun20427 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun20428 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20431 : a<20431
        ·
          exact List.all_eq_true.mp coverRun20430 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20433 : a<20433
          ·
            exact List.all_eq_true.mp coverRun20431 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun20433 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20482 : a<20482
      ·
        by_cases s20450 : a<20450
        ·
          exact List.all_eq_true.mp coverRun20434 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20466 : a<20466
          ·
            exact List.all_eq_true.mp coverRun20450 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun20466 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20498 : a<20498
        ·
          exact List.all_eq_true.mp coverRun20482 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20514 : a<20514
          ·
            exact List.all_eq_true.mp coverRun20498 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun20514 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
