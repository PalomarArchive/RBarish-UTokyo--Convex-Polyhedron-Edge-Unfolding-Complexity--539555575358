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
theorem coverRun25200 : (List.range' 25200 16).all checkCoverage=true := indexed_coverage_range 25200 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25216 : (List.range' 25216 16).all checkCoverage=true := indexed_coverage_range 25216 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25232 : (List.range' 25232 16).all checkCoverage=true := indexed_coverage_range 25232 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25248 : (List.range' 25248 16).all checkCoverage=true := indexed_coverage_range 25248 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25264 : (List.range' 25264 16).all checkCoverage=true := indexed_coverage_range 25264 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25280 : (List.range' 25280 16).all checkCoverage=true := indexed_coverage_range 25280 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25296 : (List.range' 25296 14).all checkCoverage=true := indexed_coverage_range 25296 14 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25310_12649 : (List.range' 12649 7).all (neighborCheck 25310)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25310_12656 : (List.range' 12656 10).all (neighborCheck 25310)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25310_12666 : (List.range' 12666 10).all (neighborCheck 25310)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25310_12676 : (List.range' 12676 10).all (neighborCheck 25310)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25310_12686 : (List.range' 12686 10).all (neighborCheck 25310)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25310_12696 : (List.range' 12696 10).all (neighborCheck 25310)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25310_12706 : (List.range' 12706 8).all (neighborCheck 25310)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25310 : (List.range' 25310 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25310 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25310_12649
      (checked_append 12656 10 10 partners25310_12656 partners25310_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25310_12676 partners25310_12686)
      (checked_append 12696 10 8 partners25310_12696 partners25310_12706))))

theorem coverRun25310 : (List.range' 25310 1).all checkCoverage=true :=
  cornerCoverage25310
set_option maxRecDepth 20000 in
theorem coverRun25311 : (List.range' 25311 1).all checkCoverage=true := indexed_coverage_range 25311 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25312_6570 : (List.range' 6570 5).all (neighborCheck 25312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25312_6575 : (List.range' 6575 5).all (neighborCheck 25312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25312_6580 : (List.range' 6580 5).all (neighborCheck 25312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25312_6585 : (List.range' 6585 5).all (neighborCheck 25312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25312_6590 : (List.range' 6590 5).all (neighborCheck 25312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25312_6595 : (List.range' 6595 7).all (neighborCheck 25312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25312_6602 : (List.range' 6602 10).all (neighborCheck 25312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25312_6612 : (List.range' 6612 10).all (neighborCheck 25312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25312_6622 : (List.range' 6622 10).all (neighborCheck 25312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25312_6632 : (List.range' 6632 10).all (neighborCheck 25312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25312_6642 : (List.range' 6642 10).all (neighborCheck 25312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25312_6652 : (List.range' 6652 10).all (neighborCheck 25312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25312_6662 : (List.range' 6662 10).all (neighborCheck 25312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25312_6672 : (List.range' 6672 10).all (neighborCheck 25312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25312_6682 : (List.range' 6682 7).all (neighborCheck 25312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25312 : (List.range' 25312 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25312 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25312_6570
        (checked_append 6575 5 5 partners25312_6575 partners25312_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25312_6585 partners25312_6590)
        (checked_append 6595 7 10 partners25312_6595 partners25312_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25312_6612 partners25312_6622)
        (checked_append 6632 10 10 partners25312_6632 partners25312_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25312_6652 partners25312_6662)
        (checked_append 6672 10 7 partners25312_6672 partners25312_6682)))))

theorem coverRun25312 : (List.range' 25312 1).all checkCoverage=true :=
  cornerCoverage25312
set_option maxRecDepth 20000 in
theorem coverRun25313 : (List.range' 25313 16).all checkCoverage=true := indexed_coverage_range 25313 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25329 : (List.range' 25329 3).all checkCoverage=true := indexed_coverage_range 25329 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25332_12649 : (List.range' 12649 7).all (neighborCheck 25332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25332_12656 : (List.range' 12656 10).all (neighborCheck 25332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25332_12666 : (List.range' 12666 10).all (neighborCheck 25332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25332_12676 : (List.range' 12676 10).all (neighborCheck 25332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25332_12686 : (List.range' 12686 10).all (neighborCheck 25332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25332_12696 : (List.range' 12696 10).all (neighborCheck 25332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25332_12706 : (List.range' 12706 8).all (neighborCheck 25332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25332 : (List.range' 25332 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25332 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25332_12649
      (checked_append 12656 10 10 partners25332_12656 partners25332_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25332_12676 partners25332_12686)
      (checked_append 12696 10 8 partners25332_12696 partners25332_12706))))

theorem coverRun25332 : (List.range' 25332 1).all checkCoverage=true :=
  cornerCoverage25332
set_option maxRecDepth 20000 in
theorem coverRun25333 : (List.range' 25333 1).all checkCoverage=true := indexed_coverage_range 25333 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25334_6570 : (List.range' 6570 5).all (neighborCheck 25334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25334_6575 : (List.range' 6575 5).all (neighborCheck 25334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25334_6580 : (List.range' 6580 5).all (neighborCheck 25334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25334_6585 : (List.range' 6585 5).all (neighborCheck 25334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25334_6590 : (List.range' 6590 5).all (neighborCheck 25334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25334_6595 : (List.range' 6595 7).all (neighborCheck 25334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25334_6602 : (List.range' 6602 10).all (neighborCheck 25334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25334_6612 : (List.range' 6612 10).all (neighborCheck 25334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25334_6622 : (List.range' 6622 10).all (neighborCheck 25334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25334_6632 : (List.range' 6632 10).all (neighborCheck 25334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25334_6642 : (List.range' 6642 10).all (neighborCheck 25334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25334_6652 : (List.range' 6652 10).all (neighborCheck 25334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25334_6662 : (List.range' 6662 10).all (neighborCheck 25334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25334_6672 : (List.range' 6672 10).all (neighborCheck 25334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25334_6682 : (List.range' 6682 7).all (neighborCheck 25334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25334 : (List.range' 25334 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25334 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25334_6570
        (checked_append 6575 5 5 partners25334_6575 partners25334_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25334_6585 partners25334_6590)
        (checked_append 6595 7 10 partners25334_6595 partners25334_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25334_6612 partners25334_6622)
        (checked_append 6632 10 10 partners25334_6632 partners25334_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25334_6652 partners25334_6662)
        (checked_append 6672 10 7 partners25334_6672 partners25334_6682)))))

theorem coverRun25334 : (List.range' 25334 1).all checkCoverage=true :=
  cornerCoverage25334
set_option maxRecDepth 20000 in
private theorem partners25335_12649 : (List.range' 12649 7).all (neighborCheck 25335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25335_12656 : (List.range' 12656 10).all (neighborCheck 25335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25335_12666 : (List.range' 12666 10).all (neighborCheck 25335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25335_12676 : (List.range' 12676 10).all (neighborCheck 25335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25335_12686 : (List.range' 12686 10).all (neighborCheck 25335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25335_12696 : (List.range' 12696 10).all (neighborCheck 25335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25335_12706 : (List.range' 12706 8).all (neighborCheck 25335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25335 : (List.range' 25335 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25335 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25335_12649
      (checked_append 12656 10 10 partners25335_12656 partners25335_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25335_12676 partners25335_12686)
      (checked_append 12696 10 8 partners25335_12696 partners25335_12706))))

theorem coverRun25335 : (List.range' 25335 1).all checkCoverage=true :=
  cornerCoverage25335
set_option maxRecDepth 20000 in
theorem coverRun25336 : (List.range' 25336 2).all checkCoverage=true := indexed_coverage_range 25336 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25338_12649 : (List.range' 12649 7).all (neighborCheck 25338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25338_12656 : (List.range' 12656 10).all (neighborCheck 25338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25338_12666 : (List.range' 12666 10).all (neighborCheck 25338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25338_12676 : (List.range' 12676 10).all (neighborCheck 25338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25338_12686 : (List.range' 12686 10).all (neighborCheck 25338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25338_12696 : (List.range' 12696 10).all (neighborCheck 25338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25338_12706 : (List.range' 12706 8).all (neighborCheck 25338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25338 : (List.range' 25338 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25338 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25338_12649
      (checked_append 12656 10 10 partners25338_12656 partners25338_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25338_12676 partners25338_12686)
      (checked_append 12696 10 8 partners25338_12696 partners25338_12706))))

theorem coverRun25338 : (List.range' 25338 1).all checkCoverage=true :=
  cornerCoverage25338
set_option maxRecDepth 20000 in
theorem coverRun25339 : (List.range' 25339 2).all checkCoverage=true := indexed_coverage_range 25339 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar46_2 (a : Nat) (lo : 25200≤a) (hi : a<25341) : checkCoverage a=true := by
  by_cases s25312 : a<25312
  ·
    by_cases s25264 : a<25264
    ·
      by_cases s25232 : a<25232
      ·
        by_cases s25216 : a<25216
        ·
          exact List.all_eq_true.mp coverRun25200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25248 : a<25248
        ·
          exact List.all_eq_true.mp coverRun25232 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25248 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25296 : a<25296
      ·
        by_cases s25280 : a<25280
        ·
          exact List.all_eq_true.mp coverRun25264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25310 : a<25310
        ·
          exact List.all_eq_true.mp coverRun25296 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25311 : a<25311
          ·
            exact List.all_eq_true.mp coverRun25310 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun25311 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s25334 : a<25334
    ·
      by_cases s25329 : a<25329
      ·
        by_cases s25313 : a<25313
        ·
          exact List.all_eq_true.mp coverRun25312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25313 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25332 : a<25332
        ·
          exact List.all_eq_true.mp coverRun25329 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25333 : a<25333
          ·
            exact List.all_eq_true.mp coverRun25332 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun25333 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25336 : a<25336
      ·
        by_cases s25335 : a<25335
        ·
          exact List.all_eq_true.mp coverRun25334 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25335 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25338 : a<25338
        ·
          exact List.all_eq_true.mp coverRun25336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25339 : a<25339
          ·
            exact List.all_eq_true.mp coverRun25338 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun25339 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
