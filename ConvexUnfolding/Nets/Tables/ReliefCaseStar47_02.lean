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
private theorem partners25404_6570 : (List.range' 6570 5).all (neighborCheck 25404)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25404_6575 : (List.range' 6575 5).all (neighborCheck 25404)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25404_6580 : (List.range' 6580 5).all (neighborCheck 25404)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25404_6585 : (List.range' 6585 5).all (neighborCheck 25404)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25404_6590 : (List.range' 6590 5).all (neighborCheck 25404)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25404_6595 : (List.range' 6595 7).all (neighborCheck 25404)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25404_6602 : (List.range' 6602 10).all (neighborCheck 25404)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25404_6612 : (List.range' 6612 10).all (neighborCheck 25404)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25404_6622 : (List.range' 6622 10).all (neighborCheck 25404)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25404_6632 : (List.range' 6632 10).all (neighborCheck 25404)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25404_6642 : (List.range' 6642 10).all (neighborCheck 25404)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25404_6652 : (List.range' 6652 10).all (neighborCheck 25404)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25404_6662 : (List.range' 6662 10).all (neighborCheck 25404)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25404_6672 : (List.range' 6672 10).all (neighborCheck 25404)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25404_6682 : (List.range' 6682 7).all (neighborCheck 25404)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25404 : (List.range' 25404 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25404 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25404_6570
        (checked_append 6575 5 5 partners25404_6575 partners25404_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25404_6585 partners25404_6590)
        (checked_append 6595 7 10 partners25404_6595 partners25404_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25404_6612 partners25404_6622)
        (checked_append 6632 10 10 partners25404_6632 partners25404_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25404_6652 partners25404_6662)
        (checked_append 6672 10 7 partners25404_6672 partners25404_6682)))))

theorem coverRun25404 : (List.range' 25404 1).all checkCoverage=true :=
  cornerCoverage25404
set_option maxRecDepth 20000 in
theorem coverRun25405 : (List.range' 25405 2).all checkCoverage=true := indexed_coverage_range 25405 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25407_6570 : (List.range' 6570 5).all (neighborCheck 25407)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25407_6575 : (List.range' 6575 5).all (neighborCheck 25407)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25407_6580 : (List.range' 6580 5).all (neighborCheck 25407)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25407_6585 : (List.range' 6585 5).all (neighborCheck 25407)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25407_6590 : (List.range' 6590 5).all (neighborCheck 25407)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25407_6595 : (List.range' 6595 7).all (neighborCheck 25407)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25407_6602 : (List.range' 6602 10).all (neighborCheck 25407)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25407_6612 : (List.range' 6612 10).all (neighborCheck 25407)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25407_6622 : (List.range' 6622 10).all (neighborCheck 25407)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25407_6632 : (List.range' 6632 10).all (neighborCheck 25407)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25407_6642 : (List.range' 6642 10).all (neighborCheck 25407)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25407_6652 : (List.range' 6652 10).all (neighborCheck 25407)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25407_6662 : (List.range' 6662 10).all (neighborCheck 25407)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25407_6672 : (List.range' 6672 10).all (neighborCheck 25407)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25407_6682 : (List.range' 6682 7).all (neighborCheck 25407)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25407 : (List.range' 25407 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25407 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25407_6570
        (checked_append 6575 5 5 partners25407_6575 partners25407_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25407_6585 partners25407_6590)
        (checked_append 6595 7 10 partners25407_6595 partners25407_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25407_6612 partners25407_6622)
        (checked_append 6632 10 10 partners25407_6632 partners25407_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25407_6652 partners25407_6662)
        (checked_append 6672 10 7 partners25407_6672 partners25407_6682)))))

theorem coverRun25407 : (List.range' 25407 1).all checkCoverage=true :=
  cornerCoverage25407
set_option maxRecDepth 20000 in
theorem coverRun25408 : (List.range' 25408 2).all checkCoverage=true := indexed_coverage_range 25408 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25410_6570 : (List.range' 6570 5).all (neighborCheck 25410)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25410_6575 : (List.range' 6575 5).all (neighborCheck 25410)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25410_6580 : (List.range' 6580 5).all (neighborCheck 25410)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25410_6585 : (List.range' 6585 5).all (neighborCheck 25410)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25410_6590 : (List.range' 6590 5).all (neighborCheck 25410)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25410_6595 : (List.range' 6595 7).all (neighborCheck 25410)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25410_6602 : (List.range' 6602 10).all (neighborCheck 25410)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25410_6612 : (List.range' 6612 10).all (neighborCheck 25410)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25410_6622 : (List.range' 6622 10).all (neighborCheck 25410)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25410_6632 : (List.range' 6632 10).all (neighborCheck 25410)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25410_6642 : (List.range' 6642 10).all (neighborCheck 25410)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25410_6652 : (List.range' 6652 10).all (neighborCheck 25410)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25410_6662 : (List.range' 6662 10).all (neighborCheck 25410)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25410_6672 : (List.range' 6672 10).all (neighborCheck 25410)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25410_6682 : (List.range' 6682 7).all (neighborCheck 25410)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25410 : (List.range' 25410 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25410 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25410_6570
        (checked_append 6575 5 5 partners25410_6575 partners25410_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25410_6585 partners25410_6590)
        (checked_append 6595 7 10 partners25410_6595 partners25410_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25410_6612 partners25410_6622)
        (checked_append 6632 10 10 partners25410_6632 partners25410_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25410_6652 partners25410_6662)
        (checked_append 6672 10 7 partners25410_6672 partners25410_6682)))))

theorem coverRun25410 : (List.range' 25410 1).all checkCoverage=true :=
  cornerCoverage25410
set_option maxRecDepth 20000 in
theorem coverRun25411 : (List.range' 25411 2).all checkCoverage=true := indexed_coverage_range 25411 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25413_6570 : (List.range' 6570 5).all (neighborCheck 25413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25413_6575 : (List.range' 6575 5).all (neighborCheck 25413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25413_6580 : (List.range' 6580 5).all (neighborCheck 25413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25413_6585 : (List.range' 6585 5).all (neighborCheck 25413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25413_6590 : (List.range' 6590 5).all (neighborCheck 25413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25413_6595 : (List.range' 6595 7).all (neighborCheck 25413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25413_6602 : (List.range' 6602 10).all (neighborCheck 25413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25413_6612 : (List.range' 6612 10).all (neighborCheck 25413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25413_6622 : (List.range' 6622 10).all (neighborCheck 25413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25413_6632 : (List.range' 6632 10).all (neighborCheck 25413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25413_6642 : (List.range' 6642 10).all (neighborCheck 25413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25413_6652 : (List.range' 6652 10).all (neighborCheck 25413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25413_6662 : (List.range' 6662 10).all (neighborCheck 25413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25413_6672 : (List.range' 6672 10).all (neighborCheck 25413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25413_6682 : (List.range' 6682 7).all (neighborCheck 25413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25413 : (List.range' 25413 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25413 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25413_6570
        (checked_append 6575 5 5 partners25413_6575 partners25413_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25413_6585 partners25413_6590)
        (checked_append 6595 7 10 partners25413_6595 partners25413_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25413_6612 partners25413_6622)
        (checked_append 6632 10 10 partners25413_6632 partners25413_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25413_6652 partners25413_6662)
        (checked_append 6672 10 7 partners25413_6672 partners25413_6682)))))

theorem coverRun25413 : (List.range' 25413 1).all checkCoverage=true :=
  cornerCoverage25413
set_option maxRecDepth 20000 in
theorem coverRun25414 : (List.range' 25414 16).all checkCoverage=true := indexed_coverage_range 25414 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25430 : (List.range' 25430 16).all checkCoverage=true := indexed_coverage_range 25430 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25446 : (List.range' 25446 16).all checkCoverage=true := indexed_coverage_range 25446 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25462 : (List.range' 25462 16).all checkCoverage=true := indexed_coverage_range 25462 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25478 : (List.range' 25478 16).all checkCoverage=true := indexed_coverage_range 25478 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25494 : (List.range' 25494 16).all checkCoverage=true := indexed_coverage_range 25494 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25510 : (List.range' 25510 16).all checkCoverage=true := indexed_coverage_range 25510 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25526 : (List.range' 25526 16).all checkCoverage=true := indexed_coverage_range 25526 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25542 : (List.range' 25542 16).all checkCoverage=true := indexed_coverage_range 25542 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25558 : (List.range' 25558 16).all checkCoverage=true := indexed_coverage_range 25558 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25574 : (List.range' 25574 10).all checkCoverage=true := indexed_coverage_range 25574 10 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar47_2 (a : Nat) (lo : 25404≤a) (hi : a<25584) : checkCoverage a=true := by
  by_cases s25446 : a<25446
  ·
    by_cases s25410 : a<25410
    ·
      by_cases s25407 : a<25407
      ·
        by_cases s25405 : a<25405
        ·
          exact List.all_eq_true.mp coverRun25404 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25405 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25408 : a<25408
        ·
          exact List.all_eq_true.mp coverRun25407 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25413 : a<25413
      ·
        by_cases s25411 : a<25411
        ·
          exact List.all_eq_true.mp coverRun25410 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25411 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25414 : a<25414
        ·
          exact List.all_eq_true.mp coverRun25413 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25430 : a<25430
          ·
            exact List.all_eq_true.mp coverRun25414 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun25430 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s25510 : a<25510
    ·
      by_cases s25478 : a<25478
      ·
        by_cases s25462 : a<25462
        ·
          exact List.all_eq_true.mp coverRun25446 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25462 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25494 : a<25494
        ·
          exact List.all_eq_true.mp coverRun25478 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25494 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25542 : a<25542
      ·
        by_cases s25526 : a<25526
        ·
          exact List.all_eq_true.mp coverRun25510 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25526 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25558 : a<25558
        ·
          exact List.all_eq_true.mp coverRun25542 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25574 : a<25574
          ·
            exact List.all_eq_true.mp coverRun25558 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun25574 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
