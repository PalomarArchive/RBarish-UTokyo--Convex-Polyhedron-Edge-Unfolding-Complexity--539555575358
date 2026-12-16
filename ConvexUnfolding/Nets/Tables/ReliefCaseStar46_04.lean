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
private theorem partners25368_12649 : (List.range' 12649 7).all (neighborCheck 25368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25368_12656 : (List.range' 12656 10).all (neighborCheck 25368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25368_12666 : (List.range' 12666 10).all (neighborCheck 25368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25368_12676 : (List.range' 12676 10).all (neighborCheck 25368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25368_12686 : (List.range' 12686 10).all (neighborCheck 25368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25368_12696 : (List.range' 12696 10).all (neighborCheck 25368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25368_12706 : (List.range' 12706 8).all (neighborCheck 25368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25368 : (List.range' 25368 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25368 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25368_12649
      (checked_append 12656 10 10 partners25368_12656 partners25368_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25368_12676 partners25368_12686)
      (checked_append 12696 10 8 partners25368_12696 partners25368_12706))))

theorem coverRun25368 : (List.range' 25368 1).all checkCoverage=true :=
  cornerCoverage25368
set_option maxRecDepth 20000 in
theorem coverRun25369 : (List.range' 25369 2).all checkCoverage=true := indexed_coverage_range 25369 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25371_6570 : (List.range' 6570 5).all (neighborCheck 25371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25371_6575 : (List.range' 6575 5).all (neighborCheck 25371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25371_6580 : (List.range' 6580 5).all (neighborCheck 25371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25371_6585 : (List.range' 6585 5).all (neighborCheck 25371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25371_6590 : (List.range' 6590 5).all (neighborCheck 25371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25371_6595 : (List.range' 6595 7).all (neighborCheck 25371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25371_6602 : (List.range' 6602 10).all (neighborCheck 25371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25371_6612 : (List.range' 6612 10).all (neighborCheck 25371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25371_6622 : (List.range' 6622 10).all (neighborCheck 25371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25371_6632 : (List.range' 6632 10).all (neighborCheck 25371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25371_6642 : (List.range' 6642 10).all (neighborCheck 25371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25371_6652 : (List.range' 6652 10).all (neighborCheck 25371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25371_6662 : (List.range' 6662 10).all (neighborCheck 25371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25371_6672 : (List.range' 6672 10).all (neighborCheck 25371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25371_6682 : (List.range' 6682 7).all (neighborCheck 25371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25371 : (List.range' 25371 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25371 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25371_6570
        (checked_append 6575 5 5 partners25371_6575 partners25371_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25371_6585 partners25371_6590)
        (checked_append 6595 7 10 partners25371_6595 partners25371_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25371_6612 partners25371_6622)
        (checked_append 6632 10 10 partners25371_6632 partners25371_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25371_6652 partners25371_6662)
        (checked_append 6672 10 7 partners25371_6672 partners25371_6682)))))

theorem coverRun25371 : (List.range' 25371 1).all checkCoverage=true :=
  cornerCoverage25371
set_option maxRecDepth 20000 in
theorem coverRun25372 : (List.range' 25372 2).all checkCoverage=true := indexed_coverage_range 25372 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25374_6570 : (List.range' 6570 5).all (neighborCheck 25374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25374_6575 : (List.range' 6575 5).all (neighborCheck 25374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25374_6580 : (List.range' 6580 5).all (neighborCheck 25374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25374_6585 : (List.range' 6585 5).all (neighborCheck 25374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25374_6590 : (List.range' 6590 5).all (neighborCheck 25374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25374_6595 : (List.range' 6595 7).all (neighborCheck 25374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25374_6602 : (List.range' 6602 10).all (neighborCheck 25374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25374_6612 : (List.range' 6612 10).all (neighborCheck 25374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25374_6622 : (List.range' 6622 10).all (neighborCheck 25374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25374_6632 : (List.range' 6632 10).all (neighborCheck 25374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25374_6642 : (List.range' 6642 10).all (neighborCheck 25374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25374_6652 : (List.range' 6652 10).all (neighborCheck 25374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25374_6662 : (List.range' 6662 10).all (neighborCheck 25374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25374_6672 : (List.range' 6672 10).all (neighborCheck 25374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25374_6682 : (List.range' 6682 7).all (neighborCheck 25374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25374 : (List.range' 25374 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25374 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25374_6570
        (checked_append 6575 5 5 partners25374_6575 partners25374_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25374_6585 partners25374_6590)
        (checked_append 6595 7 10 partners25374_6595 partners25374_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25374_6612 partners25374_6622)
        (checked_append 6632 10 10 partners25374_6632 partners25374_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25374_6652 partners25374_6662)
        (checked_append 6672 10 7 partners25374_6672 partners25374_6682)))))

theorem coverRun25374 : (List.range' 25374 1).all checkCoverage=true :=
  cornerCoverage25374
set_option maxRecDepth 20000 in
theorem coverRun25375 : (List.range' 25375 2).all checkCoverage=true := indexed_coverage_range 25375 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25377_6570 : (List.range' 6570 5).all (neighborCheck 25377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25377_6575 : (List.range' 6575 5).all (neighborCheck 25377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25377_6580 : (List.range' 6580 5).all (neighborCheck 25377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25377_6585 : (List.range' 6585 5).all (neighborCheck 25377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25377_6590 : (List.range' 6590 5).all (neighborCheck 25377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25377_6595 : (List.range' 6595 7).all (neighborCheck 25377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25377_6602 : (List.range' 6602 10).all (neighborCheck 25377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25377_6612 : (List.range' 6612 10).all (neighborCheck 25377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25377_6622 : (List.range' 6622 10).all (neighborCheck 25377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25377_6632 : (List.range' 6632 10).all (neighborCheck 25377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25377_6642 : (List.range' 6642 10).all (neighborCheck 25377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25377_6652 : (List.range' 6652 10).all (neighborCheck 25377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25377_6662 : (List.range' 6662 10).all (neighborCheck 25377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25377_6672 : (List.range' 6672 10).all (neighborCheck 25377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25377_6682 : (List.range' 6682 7).all (neighborCheck 25377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25377 : (List.range' 25377 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25377 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25377_6570
        (checked_append 6575 5 5 partners25377_6575 partners25377_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25377_6585 partners25377_6590)
        (checked_append 6595 7 10 partners25377_6595 partners25377_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25377_6612 partners25377_6622)
        (checked_append 6632 10 10 partners25377_6632 partners25377_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25377_6652 partners25377_6662)
        (checked_append 6672 10 7 partners25377_6672 partners25377_6682)))))

theorem coverRun25377 : (List.range' 25377 1).all checkCoverage=true :=
  cornerCoverage25377
set_option maxRecDepth 20000 in
theorem coverRun25378 : (List.range' 25378 2).all checkCoverage=true := indexed_coverage_range 25378 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar46_4 (a : Nat) (lo : 25368≤a) (hi : a<25380) : checkCoverage a=true := by
  by_cases s25374 : a<25374
  ·
    by_cases s25371 : a<25371
    ·
      by_cases s25369 : a<25369
      ·
        exact List.all_eq_true.mp coverRun25368 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun25369 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25372 : a<25372
      ·
        exact List.all_eq_true.mp coverRun25371 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun25372 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s25377 : a<25377
    ·
      by_cases s25375 : a<25375
      ·
        exact List.all_eq_true.mp coverRun25374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun25375 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25378 : a<25378
      ·
        exact List.all_eq_true.mp coverRun25377 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun25378 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
