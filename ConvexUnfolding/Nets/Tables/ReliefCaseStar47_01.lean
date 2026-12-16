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
private theorem partners25392_6570 : (List.range' 6570 5).all (neighborCheck 25392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25392_6575 : (List.range' 6575 5).all (neighborCheck 25392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25392_6580 : (List.range' 6580 5).all (neighborCheck 25392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25392_6585 : (List.range' 6585 5).all (neighborCheck 25392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25392_6590 : (List.range' 6590 5).all (neighborCheck 25392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25392_6595 : (List.range' 6595 7).all (neighborCheck 25392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25392_6602 : (List.range' 6602 10).all (neighborCheck 25392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25392_6612 : (List.range' 6612 10).all (neighborCheck 25392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25392_6622 : (List.range' 6622 10).all (neighborCheck 25392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25392_6632 : (List.range' 6632 10).all (neighborCheck 25392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25392_6642 : (List.range' 6642 10).all (neighborCheck 25392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25392_6652 : (List.range' 6652 10).all (neighborCheck 25392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25392_6662 : (List.range' 6662 10).all (neighborCheck 25392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25392_6672 : (List.range' 6672 10).all (neighborCheck 25392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25392_6682 : (List.range' 6682 7).all (neighborCheck 25392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25392 : (List.range' 25392 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25392 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25392_6570
        (checked_append 6575 5 5 partners25392_6575 partners25392_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25392_6585 partners25392_6590)
        (checked_append 6595 7 10 partners25392_6595 partners25392_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25392_6612 partners25392_6622)
        (checked_append 6632 10 10 partners25392_6632 partners25392_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25392_6652 partners25392_6662)
        (checked_append 6672 10 7 partners25392_6672 partners25392_6682)))))

theorem coverRun25392 : (List.range' 25392 1).all checkCoverage=true :=
  cornerCoverage25392
set_option maxRecDepth 20000 in
theorem coverRun25393 : (List.range' 25393 2).all checkCoverage=true := indexed_coverage_range 25393 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25395_6570 : (List.range' 6570 5).all (neighborCheck 25395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25395_6575 : (List.range' 6575 5).all (neighborCheck 25395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25395_6580 : (List.range' 6580 5).all (neighborCheck 25395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25395_6585 : (List.range' 6585 5).all (neighborCheck 25395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25395_6590 : (List.range' 6590 5).all (neighborCheck 25395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25395_6595 : (List.range' 6595 7).all (neighborCheck 25395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25395_6602 : (List.range' 6602 10).all (neighborCheck 25395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25395_6612 : (List.range' 6612 10).all (neighborCheck 25395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25395_6622 : (List.range' 6622 10).all (neighborCheck 25395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25395_6632 : (List.range' 6632 10).all (neighborCheck 25395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25395_6642 : (List.range' 6642 10).all (neighborCheck 25395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25395_6652 : (List.range' 6652 10).all (neighborCheck 25395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25395_6662 : (List.range' 6662 10).all (neighborCheck 25395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25395_6672 : (List.range' 6672 10).all (neighborCheck 25395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25395_6682 : (List.range' 6682 7).all (neighborCheck 25395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25395 : (List.range' 25395 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25395 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25395_6570
        (checked_append 6575 5 5 partners25395_6575 partners25395_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25395_6585 partners25395_6590)
        (checked_append 6595 7 10 partners25395_6595 partners25395_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25395_6612 partners25395_6622)
        (checked_append 6632 10 10 partners25395_6632 partners25395_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25395_6652 partners25395_6662)
        (checked_append 6672 10 7 partners25395_6672 partners25395_6682)))))

theorem coverRun25395 : (List.range' 25395 1).all checkCoverage=true :=
  cornerCoverage25395
set_option maxRecDepth 20000 in
theorem coverRun25396 : (List.range' 25396 2).all checkCoverage=true := indexed_coverage_range 25396 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25398_6570 : (List.range' 6570 5).all (neighborCheck 25398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25398_6575 : (List.range' 6575 5).all (neighborCheck 25398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25398_6580 : (List.range' 6580 5).all (neighborCheck 25398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25398_6585 : (List.range' 6585 5).all (neighborCheck 25398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25398_6590 : (List.range' 6590 5).all (neighborCheck 25398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25398_6595 : (List.range' 6595 7).all (neighborCheck 25398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25398_6602 : (List.range' 6602 10).all (neighborCheck 25398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25398_6612 : (List.range' 6612 10).all (neighborCheck 25398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25398_6622 : (List.range' 6622 10).all (neighborCheck 25398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25398_6632 : (List.range' 6632 10).all (neighborCheck 25398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25398_6642 : (List.range' 6642 10).all (neighborCheck 25398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25398_6652 : (List.range' 6652 10).all (neighborCheck 25398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25398_6662 : (List.range' 6662 10).all (neighborCheck 25398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25398_6672 : (List.range' 6672 10).all (neighborCheck 25398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25398_6682 : (List.range' 6682 7).all (neighborCheck 25398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25398 : (List.range' 25398 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25398 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25398_6570
        (checked_append 6575 5 5 partners25398_6575 partners25398_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25398_6585 partners25398_6590)
        (checked_append 6595 7 10 partners25398_6595 partners25398_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25398_6612 partners25398_6622)
        (checked_append 6632 10 10 partners25398_6632 partners25398_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25398_6652 partners25398_6662)
        (checked_append 6672 10 7 partners25398_6672 partners25398_6682)))))

theorem coverRun25398 : (List.range' 25398 1).all checkCoverage=true :=
  cornerCoverage25398
set_option maxRecDepth 20000 in
theorem coverRun25399 : (List.range' 25399 2).all checkCoverage=true := indexed_coverage_range 25399 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25401_6570 : (List.range' 6570 5).all (neighborCheck 25401)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25401_6575 : (List.range' 6575 5).all (neighborCheck 25401)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25401_6580 : (List.range' 6580 5).all (neighborCheck 25401)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25401_6585 : (List.range' 6585 5).all (neighborCheck 25401)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25401_6590 : (List.range' 6590 5).all (neighborCheck 25401)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25401_6595 : (List.range' 6595 7).all (neighborCheck 25401)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25401_6602 : (List.range' 6602 10).all (neighborCheck 25401)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25401_6612 : (List.range' 6612 10).all (neighborCheck 25401)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25401_6622 : (List.range' 6622 10).all (neighborCheck 25401)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25401_6632 : (List.range' 6632 10).all (neighborCheck 25401)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25401_6642 : (List.range' 6642 10).all (neighborCheck 25401)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25401_6652 : (List.range' 6652 10).all (neighborCheck 25401)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25401_6662 : (List.range' 6662 10).all (neighborCheck 25401)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25401_6672 : (List.range' 6672 10).all (neighborCheck 25401)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25401_6682 : (List.range' 6682 7).all (neighborCheck 25401)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25401 : (List.range' 25401 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25401 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25401_6570
        (checked_append 6575 5 5 partners25401_6575 partners25401_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25401_6585 partners25401_6590)
        (checked_append 6595 7 10 partners25401_6595 partners25401_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25401_6612 partners25401_6622)
        (checked_append 6632 10 10 partners25401_6632 partners25401_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25401_6652 partners25401_6662)
        (checked_append 6672 10 7 partners25401_6672 partners25401_6682)))))

theorem coverRun25401 : (List.range' 25401 1).all checkCoverage=true :=
  cornerCoverage25401
set_option maxRecDepth 20000 in
theorem coverRun25402 : (List.range' 25402 2).all checkCoverage=true := indexed_coverage_range 25402 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar47_1 (a : Nat) (lo : 25392≤a) (hi : a<25404) : checkCoverage a=true := by
  by_cases s25398 : a<25398
  ·
    by_cases s25395 : a<25395
    ·
      by_cases s25393 : a<25393
      ·
        exact List.all_eq_true.mp coverRun25392 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun25393 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25396 : a<25396
      ·
        exact List.all_eq_true.mp coverRun25395 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun25396 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s25401 : a<25401
    ·
      by_cases s25399 : a<25399
      ·
        exact List.all_eq_true.mp coverRun25398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun25399 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25402 : a<25402
      ·
        exact List.all_eq_true.mp coverRun25401 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun25402 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
