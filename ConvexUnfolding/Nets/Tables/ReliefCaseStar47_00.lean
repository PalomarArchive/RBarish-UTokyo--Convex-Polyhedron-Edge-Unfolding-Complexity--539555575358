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
private theorem partners25380_6570 : (List.range' 6570 5).all (neighborCheck 25380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25380_6575 : (List.range' 6575 5).all (neighborCheck 25380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25380_6580 : (List.range' 6580 5).all (neighborCheck 25380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25380_6585 : (List.range' 6585 5).all (neighborCheck 25380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25380_6590 : (List.range' 6590 5).all (neighborCheck 25380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25380_6595 : (List.range' 6595 7).all (neighborCheck 25380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25380_6602 : (List.range' 6602 10).all (neighborCheck 25380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25380_6612 : (List.range' 6612 10).all (neighborCheck 25380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25380_6622 : (List.range' 6622 10).all (neighborCheck 25380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25380_6632 : (List.range' 6632 10).all (neighborCheck 25380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25380_6642 : (List.range' 6642 10).all (neighborCheck 25380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25380_6652 : (List.range' 6652 10).all (neighborCheck 25380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25380_6662 : (List.range' 6662 10).all (neighborCheck 25380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25380_6672 : (List.range' 6672 10).all (neighborCheck 25380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25380_6682 : (List.range' 6682 7).all (neighborCheck 25380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25380 : (List.range' 25380 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25380 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25380_6570
        (checked_append 6575 5 5 partners25380_6575 partners25380_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25380_6585 partners25380_6590)
        (checked_append 6595 7 10 partners25380_6595 partners25380_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25380_6612 partners25380_6622)
        (checked_append 6632 10 10 partners25380_6632 partners25380_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25380_6652 partners25380_6662)
        (checked_append 6672 10 7 partners25380_6672 partners25380_6682)))))

theorem coverRun25380 : (List.range' 25380 1).all checkCoverage=true :=
  cornerCoverage25380
set_option maxRecDepth 20000 in
theorem coverRun25381 : (List.range' 25381 2).all checkCoverage=true := indexed_coverage_range 25381 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25383_6570 : (List.range' 6570 5).all (neighborCheck 25383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25383_6575 : (List.range' 6575 5).all (neighborCheck 25383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25383_6580 : (List.range' 6580 5).all (neighborCheck 25383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25383_6585 : (List.range' 6585 5).all (neighborCheck 25383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25383_6590 : (List.range' 6590 5).all (neighborCheck 25383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25383_6595 : (List.range' 6595 7).all (neighborCheck 25383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25383_6602 : (List.range' 6602 10).all (neighborCheck 25383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25383_6612 : (List.range' 6612 10).all (neighborCheck 25383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25383_6622 : (List.range' 6622 10).all (neighborCheck 25383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25383_6632 : (List.range' 6632 10).all (neighborCheck 25383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25383_6642 : (List.range' 6642 10).all (neighborCheck 25383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25383_6652 : (List.range' 6652 10).all (neighborCheck 25383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25383_6662 : (List.range' 6662 10).all (neighborCheck 25383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25383_6672 : (List.range' 6672 10).all (neighborCheck 25383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25383_6682 : (List.range' 6682 7).all (neighborCheck 25383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25383 : (List.range' 25383 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25383 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25383_6570
        (checked_append 6575 5 5 partners25383_6575 partners25383_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25383_6585 partners25383_6590)
        (checked_append 6595 7 10 partners25383_6595 partners25383_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25383_6612 partners25383_6622)
        (checked_append 6632 10 10 partners25383_6632 partners25383_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25383_6652 partners25383_6662)
        (checked_append 6672 10 7 partners25383_6672 partners25383_6682)))))

theorem coverRun25383 : (List.range' 25383 1).all checkCoverage=true :=
  cornerCoverage25383
set_option maxRecDepth 20000 in
theorem coverRun25384 : (List.range' 25384 2).all checkCoverage=true := indexed_coverage_range 25384 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25386_6570 : (List.range' 6570 5).all (neighborCheck 25386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25386_6575 : (List.range' 6575 5).all (neighborCheck 25386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25386_6580 : (List.range' 6580 5).all (neighborCheck 25386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25386_6585 : (List.range' 6585 5).all (neighborCheck 25386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25386_6590 : (List.range' 6590 5).all (neighborCheck 25386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25386_6595 : (List.range' 6595 7).all (neighborCheck 25386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25386_6602 : (List.range' 6602 10).all (neighborCheck 25386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25386_6612 : (List.range' 6612 10).all (neighborCheck 25386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25386_6622 : (List.range' 6622 10).all (neighborCheck 25386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25386_6632 : (List.range' 6632 10).all (neighborCheck 25386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25386_6642 : (List.range' 6642 10).all (neighborCheck 25386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25386_6652 : (List.range' 6652 10).all (neighborCheck 25386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25386_6662 : (List.range' 6662 10).all (neighborCheck 25386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25386_6672 : (List.range' 6672 10).all (neighborCheck 25386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25386_6682 : (List.range' 6682 7).all (neighborCheck 25386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25386 : (List.range' 25386 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25386 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25386_6570
        (checked_append 6575 5 5 partners25386_6575 partners25386_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25386_6585 partners25386_6590)
        (checked_append 6595 7 10 partners25386_6595 partners25386_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25386_6612 partners25386_6622)
        (checked_append 6632 10 10 partners25386_6632 partners25386_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25386_6652 partners25386_6662)
        (checked_append 6672 10 7 partners25386_6672 partners25386_6682)))))

theorem coverRun25386 : (List.range' 25386 1).all checkCoverage=true :=
  cornerCoverage25386
set_option maxRecDepth 20000 in
theorem coverRun25387 : (List.range' 25387 2).all checkCoverage=true := indexed_coverage_range 25387 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25389_6570 : (List.range' 6570 5).all (neighborCheck 25389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25389_6575 : (List.range' 6575 5).all (neighborCheck 25389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25389_6580 : (List.range' 6580 5).all (neighborCheck 25389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25389_6585 : (List.range' 6585 5).all (neighborCheck 25389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25389_6590 : (List.range' 6590 5).all (neighborCheck 25389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25389_6595 : (List.range' 6595 7).all (neighborCheck 25389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25389_6602 : (List.range' 6602 10).all (neighborCheck 25389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25389_6612 : (List.range' 6612 10).all (neighborCheck 25389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25389_6622 : (List.range' 6622 10).all (neighborCheck 25389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25389_6632 : (List.range' 6632 10).all (neighborCheck 25389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25389_6642 : (List.range' 6642 10).all (neighborCheck 25389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25389_6652 : (List.range' 6652 10).all (neighborCheck 25389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25389_6662 : (List.range' 6662 10).all (neighborCheck 25389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25389_6672 : (List.range' 6672 10).all (neighborCheck 25389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25389_6682 : (List.range' 6682 7).all (neighborCheck 25389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25389 : (List.range' 25389 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25389 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners25389_6570
        (checked_append 6575 5 5 partners25389_6575 partners25389_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners25389_6585 partners25389_6590)
        (checked_append 6595 7 10 partners25389_6595 partners25389_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners25389_6612 partners25389_6622)
        (checked_append 6632 10 10 partners25389_6632 partners25389_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners25389_6652 partners25389_6662)
        (checked_append 6672 10 7 partners25389_6672 partners25389_6682)))))

theorem coverRun25389 : (List.range' 25389 1).all checkCoverage=true :=
  cornerCoverage25389
set_option maxRecDepth 20000 in
theorem coverRun25390 : (List.range' 25390 2).all checkCoverage=true := indexed_coverage_range 25390 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar47_0 (a : Nat) (lo : 25380≤a) (hi : a<25392) : checkCoverage a=true := by
  by_cases s25386 : a<25386
  ·
    by_cases s25383 : a<25383
    ·
      by_cases s25381 : a<25381
      ·
        exact List.all_eq_true.mp coverRun25380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun25381 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25384 : a<25384
      ·
        exact List.all_eq_true.mp coverRun25383 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun25384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s25389 : a<25389
    ·
      by_cases s25387 : a<25387
      ·
        exact List.all_eq_true.mp coverRun25386 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun25387 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25390 : a<25390
      ·
        exact List.all_eq_true.mp coverRun25389 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun25390 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
