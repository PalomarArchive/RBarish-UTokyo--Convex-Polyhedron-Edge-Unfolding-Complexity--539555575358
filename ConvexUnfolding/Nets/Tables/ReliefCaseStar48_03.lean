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
private theorem partners26178_6570 : (List.range' 6570 5).all (neighborCheck 26178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26178_6575 : (List.range' 6575 5).all (neighborCheck 26178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26178_6580 : (List.range' 6580 5).all (neighborCheck 26178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26178_6585 : (List.range' 6585 5).all (neighborCheck 26178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26178_6590 : (List.range' 6590 5).all (neighborCheck 26178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26178_6595 : (List.range' 6595 7).all (neighborCheck 26178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26178_6602 : (List.range' 6602 10).all (neighborCheck 26178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26178_6612 : (List.range' 6612 10).all (neighborCheck 26178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26178_6622 : (List.range' 6622 10).all (neighborCheck 26178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26178_6632 : (List.range' 6632 10).all (neighborCheck 26178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26178_6642 : (List.range' 6642 10).all (neighborCheck 26178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26178_6652 : (List.range' 6652 10).all (neighborCheck 26178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26178_6662 : (List.range' 6662 10).all (neighborCheck 26178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26178_6672 : (List.range' 6672 10).all (neighborCheck 26178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26178_6682 : (List.range' 6682 7).all (neighborCheck 26178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26178 : (List.range' 26178 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26178 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26178_6570
        (checked_append 6575 5 5 partners26178_6575 partners26178_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26178_6585 partners26178_6590)
        (checked_append 6595 7 10 partners26178_6595 partners26178_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26178_6612 partners26178_6622)
        (checked_append 6632 10 10 partners26178_6632 partners26178_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26178_6652 partners26178_6662)
        (checked_append 6672 10 7 partners26178_6672 partners26178_6682)))))

theorem coverRun26178 : (List.range' 26178 1).all checkCoverage=true :=
  cornerCoverage26178
set_option maxRecDepth 20000 in
theorem coverRun26179 : (List.range' 26179 2).all checkCoverage=true := indexed_coverage_range 26179 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26181_6570 : (List.range' 6570 5).all (neighborCheck 26181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26181_6575 : (List.range' 6575 5).all (neighborCheck 26181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26181_6580 : (List.range' 6580 5).all (neighborCheck 26181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26181_6585 : (List.range' 6585 5).all (neighborCheck 26181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26181_6590 : (List.range' 6590 5).all (neighborCheck 26181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26181_6595 : (List.range' 6595 7).all (neighborCheck 26181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26181_6602 : (List.range' 6602 10).all (neighborCheck 26181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26181_6612 : (List.range' 6612 10).all (neighborCheck 26181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26181_6622 : (List.range' 6622 10).all (neighborCheck 26181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26181_6632 : (List.range' 6632 10).all (neighborCheck 26181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26181_6642 : (List.range' 6642 10).all (neighborCheck 26181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26181_6652 : (List.range' 6652 10).all (neighborCheck 26181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26181_6662 : (List.range' 6662 10).all (neighborCheck 26181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26181_6672 : (List.range' 6672 10).all (neighborCheck 26181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26181_6682 : (List.range' 6682 7).all (neighborCheck 26181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26181 : (List.range' 26181 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26181 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26181_6570
        (checked_append 6575 5 5 partners26181_6575 partners26181_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26181_6585 partners26181_6590)
        (checked_append 6595 7 10 partners26181_6595 partners26181_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26181_6612 partners26181_6622)
        (checked_append 6632 10 10 partners26181_6632 partners26181_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26181_6652 partners26181_6662)
        (checked_append 6672 10 7 partners26181_6672 partners26181_6682)))))

theorem coverRun26181 : (List.range' 26181 1).all checkCoverage=true :=
  cornerCoverage26181
set_option maxRecDepth 20000 in
theorem coverRun26182 : (List.range' 26182 2).all checkCoverage=true := indexed_coverage_range 26182 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26184_6570 : (List.range' 6570 5).all (neighborCheck 26184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26184_6575 : (List.range' 6575 5).all (neighborCheck 26184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26184_6580 : (List.range' 6580 5).all (neighborCheck 26184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26184_6585 : (List.range' 6585 5).all (neighborCheck 26184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26184_6590 : (List.range' 6590 5).all (neighborCheck 26184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26184_6595 : (List.range' 6595 7).all (neighborCheck 26184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26184_6602 : (List.range' 6602 10).all (neighborCheck 26184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26184_6612 : (List.range' 6612 10).all (neighborCheck 26184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26184_6622 : (List.range' 6622 10).all (neighborCheck 26184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26184_6632 : (List.range' 6632 10).all (neighborCheck 26184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26184_6642 : (List.range' 6642 10).all (neighborCheck 26184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26184_6652 : (List.range' 6652 10).all (neighborCheck 26184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26184_6662 : (List.range' 6662 10).all (neighborCheck 26184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26184_6672 : (List.range' 6672 10).all (neighborCheck 26184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26184_6682 : (List.range' 6682 7).all (neighborCheck 26184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26184 : (List.range' 26184 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26184 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26184_6570
        (checked_append 6575 5 5 partners26184_6575 partners26184_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26184_6585 partners26184_6590)
        (checked_append 6595 7 10 partners26184_6595 partners26184_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26184_6612 partners26184_6622)
        (checked_append 6632 10 10 partners26184_6632 partners26184_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26184_6652 partners26184_6662)
        (checked_append 6672 10 7 partners26184_6672 partners26184_6682)))))

theorem coverRun26184 : (List.range' 26184 1).all checkCoverage=true :=
  cornerCoverage26184
set_option maxRecDepth 20000 in
theorem coverRun26185 : (List.range' 26185 2).all checkCoverage=true := indexed_coverage_range 26185 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26187_6570 : (List.range' 6570 5).all (neighborCheck 26187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26187_6575 : (List.range' 6575 5).all (neighborCheck 26187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26187_6580 : (List.range' 6580 5).all (neighborCheck 26187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26187_6585 : (List.range' 6585 5).all (neighborCheck 26187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26187_6590 : (List.range' 6590 5).all (neighborCheck 26187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26187_6595 : (List.range' 6595 7).all (neighborCheck 26187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26187_6602 : (List.range' 6602 10).all (neighborCheck 26187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26187_6612 : (List.range' 6612 10).all (neighborCheck 26187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26187_6622 : (List.range' 6622 10).all (neighborCheck 26187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26187_6632 : (List.range' 6632 10).all (neighborCheck 26187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26187_6642 : (List.range' 6642 10).all (neighborCheck 26187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26187_6652 : (List.range' 6652 10).all (neighborCheck 26187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26187_6662 : (List.range' 6662 10).all (neighborCheck 26187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26187_6672 : (List.range' 6672 10).all (neighborCheck 26187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26187_6682 : (List.range' 6682 7).all (neighborCheck 26187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26187 : (List.range' 26187 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26187 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26187_6570
        (checked_append 6575 5 5 partners26187_6575 partners26187_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26187_6585 partners26187_6590)
        (checked_append 6595 7 10 partners26187_6595 partners26187_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26187_6612 partners26187_6622)
        (checked_append 6632 10 10 partners26187_6632 partners26187_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26187_6652 partners26187_6662)
        (checked_append 6672 10 7 partners26187_6672 partners26187_6682)))))

theorem coverRun26187 : (List.range' 26187 1).all checkCoverage=true :=
  cornerCoverage26187
set_option maxRecDepth 20000 in
theorem coverRun26188 : (List.range' 26188 2).all checkCoverage=true := indexed_coverage_range 26188 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar48_3 (a : Nat) (lo : 26178≤a) (hi : a<26190) : checkCoverage a=true := by
  by_cases s26184 : a<26184
  ·
    by_cases s26181 : a<26181
    ·
      by_cases s26179 : a<26179
      ·
        exact List.all_eq_true.mp coverRun26178 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26179 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26182 : a<26182
      ·
        exact List.all_eq_true.mp coverRun26181 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26182 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26187 : a<26187
    ·
      by_cases s26185 : a<26185
      ·
        exact List.all_eq_true.mp coverRun26184 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26185 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26188 : a<26188
      ·
        exact List.all_eq_true.mp coverRun26187 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26188 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
