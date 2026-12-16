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
private theorem partners26166_6570 : (List.range' 6570 5).all (neighborCheck 26166)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26166_6575 : (List.range' 6575 5).all (neighborCheck 26166)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26166_6580 : (List.range' 6580 5).all (neighborCheck 26166)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26166_6585 : (List.range' 6585 5).all (neighborCheck 26166)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26166_6590 : (List.range' 6590 5).all (neighborCheck 26166)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26166_6595 : (List.range' 6595 7).all (neighborCheck 26166)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26166_6602 : (List.range' 6602 10).all (neighborCheck 26166)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26166_6612 : (List.range' 6612 10).all (neighborCheck 26166)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26166_6622 : (List.range' 6622 10).all (neighborCheck 26166)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26166_6632 : (List.range' 6632 10).all (neighborCheck 26166)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26166_6642 : (List.range' 6642 10).all (neighborCheck 26166)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26166_6652 : (List.range' 6652 10).all (neighborCheck 26166)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26166_6662 : (List.range' 6662 10).all (neighborCheck 26166)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26166_6672 : (List.range' 6672 10).all (neighborCheck 26166)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26166_6682 : (List.range' 6682 7).all (neighborCheck 26166)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26166 : (List.range' 26166 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26166 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26166_6570
        (checked_append 6575 5 5 partners26166_6575 partners26166_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26166_6585 partners26166_6590)
        (checked_append 6595 7 10 partners26166_6595 partners26166_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26166_6612 partners26166_6622)
        (checked_append 6632 10 10 partners26166_6632 partners26166_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26166_6652 partners26166_6662)
        (checked_append 6672 10 7 partners26166_6672 partners26166_6682)))))

theorem coverRun26166 : (List.range' 26166 1).all checkCoverage=true :=
  cornerCoverage26166
set_option maxRecDepth 20000 in
theorem coverRun26167 : (List.range' 26167 2).all checkCoverage=true := indexed_coverage_range 26167 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26169_6570 : (List.range' 6570 5).all (neighborCheck 26169)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26169_6575 : (List.range' 6575 5).all (neighborCheck 26169)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26169_6580 : (List.range' 6580 5).all (neighborCheck 26169)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26169_6585 : (List.range' 6585 5).all (neighborCheck 26169)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26169_6590 : (List.range' 6590 5).all (neighborCheck 26169)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26169_6595 : (List.range' 6595 7).all (neighborCheck 26169)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26169_6602 : (List.range' 6602 10).all (neighborCheck 26169)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26169_6612 : (List.range' 6612 10).all (neighborCheck 26169)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26169_6622 : (List.range' 6622 10).all (neighborCheck 26169)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26169_6632 : (List.range' 6632 10).all (neighborCheck 26169)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26169_6642 : (List.range' 6642 10).all (neighborCheck 26169)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26169_6652 : (List.range' 6652 10).all (neighborCheck 26169)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26169_6662 : (List.range' 6662 10).all (neighborCheck 26169)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26169_6672 : (List.range' 6672 10).all (neighborCheck 26169)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26169_6682 : (List.range' 6682 7).all (neighborCheck 26169)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26169 : (List.range' 26169 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26169 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26169_6570
        (checked_append 6575 5 5 partners26169_6575 partners26169_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26169_6585 partners26169_6590)
        (checked_append 6595 7 10 partners26169_6595 partners26169_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26169_6612 partners26169_6622)
        (checked_append 6632 10 10 partners26169_6632 partners26169_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26169_6652 partners26169_6662)
        (checked_append 6672 10 7 partners26169_6672 partners26169_6682)))))

theorem coverRun26169 : (List.range' 26169 1).all checkCoverage=true :=
  cornerCoverage26169
set_option maxRecDepth 20000 in
theorem coverRun26170 : (List.range' 26170 2).all checkCoverage=true := indexed_coverage_range 26170 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26172_6570 : (List.range' 6570 5).all (neighborCheck 26172)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26172_6575 : (List.range' 6575 5).all (neighborCheck 26172)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26172_6580 : (List.range' 6580 5).all (neighborCheck 26172)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26172_6585 : (List.range' 6585 5).all (neighborCheck 26172)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26172_6590 : (List.range' 6590 5).all (neighborCheck 26172)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26172_6595 : (List.range' 6595 7).all (neighborCheck 26172)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26172_6602 : (List.range' 6602 10).all (neighborCheck 26172)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26172_6612 : (List.range' 6612 10).all (neighborCheck 26172)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26172_6622 : (List.range' 6622 10).all (neighborCheck 26172)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26172_6632 : (List.range' 6632 10).all (neighborCheck 26172)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26172_6642 : (List.range' 6642 10).all (neighborCheck 26172)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26172_6652 : (List.range' 6652 10).all (neighborCheck 26172)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26172_6662 : (List.range' 6662 10).all (neighborCheck 26172)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26172_6672 : (List.range' 6672 10).all (neighborCheck 26172)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26172_6682 : (List.range' 6682 7).all (neighborCheck 26172)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26172 : (List.range' 26172 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26172 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26172_6570
        (checked_append 6575 5 5 partners26172_6575 partners26172_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26172_6585 partners26172_6590)
        (checked_append 6595 7 10 partners26172_6595 partners26172_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26172_6612 partners26172_6622)
        (checked_append 6632 10 10 partners26172_6632 partners26172_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26172_6652 partners26172_6662)
        (checked_append 6672 10 7 partners26172_6672 partners26172_6682)))))

theorem coverRun26172 : (List.range' 26172 1).all checkCoverage=true :=
  cornerCoverage26172
set_option maxRecDepth 20000 in
theorem coverRun26173 : (List.range' 26173 2).all checkCoverage=true := indexed_coverage_range 26173 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26175_6570 : (List.range' 6570 5).all (neighborCheck 26175)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26175_6575 : (List.range' 6575 5).all (neighborCheck 26175)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26175_6580 : (List.range' 6580 5).all (neighborCheck 26175)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26175_6585 : (List.range' 6585 5).all (neighborCheck 26175)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26175_6590 : (List.range' 6590 5).all (neighborCheck 26175)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26175_6595 : (List.range' 6595 7).all (neighborCheck 26175)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26175_6602 : (List.range' 6602 10).all (neighborCheck 26175)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26175_6612 : (List.range' 6612 10).all (neighborCheck 26175)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26175_6622 : (List.range' 6622 10).all (neighborCheck 26175)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26175_6632 : (List.range' 6632 10).all (neighborCheck 26175)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26175_6642 : (List.range' 6642 10).all (neighborCheck 26175)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26175_6652 : (List.range' 6652 10).all (neighborCheck 26175)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26175_6662 : (List.range' 6662 10).all (neighborCheck 26175)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26175_6672 : (List.range' 6672 10).all (neighborCheck 26175)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26175_6682 : (List.range' 6682 7).all (neighborCheck 26175)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26175 : (List.range' 26175 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26175 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26175_6570
        (checked_append 6575 5 5 partners26175_6575 partners26175_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26175_6585 partners26175_6590)
        (checked_append 6595 7 10 partners26175_6595 partners26175_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26175_6612 partners26175_6622)
        (checked_append 6632 10 10 partners26175_6632 partners26175_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26175_6652 partners26175_6662)
        (checked_append 6672 10 7 partners26175_6672 partners26175_6682)))))

theorem coverRun26175 : (List.range' 26175 1).all checkCoverage=true :=
  cornerCoverage26175
set_option maxRecDepth 20000 in
theorem coverRun26176 : (List.range' 26176 2).all checkCoverage=true := indexed_coverage_range 26176 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar48_2 (a : Nat) (lo : 26166≤a) (hi : a<26178) : checkCoverage a=true := by
  by_cases s26172 : a<26172
  ·
    by_cases s26169 : a<26169
    ·
      by_cases s26167 : a<26167
      ·
        exact List.all_eq_true.mp coverRun26166 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26167 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26170 : a<26170
      ·
        exact List.all_eq_true.mp coverRun26169 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26170 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26175 : a<26175
    ·
      by_cases s26173 : a<26173
      ·
        exact List.all_eq_true.mp coverRun26172 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26173 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26176 : a<26176
      ·
        exact List.all_eq_true.mp coverRun26175 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26176 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
