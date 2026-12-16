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
private theorem partners2109_12714 : (List.range' 12714 5).all (neighborCheck 2109)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2109_12719 : (List.range' 12719 5).all (neighborCheck 2109)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2109_12724 : (List.range' 12724 5).all (neighborCheck 2109)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2109_12729 : (List.range' 12729 5).all (neighborCheck 2109)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2109_12734 : (List.range' 12734 5).all (neighborCheck 2109)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2109_12739 : (List.range' 12739 5).all (neighborCheck 2109)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2109_12744 : (List.range' 12744 6).all (neighborCheck 2109)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2109_12750 : (List.range' 12750 10).all (neighborCheck 2109)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2109_12760 : (List.range' 12760 10).all (neighborCheck 2109)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2109_12770 : (List.range' 12770 10).all (neighborCheck 2109)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2109_12780 : (List.range' 12780 10).all (neighborCheck 2109)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2109_12790 : (List.range' 12790 10).all (neighborCheck 2109)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2109_12800 : (List.range' 12800 10).all (neighborCheck 2109)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2109_12810 : (List.range' 12810 10).all (neighborCheck 2109)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2109_12820 : (List.range' 12820 7).all (neighborCheck 2109)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2109 : (List.range' 2109 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2109 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners2109_12714
        (checked_append 12719 5 5 partners2109_12719 partners2109_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners2109_12729 partners2109_12734)
        (checked_append 12739 5 6 partners2109_12739 partners2109_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners2109_12750 partners2109_12760)
        (checked_append 12770 10 10 partners2109_12770 partners2109_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners2109_12790 partners2109_12800)
        (checked_append 12810 10 7 partners2109_12810 partners2109_12820)))))

theorem coverRun2109 : (List.range' 2109 1).all checkCoverage=true :=
  cornerCoverage2109
set_option maxRecDepth 20000 in
theorem coverRun2110 : (List.range' 2110 2).all checkCoverage=true := indexed_coverage_range 2110 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners2112_12714 : (List.range' 12714 5).all (neighborCheck 2112)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2112_12719 : (List.range' 12719 5).all (neighborCheck 2112)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2112_12724 : (List.range' 12724 5).all (neighborCheck 2112)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2112_12729 : (List.range' 12729 5).all (neighborCheck 2112)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2112_12734 : (List.range' 12734 5).all (neighborCheck 2112)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2112_12739 : (List.range' 12739 5).all (neighborCheck 2112)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2112_12744 : (List.range' 12744 6).all (neighborCheck 2112)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2112_12750 : (List.range' 12750 10).all (neighborCheck 2112)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2112_12760 : (List.range' 12760 10).all (neighborCheck 2112)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2112_12770 : (List.range' 12770 10).all (neighborCheck 2112)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2112_12780 : (List.range' 12780 10).all (neighborCheck 2112)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2112_12790 : (List.range' 12790 10).all (neighborCheck 2112)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2112_12800 : (List.range' 12800 10).all (neighborCheck 2112)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2112_12810 : (List.range' 12810 10).all (neighborCheck 2112)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2112_12820 : (List.range' 12820 7).all (neighborCheck 2112)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2112 : (List.range' 2112 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2112 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners2112_12714
        (checked_append 12719 5 5 partners2112_12719 partners2112_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners2112_12729 partners2112_12734)
        (checked_append 12739 5 6 partners2112_12739 partners2112_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners2112_12750 partners2112_12760)
        (checked_append 12770 10 10 partners2112_12770 partners2112_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners2112_12790 partners2112_12800)
        (checked_append 12810 10 7 partners2112_12810 partners2112_12820)))))

theorem coverRun2112 : (List.range' 2112 1).all checkCoverage=true :=
  cornerCoverage2112
set_option maxRecDepth 20000 in
theorem coverRun2113 : (List.range' 2113 2).all checkCoverage=true := indexed_coverage_range 2113 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners2115_12714 : (List.range' 12714 5).all (neighborCheck 2115)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2115_12719 : (List.range' 12719 5).all (neighborCheck 2115)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2115_12724 : (List.range' 12724 5).all (neighborCheck 2115)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2115_12729 : (List.range' 12729 5).all (neighborCheck 2115)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2115_12734 : (List.range' 12734 5).all (neighborCheck 2115)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2115_12739 : (List.range' 12739 5).all (neighborCheck 2115)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2115_12744 : (List.range' 12744 6).all (neighborCheck 2115)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2115_12750 : (List.range' 12750 10).all (neighborCheck 2115)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2115_12760 : (List.range' 12760 10).all (neighborCheck 2115)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2115_12770 : (List.range' 12770 10).all (neighborCheck 2115)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2115_12780 : (List.range' 12780 10).all (neighborCheck 2115)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2115_12790 : (List.range' 12790 10).all (neighborCheck 2115)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2115_12800 : (List.range' 12800 10).all (neighborCheck 2115)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2115_12810 : (List.range' 12810 10).all (neighborCheck 2115)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2115_12820 : (List.range' 12820 7).all (neighborCheck 2115)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2115 : (List.range' 2115 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2115 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners2115_12714
        (checked_append 12719 5 5 partners2115_12719 partners2115_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners2115_12729 partners2115_12734)
        (checked_append 12739 5 6 partners2115_12739 partners2115_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners2115_12750 partners2115_12760)
        (checked_append 12770 10 10 partners2115_12770 partners2115_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners2115_12790 partners2115_12800)
        (checked_append 12810 10 7 partners2115_12810 partners2115_12820)))))

theorem coverRun2115 : (List.range' 2115 1).all checkCoverage=true :=
  cornerCoverage2115
set_option maxRecDepth 20000 in
theorem coverRun2116 : (List.range' 2116 2).all checkCoverage=true := indexed_coverage_range 2116 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners2118_12714 : (List.range' 12714 5).all (neighborCheck 2118)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2118_12719 : (List.range' 12719 5).all (neighborCheck 2118)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2118_12724 : (List.range' 12724 5).all (neighborCheck 2118)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2118_12729 : (List.range' 12729 5).all (neighborCheck 2118)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2118_12734 : (List.range' 12734 5).all (neighborCheck 2118)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2118_12739 : (List.range' 12739 5).all (neighborCheck 2118)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2118_12744 : (List.range' 12744 6).all (neighborCheck 2118)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2118_12750 : (List.range' 12750 10).all (neighborCheck 2118)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2118_12760 : (List.range' 12760 10).all (neighborCheck 2118)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2118_12770 : (List.range' 12770 10).all (neighborCheck 2118)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2118_12780 : (List.range' 12780 10).all (neighborCheck 2118)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2118_12790 : (List.range' 12790 10).all (neighborCheck 2118)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2118_12800 : (List.range' 12800 10).all (neighborCheck 2118)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2118_12810 : (List.range' 12810 10).all (neighborCheck 2118)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2118_12820 : (List.range' 12820 7).all (neighborCheck 2118)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2118 : (List.range' 2118 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2118 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners2118_12714
        (checked_append 12719 5 5 partners2118_12719 partners2118_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners2118_12729 partners2118_12734)
        (checked_append 12739 5 6 partners2118_12739 partners2118_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners2118_12750 partners2118_12760)
        (checked_append 12770 10 10 partners2118_12770 partners2118_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners2118_12790 partners2118_12800)
        (checked_append 12810 10 7 partners2118_12810 partners2118_12820)))))

theorem coverRun2118 : (List.range' 2118 1).all checkCoverage=true :=
  cornerCoverage2118
set_option maxRecDepth 20000 in
theorem coverRun2119 : (List.range' 2119 2).all checkCoverage=true := indexed_coverage_range 2119 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar3_9 (a : Nat) (lo : 2109≤a) (hi : a<2121) : checkCoverage a=true := by
  by_cases s2115 : a<2115
  ·
    by_cases s2112 : a<2112
    ·
      by_cases s2110 : a<2110
      ·
        exact List.all_eq_true.mp coverRun2109 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun2110 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2113 : a<2113
      ·
        exact List.all_eq_true.mp coverRun2112 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun2113 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2118 : a<2118
    ·
      by_cases s2116 : a<2116
      ·
        exact List.all_eq_true.mp coverRun2115 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun2116 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2119 : a<2119
      ·
        exact List.all_eq_true.mp coverRun2118 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun2119 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
