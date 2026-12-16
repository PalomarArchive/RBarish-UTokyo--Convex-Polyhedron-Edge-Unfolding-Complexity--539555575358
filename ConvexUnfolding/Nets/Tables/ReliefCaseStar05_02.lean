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
private theorem partners2991_12714 : (List.range' 12714 5).all (neighborCheck 2991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2991_12719 : (List.range' 12719 5).all (neighborCheck 2991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2991_12724 : (List.range' 12724 5).all (neighborCheck 2991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2991_12729 : (List.range' 12729 5).all (neighborCheck 2991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2991_12734 : (List.range' 12734 5).all (neighborCheck 2991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2991_12739 : (List.range' 12739 5).all (neighborCheck 2991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2991_12744 : (List.range' 12744 6).all (neighborCheck 2991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2991_12750 : (List.range' 12750 10).all (neighborCheck 2991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2991_12760 : (List.range' 12760 10).all (neighborCheck 2991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2991_12770 : (List.range' 12770 10).all (neighborCheck 2991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2991_12780 : (List.range' 12780 10).all (neighborCheck 2991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2991_12790 : (List.range' 12790 10).all (neighborCheck 2991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2991_12800 : (List.range' 12800 10).all (neighborCheck 2991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2991_12810 : (List.range' 12810 10).all (neighborCheck 2991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2991_12820 : (List.range' 12820 7).all (neighborCheck 2991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2991 : (List.range' 2991 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2991 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners2991_12714
        (checked_append 12719 5 5 partners2991_12719 partners2991_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners2991_12729 partners2991_12734)
        (checked_append 12739 5 6 partners2991_12739 partners2991_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners2991_12750 partners2991_12760)
        (checked_append 12770 10 10 partners2991_12770 partners2991_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners2991_12790 partners2991_12800)
        (checked_append 12810 10 7 partners2991_12810 partners2991_12820)))))

theorem coverRun2991 : (List.range' 2991 1).all checkCoverage=true :=
  cornerCoverage2991
set_option maxRecDepth 20000 in
theorem coverRun2992 : (List.range' 2992 2).all checkCoverage=true := indexed_coverage_range 2992 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners2994_12714 : (List.range' 12714 5).all (neighborCheck 2994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2994_12719 : (List.range' 12719 5).all (neighborCheck 2994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2994_12724 : (List.range' 12724 5).all (neighborCheck 2994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2994_12729 : (List.range' 12729 5).all (neighborCheck 2994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2994_12734 : (List.range' 12734 5).all (neighborCheck 2994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2994_12739 : (List.range' 12739 5).all (neighborCheck 2994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2994_12744 : (List.range' 12744 6).all (neighborCheck 2994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2994_12750 : (List.range' 12750 10).all (neighborCheck 2994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2994_12760 : (List.range' 12760 10).all (neighborCheck 2994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2994_12770 : (List.range' 12770 10).all (neighborCheck 2994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2994_12780 : (List.range' 12780 10).all (neighborCheck 2994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2994_12790 : (List.range' 12790 10).all (neighborCheck 2994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2994_12800 : (List.range' 12800 10).all (neighborCheck 2994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2994_12810 : (List.range' 12810 10).all (neighborCheck 2994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2994_12820 : (List.range' 12820 7).all (neighborCheck 2994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2994 : (List.range' 2994 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2994 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners2994_12714
        (checked_append 12719 5 5 partners2994_12719 partners2994_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners2994_12729 partners2994_12734)
        (checked_append 12739 5 6 partners2994_12739 partners2994_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners2994_12750 partners2994_12760)
        (checked_append 12770 10 10 partners2994_12770 partners2994_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners2994_12790 partners2994_12800)
        (checked_append 12810 10 7 partners2994_12810 partners2994_12820)))))

theorem coverRun2994 : (List.range' 2994 1).all checkCoverage=true :=
  cornerCoverage2994
set_option maxRecDepth 20000 in
theorem coverRun2995 : (List.range' 2995 2).all checkCoverage=true := indexed_coverage_range 2995 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners2997_12714 : (List.range' 12714 5).all (neighborCheck 2997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2997_12719 : (List.range' 12719 5).all (neighborCheck 2997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2997_12724 : (List.range' 12724 5).all (neighborCheck 2997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2997_12729 : (List.range' 12729 5).all (neighborCheck 2997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2997_12734 : (List.range' 12734 5).all (neighborCheck 2997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2997_12739 : (List.range' 12739 5).all (neighborCheck 2997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2997_12744 : (List.range' 12744 6).all (neighborCheck 2997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2997_12750 : (List.range' 12750 10).all (neighborCheck 2997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2997_12760 : (List.range' 12760 10).all (neighborCheck 2997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2997_12770 : (List.range' 12770 10).all (neighborCheck 2997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2997_12780 : (List.range' 12780 10).all (neighborCheck 2997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2997_12790 : (List.range' 12790 10).all (neighborCheck 2997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2997_12800 : (List.range' 12800 10).all (neighborCheck 2997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2997_12810 : (List.range' 12810 10).all (neighborCheck 2997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2997_12820 : (List.range' 12820 7).all (neighborCheck 2997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2997 : (List.range' 2997 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2997 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners2997_12714
        (checked_append 12719 5 5 partners2997_12719 partners2997_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners2997_12729 partners2997_12734)
        (checked_append 12739 5 6 partners2997_12739 partners2997_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners2997_12750 partners2997_12760)
        (checked_append 12770 10 10 partners2997_12770 partners2997_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners2997_12790 partners2997_12800)
        (checked_append 12810 10 7 partners2997_12810 partners2997_12820)))))

theorem coverRun2997 : (List.range' 2997 1).all checkCoverage=true :=
  cornerCoverage2997
set_option maxRecDepth 20000 in
theorem coverRun2998 : (List.range' 2998 2).all checkCoverage=true := indexed_coverage_range 2998 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners3000_12714 : (List.range' 12714 5).all (neighborCheck 3000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3000_12719 : (List.range' 12719 5).all (neighborCheck 3000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3000_12724 : (List.range' 12724 5).all (neighborCheck 3000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3000_12729 : (List.range' 12729 5).all (neighborCheck 3000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3000_12734 : (List.range' 12734 5).all (neighborCheck 3000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3000_12739 : (List.range' 12739 5).all (neighborCheck 3000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3000_12744 : (List.range' 12744 6).all (neighborCheck 3000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3000_12750 : (List.range' 12750 10).all (neighborCheck 3000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3000_12760 : (List.range' 12760 10).all (neighborCheck 3000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3000_12770 : (List.range' 12770 10).all (neighborCheck 3000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3000_12780 : (List.range' 12780 10).all (neighborCheck 3000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3000_12790 : (List.range' 12790 10).all (neighborCheck 3000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3000_12800 : (List.range' 12800 10).all (neighborCheck 3000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3000_12810 : (List.range' 12810 10).all (neighborCheck 3000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3000_12820 : (List.range' 12820 7).all (neighborCheck 3000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage3000 : (List.range' 3000 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 3000 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners3000_12714
        (checked_append 12719 5 5 partners3000_12719 partners3000_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners3000_12729 partners3000_12734)
        (checked_append 12739 5 6 partners3000_12739 partners3000_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners3000_12750 partners3000_12760)
        (checked_append 12770 10 10 partners3000_12770 partners3000_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners3000_12790 partners3000_12800)
        (checked_append 12810 10 7 partners3000_12810 partners3000_12820)))))

theorem coverRun3000 : (List.range' 3000 1).all checkCoverage=true :=
  cornerCoverage3000
set_option maxRecDepth 20000 in
theorem coverRun3001 : (List.range' 3001 2).all checkCoverage=true := indexed_coverage_range 3001 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar5_2 (a : Nat) (lo : 2991≤a) (hi : a<3003) : checkCoverage a=true := by
  by_cases s2997 : a<2997
  ·
    by_cases s2994 : a<2994
    ·
      by_cases s2992 : a<2992
      ·
        exact List.all_eq_true.mp coverRun2991 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun2992 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2995 : a<2995
      ·
        exact List.all_eq_true.mp coverRun2994 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun2995 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3000 : a<3000
    ·
      by_cases s2998 : a<2998
      ·
        exact List.all_eq_true.mp coverRun2997 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun2998 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3001 : a<3001
      ·
        exact List.all_eq_true.mp coverRun3000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun3001 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
