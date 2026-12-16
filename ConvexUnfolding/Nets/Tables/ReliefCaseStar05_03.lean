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
private theorem partners3003_12714 : (List.range' 12714 5).all (neighborCheck 3003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3003_12719 : (List.range' 12719 5).all (neighborCheck 3003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3003_12724 : (List.range' 12724 5).all (neighborCheck 3003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3003_12729 : (List.range' 12729 5).all (neighborCheck 3003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3003_12734 : (List.range' 12734 5).all (neighborCheck 3003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3003_12739 : (List.range' 12739 5).all (neighborCheck 3003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3003_12744 : (List.range' 12744 6).all (neighborCheck 3003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3003_12750 : (List.range' 12750 10).all (neighborCheck 3003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3003_12760 : (List.range' 12760 10).all (neighborCheck 3003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3003_12770 : (List.range' 12770 10).all (neighborCheck 3003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3003_12780 : (List.range' 12780 10).all (neighborCheck 3003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3003_12790 : (List.range' 12790 10).all (neighborCheck 3003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3003_12800 : (List.range' 12800 10).all (neighborCheck 3003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3003_12810 : (List.range' 12810 10).all (neighborCheck 3003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3003_12820 : (List.range' 12820 7).all (neighborCheck 3003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage3003 : (List.range' 3003 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 3003 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners3003_12714
        (checked_append 12719 5 5 partners3003_12719 partners3003_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners3003_12729 partners3003_12734)
        (checked_append 12739 5 6 partners3003_12739 partners3003_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners3003_12750 partners3003_12760)
        (checked_append 12770 10 10 partners3003_12770 partners3003_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners3003_12790 partners3003_12800)
        (checked_append 12810 10 7 partners3003_12810 partners3003_12820)))))

theorem coverRun3003 : (List.range' 3003 1).all checkCoverage=true :=
  cornerCoverage3003
set_option maxRecDepth 20000 in
theorem coverRun3004 : (List.range' 3004 2).all checkCoverage=true := indexed_coverage_range 3004 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners3006_12714 : (List.range' 12714 5).all (neighborCheck 3006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3006_12719 : (List.range' 12719 5).all (neighborCheck 3006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3006_12724 : (List.range' 12724 5).all (neighborCheck 3006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3006_12729 : (List.range' 12729 5).all (neighborCheck 3006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3006_12734 : (List.range' 12734 5).all (neighborCheck 3006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3006_12739 : (List.range' 12739 5).all (neighborCheck 3006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3006_12744 : (List.range' 12744 6).all (neighborCheck 3006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3006_12750 : (List.range' 12750 10).all (neighborCheck 3006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3006_12760 : (List.range' 12760 10).all (neighborCheck 3006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3006_12770 : (List.range' 12770 10).all (neighborCheck 3006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3006_12780 : (List.range' 12780 10).all (neighborCheck 3006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3006_12790 : (List.range' 12790 10).all (neighborCheck 3006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3006_12800 : (List.range' 12800 10).all (neighborCheck 3006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3006_12810 : (List.range' 12810 10).all (neighborCheck 3006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3006_12820 : (List.range' 12820 7).all (neighborCheck 3006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage3006 : (List.range' 3006 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 3006 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners3006_12714
        (checked_append 12719 5 5 partners3006_12719 partners3006_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners3006_12729 partners3006_12734)
        (checked_append 12739 5 6 partners3006_12739 partners3006_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners3006_12750 partners3006_12760)
        (checked_append 12770 10 10 partners3006_12770 partners3006_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners3006_12790 partners3006_12800)
        (checked_append 12810 10 7 partners3006_12810 partners3006_12820)))))

theorem coverRun3006 : (List.range' 3006 1).all checkCoverage=true :=
  cornerCoverage3006
set_option maxRecDepth 20000 in
theorem coverRun3007 : (List.range' 3007 2).all checkCoverage=true := indexed_coverage_range 3007 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners3009_12714 : (List.range' 12714 5).all (neighborCheck 3009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3009_12719 : (List.range' 12719 5).all (neighborCheck 3009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3009_12724 : (List.range' 12724 5).all (neighborCheck 3009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3009_12729 : (List.range' 12729 5).all (neighborCheck 3009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3009_12734 : (List.range' 12734 5).all (neighborCheck 3009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3009_12739 : (List.range' 12739 5).all (neighborCheck 3009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3009_12744 : (List.range' 12744 6).all (neighborCheck 3009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3009_12750 : (List.range' 12750 10).all (neighborCheck 3009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3009_12760 : (List.range' 12760 10).all (neighborCheck 3009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3009_12770 : (List.range' 12770 10).all (neighborCheck 3009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3009_12780 : (List.range' 12780 10).all (neighborCheck 3009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3009_12790 : (List.range' 12790 10).all (neighborCheck 3009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3009_12800 : (List.range' 12800 10).all (neighborCheck 3009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3009_12810 : (List.range' 12810 10).all (neighborCheck 3009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3009_12820 : (List.range' 12820 7).all (neighborCheck 3009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage3009 : (List.range' 3009 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 3009 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners3009_12714
        (checked_append 12719 5 5 partners3009_12719 partners3009_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners3009_12729 partners3009_12734)
        (checked_append 12739 5 6 partners3009_12739 partners3009_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners3009_12750 partners3009_12760)
        (checked_append 12770 10 10 partners3009_12770 partners3009_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners3009_12790 partners3009_12800)
        (checked_append 12810 10 7 partners3009_12810 partners3009_12820)))))

theorem coverRun3009 : (List.range' 3009 1).all checkCoverage=true :=
  cornerCoverage3009
set_option maxRecDepth 20000 in
theorem coverRun3010 : (List.range' 3010 2).all checkCoverage=true := indexed_coverage_range 3010 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners3012_12714 : (List.range' 12714 5).all (neighborCheck 3012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3012_12719 : (List.range' 12719 5).all (neighborCheck 3012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3012_12724 : (List.range' 12724 5).all (neighborCheck 3012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3012_12729 : (List.range' 12729 5).all (neighborCheck 3012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3012_12734 : (List.range' 12734 5).all (neighborCheck 3012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3012_12739 : (List.range' 12739 5).all (neighborCheck 3012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3012_12744 : (List.range' 12744 6).all (neighborCheck 3012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3012_12750 : (List.range' 12750 10).all (neighborCheck 3012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3012_12760 : (List.range' 12760 10).all (neighborCheck 3012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3012_12770 : (List.range' 12770 10).all (neighborCheck 3012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3012_12780 : (List.range' 12780 10).all (neighborCheck 3012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3012_12790 : (List.range' 12790 10).all (neighborCheck 3012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3012_12800 : (List.range' 12800 10).all (neighborCheck 3012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3012_12810 : (List.range' 12810 10).all (neighborCheck 3012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3012_12820 : (List.range' 12820 7).all (neighborCheck 3012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage3012 : (List.range' 3012 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 3012 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners3012_12714
        (checked_append 12719 5 5 partners3012_12719 partners3012_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners3012_12729 partners3012_12734)
        (checked_append 12739 5 6 partners3012_12739 partners3012_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners3012_12750 partners3012_12760)
        (checked_append 12770 10 10 partners3012_12770 partners3012_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners3012_12790 partners3012_12800)
        (checked_append 12810 10 7 partners3012_12810 partners3012_12820)))))

theorem coverRun3012 : (List.range' 3012 1).all checkCoverage=true :=
  cornerCoverage3012
set_option maxRecDepth 20000 in
theorem coverRun3013 : (List.range' 3013 2).all checkCoverage=true := indexed_coverage_range 3013 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar5_3 (a : Nat) (lo : 3003≤a) (hi : a<3015) : checkCoverage a=true := by
  by_cases s3009 : a<3009
  ·
    by_cases s3006 : a<3006
    ·
      by_cases s3004 : a<3004
      ·
        exact List.all_eq_true.mp coverRun3003 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun3004 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3007 : a<3007
      ·
        exact List.all_eq_true.mp coverRun3006 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun3007 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3012 : a<3012
    ·
      by_cases s3010 : a<3010
      ·
        exact List.all_eq_true.mp coverRun3009 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun3010 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3013 : a<3013
      ·
        exact List.all_eq_true.mp coverRun3012 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun3013 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
