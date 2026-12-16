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
private theorem partners1713_12714 : (List.range' 12714 5).all (neighborCheck 1713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1713_12719 : (List.range' 12719 5).all (neighborCheck 1713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1713_12724 : (List.range' 12724 5).all (neighborCheck 1713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1713_12729 : (List.range' 12729 5).all (neighborCheck 1713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1713_12734 : (List.range' 12734 5).all (neighborCheck 1713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1713_12739 : (List.range' 12739 5).all (neighborCheck 1713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1713_12744 : (List.range' 12744 6).all (neighborCheck 1713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1713_12750 : (List.range' 12750 10).all (neighborCheck 1713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1713_12760 : (List.range' 12760 10).all (neighborCheck 1713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1713_12770 : (List.range' 12770 10).all (neighborCheck 1713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1713_12780 : (List.range' 12780 10).all (neighborCheck 1713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1713_12790 : (List.range' 12790 10).all (neighborCheck 1713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1713_12800 : (List.range' 12800 10).all (neighborCheck 1713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1713_12810 : (List.range' 12810 10).all (neighborCheck 1713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1713_12820 : (List.range' 12820 7).all (neighborCheck 1713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1713 : (List.range' 1713 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1713 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners1713_12714
        (checked_append 12719 5 5 partners1713_12719 partners1713_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners1713_12729 partners1713_12734)
        (checked_append 12739 5 6 partners1713_12739 partners1713_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners1713_12750 partners1713_12760)
        (checked_append 12770 10 10 partners1713_12770 partners1713_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners1713_12790 partners1713_12800)
        (checked_append 12810 10 7 partners1713_12810 partners1713_12820)))))

theorem coverRun1713 : (List.range' 1713 1).all checkCoverage=true :=
  cornerCoverage1713
set_option maxRecDepth 20000 in
theorem coverRun1714 : (List.range' 1714 2).all checkCoverage=true := indexed_coverage_range 1714 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1716_12714 : (List.range' 12714 5).all (neighborCheck 1716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1716_12719 : (List.range' 12719 5).all (neighborCheck 1716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1716_12724 : (List.range' 12724 5).all (neighborCheck 1716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1716_12729 : (List.range' 12729 5).all (neighborCheck 1716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1716_12734 : (List.range' 12734 5).all (neighborCheck 1716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1716_12739 : (List.range' 12739 5).all (neighborCheck 1716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1716_12744 : (List.range' 12744 6).all (neighborCheck 1716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1716_12750 : (List.range' 12750 10).all (neighborCheck 1716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1716_12760 : (List.range' 12760 10).all (neighborCheck 1716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1716_12770 : (List.range' 12770 10).all (neighborCheck 1716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1716_12780 : (List.range' 12780 10).all (neighborCheck 1716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1716_12790 : (List.range' 12790 10).all (neighborCheck 1716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1716_12800 : (List.range' 12800 10).all (neighborCheck 1716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1716_12810 : (List.range' 12810 10).all (neighborCheck 1716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1716_12820 : (List.range' 12820 7).all (neighborCheck 1716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1716 : (List.range' 1716 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1716 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners1716_12714
        (checked_append 12719 5 5 partners1716_12719 partners1716_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners1716_12729 partners1716_12734)
        (checked_append 12739 5 6 partners1716_12739 partners1716_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners1716_12750 partners1716_12760)
        (checked_append 12770 10 10 partners1716_12770 partners1716_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners1716_12790 partners1716_12800)
        (checked_append 12810 10 7 partners1716_12810 partners1716_12820)))))

theorem coverRun1716 : (List.range' 1716 1).all checkCoverage=true :=
  cornerCoverage1716
set_option maxRecDepth 20000 in
theorem coverRun1717 : (List.range' 1717 2).all checkCoverage=true := indexed_coverage_range 1717 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1719_12714 : (List.range' 12714 5).all (neighborCheck 1719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1719_12719 : (List.range' 12719 5).all (neighborCheck 1719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1719_12724 : (List.range' 12724 5).all (neighborCheck 1719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1719_12729 : (List.range' 12729 5).all (neighborCheck 1719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1719_12734 : (List.range' 12734 5).all (neighborCheck 1719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1719_12739 : (List.range' 12739 5).all (neighborCheck 1719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1719_12744 : (List.range' 12744 6).all (neighborCheck 1719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1719_12750 : (List.range' 12750 10).all (neighborCheck 1719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1719_12760 : (List.range' 12760 10).all (neighborCheck 1719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1719_12770 : (List.range' 12770 10).all (neighborCheck 1719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1719_12780 : (List.range' 12780 10).all (neighborCheck 1719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1719_12790 : (List.range' 12790 10).all (neighborCheck 1719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1719_12800 : (List.range' 12800 10).all (neighborCheck 1719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1719_12810 : (List.range' 12810 10).all (neighborCheck 1719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1719_12820 : (List.range' 12820 7).all (neighborCheck 1719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1719 : (List.range' 1719 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1719 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners1719_12714
        (checked_append 12719 5 5 partners1719_12719 partners1719_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners1719_12729 partners1719_12734)
        (checked_append 12739 5 6 partners1719_12739 partners1719_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners1719_12750 partners1719_12760)
        (checked_append 12770 10 10 partners1719_12770 partners1719_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners1719_12790 partners1719_12800)
        (checked_append 12810 10 7 partners1719_12810 partners1719_12820)))))

theorem coverRun1719 : (List.range' 1719 1).all checkCoverage=true :=
  cornerCoverage1719
set_option maxRecDepth 20000 in
theorem coverRun1720 : (List.range' 1720 2).all checkCoverage=true := indexed_coverage_range 1720 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1722_12714 : (List.range' 12714 5).all (neighborCheck 1722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1722_12719 : (List.range' 12719 5).all (neighborCheck 1722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1722_12724 : (List.range' 12724 5).all (neighborCheck 1722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1722_12729 : (List.range' 12729 5).all (neighborCheck 1722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1722_12734 : (List.range' 12734 5).all (neighborCheck 1722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1722_12739 : (List.range' 12739 5).all (neighborCheck 1722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1722_12744 : (List.range' 12744 6).all (neighborCheck 1722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1722_12750 : (List.range' 12750 10).all (neighborCheck 1722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1722_12760 : (List.range' 12760 10).all (neighborCheck 1722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1722_12770 : (List.range' 12770 10).all (neighborCheck 1722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1722_12780 : (List.range' 12780 10).all (neighborCheck 1722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1722_12790 : (List.range' 12790 10).all (neighborCheck 1722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1722_12800 : (List.range' 12800 10).all (neighborCheck 1722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1722_12810 : (List.range' 12810 10).all (neighborCheck 1722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1722_12820 : (List.range' 12820 7).all (neighborCheck 1722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1722 : (List.range' 1722 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1722 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners1722_12714
        (checked_append 12719 5 5 partners1722_12719 partners1722_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners1722_12729 partners1722_12734)
        (checked_append 12739 5 6 partners1722_12739 partners1722_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners1722_12750 partners1722_12760)
        (checked_append 12770 10 10 partners1722_12770 partners1722_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners1722_12790 partners1722_12800)
        (checked_append 12810 10 7 partners1722_12810 partners1722_12820)))))

theorem coverRun1722 : (List.range' 1722 1).all checkCoverage=true :=
  cornerCoverage1722
set_option maxRecDepth 20000 in
theorem coverRun1723 : (List.range' 1723 2).all checkCoverage=true := indexed_coverage_range 1723 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar3_1 (a : Nat) (lo : 1713≤a) (hi : a<1725) : checkCoverage a=true := by
  by_cases s1719 : a<1719
  ·
    by_cases s1716 : a<1716
    ·
      by_cases s1714 : a<1714
      ·
        exact List.all_eq_true.mp coverRun1713 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1714 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1717 : a<1717
      ·
        exact List.all_eq_true.mp coverRun1716 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1717 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1722 : a<1722
    ·
      by_cases s1720 : a<1720
      ·
        exact List.all_eq_true.mp coverRun1719 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1723 : a<1723
      ·
        exact List.all_eq_true.mp coverRun1722 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1723 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
