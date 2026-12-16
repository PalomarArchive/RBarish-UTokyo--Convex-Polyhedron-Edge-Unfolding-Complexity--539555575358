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
private theorem partners1737_12714 : (List.range' 12714 5).all (neighborCheck 1737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1737_12719 : (List.range' 12719 5).all (neighborCheck 1737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1737_12724 : (List.range' 12724 5).all (neighborCheck 1737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1737_12729 : (List.range' 12729 5).all (neighborCheck 1737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1737_12734 : (List.range' 12734 5).all (neighborCheck 1737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1737_12739 : (List.range' 12739 5).all (neighborCheck 1737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1737_12744 : (List.range' 12744 6).all (neighborCheck 1737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1737_12750 : (List.range' 12750 10).all (neighborCheck 1737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1737_12760 : (List.range' 12760 10).all (neighborCheck 1737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1737_12770 : (List.range' 12770 10).all (neighborCheck 1737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1737_12780 : (List.range' 12780 10).all (neighborCheck 1737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1737_12790 : (List.range' 12790 10).all (neighborCheck 1737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1737_12800 : (List.range' 12800 10).all (neighborCheck 1737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1737_12810 : (List.range' 12810 10).all (neighborCheck 1737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1737_12820 : (List.range' 12820 7).all (neighborCheck 1737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1737 : (List.range' 1737 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1737 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners1737_12714
        (checked_append 12719 5 5 partners1737_12719 partners1737_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners1737_12729 partners1737_12734)
        (checked_append 12739 5 6 partners1737_12739 partners1737_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners1737_12750 partners1737_12760)
        (checked_append 12770 10 10 partners1737_12770 partners1737_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners1737_12790 partners1737_12800)
        (checked_append 12810 10 7 partners1737_12810 partners1737_12820)))))

theorem coverRun1737 : (List.range' 1737 1).all checkCoverage=true :=
  cornerCoverage1737
set_option maxRecDepth 20000 in
theorem coverRun1738 : (List.range' 1738 2).all checkCoverage=true := indexed_coverage_range 1738 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1740_12714 : (List.range' 12714 5).all (neighborCheck 1740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1740_12719 : (List.range' 12719 5).all (neighborCheck 1740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1740_12724 : (List.range' 12724 5).all (neighborCheck 1740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1740_12729 : (List.range' 12729 5).all (neighborCheck 1740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1740_12734 : (List.range' 12734 5).all (neighborCheck 1740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1740_12739 : (List.range' 12739 5).all (neighborCheck 1740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1740_12744 : (List.range' 12744 6).all (neighborCheck 1740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1740_12750 : (List.range' 12750 10).all (neighborCheck 1740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1740_12760 : (List.range' 12760 10).all (neighborCheck 1740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1740_12770 : (List.range' 12770 10).all (neighborCheck 1740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1740_12780 : (List.range' 12780 10).all (neighborCheck 1740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1740_12790 : (List.range' 12790 10).all (neighborCheck 1740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1740_12800 : (List.range' 12800 10).all (neighborCheck 1740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1740_12810 : (List.range' 12810 10).all (neighborCheck 1740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1740_12820 : (List.range' 12820 7).all (neighborCheck 1740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1740 : (List.range' 1740 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1740 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners1740_12714
        (checked_append 12719 5 5 partners1740_12719 partners1740_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners1740_12729 partners1740_12734)
        (checked_append 12739 5 6 partners1740_12739 partners1740_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners1740_12750 partners1740_12760)
        (checked_append 12770 10 10 partners1740_12770 partners1740_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners1740_12790 partners1740_12800)
        (checked_append 12810 10 7 partners1740_12810 partners1740_12820)))))

theorem coverRun1740 : (List.range' 1740 1).all checkCoverage=true :=
  cornerCoverage1740
set_option maxRecDepth 20000 in
theorem coverRun1741 : (List.range' 1741 2).all checkCoverage=true := indexed_coverage_range 1741 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1743_12714 : (List.range' 12714 5).all (neighborCheck 1743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1743_12719 : (List.range' 12719 5).all (neighborCheck 1743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1743_12724 : (List.range' 12724 5).all (neighborCheck 1743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1743_12729 : (List.range' 12729 5).all (neighborCheck 1743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1743_12734 : (List.range' 12734 5).all (neighborCheck 1743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1743_12739 : (List.range' 12739 5).all (neighborCheck 1743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1743_12744 : (List.range' 12744 6).all (neighborCheck 1743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1743_12750 : (List.range' 12750 10).all (neighborCheck 1743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1743_12760 : (List.range' 12760 10).all (neighborCheck 1743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1743_12770 : (List.range' 12770 10).all (neighborCheck 1743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1743_12780 : (List.range' 12780 10).all (neighborCheck 1743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1743_12790 : (List.range' 12790 10).all (neighborCheck 1743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1743_12800 : (List.range' 12800 10).all (neighborCheck 1743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1743_12810 : (List.range' 12810 10).all (neighborCheck 1743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1743_12820 : (List.range' 12820 7).all (neighborCheck 1743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1743 : (List.range' 1743 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1743 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners1743_12714
        (checked_append 12719 5 5 partners1743_12719 partners1743_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners1743_12729 partners1743_12734)
        (checked_append 12739 5 6 partners1743_12739 partners1743_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners1743_12750 partners1743_12760)
        (checked_append 12770 10 10 partners1743_12770 partners1743_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners1743_12790 partners1743_12800)
        (checked_append 12810 10 7 partners1743_12810 partners1743_12820)))))

theorem coverRun1743 : (List.range' 1743 1).all checkCoverage=true :=
  cornerCoverage1743
set_option maxRecDepth 20000 in
theorem coverRun1744 : (List.range' 1744 2).all checkCoverage=true := indexed_coverage_range 1744 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1746_12714 : (List.range' 12714 5).all (neighborCheck 1746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1746_12719 : (List.range' 12719 5).all (neighborCheck 1746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1746_12724 : (List.range' 12724 5).all (neighborCheck 1746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1746_12729 : (List.range' 12729 5).all (neighborCheck 1746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1746_12734 : (List.range' 12734 5).all (neighborCheck 1746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1746_12739 : (List.range' 12739 5).all (neighborCheck 1746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1746_12744 : (List.range' 12744 6).all (neighborCheck 1746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1746_12750 : (List.range' 12750 10).all (neighborCheck 1746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1746_12760 : (List.range' 12760 10).all (neighborCheck 1746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1746_12770 : (List.range' 12770 10).all (neighborCheck 1746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1746_12780 : (List.range' 12780 10).all (neighborCheck 1746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1746_12790 : (List.range' 12790 10).all (neighborCheck 1746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1746_12800 : (List.range' 12800 10).all (neighborCheck 1746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1746_12810 : (List.range' 12810 10).all (neighborCheck 1746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1746_12820 : (List.range' 12820 7).all (neighborCheck 1746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1746 : (List.range' 1746 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1746 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners1746_12714
        (checked_append 12719 5 5 partners1746_12719 partners1746_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners1746_12729 partners1746_12734)
        (checked_append 12739 5 6 partners1746_12739 partners1746_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners1746_12750 partners1746_12760)
        (checked_append 12770 10 10 partners1746_12770 partners1746_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners1746_12790 partners1746_12800)
        (checked_append 12810 10 7 partners1746_12810 partners1746_12820)))))

theorem coverRun1746 : (List.range' 1746 1).all checkCoverage=true :=
  cornerCoverage1746
set_option maxRecDepth 20000 in
theorem coverRun1747 : (List.range' 1747 2).all checkCoverage=true := indexed_coverage_range 1747 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar3_3 (a : Nat) (lo : 1737≤a) (hi : a<1749) : checkCoverage a=true := by
  by_cases s1743 : a<1743
  ·
    by_cases s1740 : a<1740
    ·
      by_cases s1738 : a<1738
      ·
        exact List.all_eq_true.mp coverRun1737 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1738 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1741 : a<1741
      ·
        exact List.all_eq_true.mp coverRun1740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1741 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1746 : a<1746
    ·
      by_cases s1744 : a<1744
      ·
        exact List.all_eq_true.mp coverRun1743 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1747 : a<1747
      ·
        exact List.all_eq_true.mp coverRun1746 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1747 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
