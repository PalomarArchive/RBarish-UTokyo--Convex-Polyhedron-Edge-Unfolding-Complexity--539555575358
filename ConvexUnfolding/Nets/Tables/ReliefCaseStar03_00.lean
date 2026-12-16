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
theorem coverRun1620 : (List.range' 1620 16).all checkCoverage=true := indexed_coverage_range 1620 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1636 : (List.range' 1636 16).all checkCoverage=true := indexed_coverage_range 1636 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1652 : (List.range' 1652 16).all checkCoverage=true := indexed_coverage_range 1652 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1668 : (List.range' 1668 16).all checkCoverage=true := indexed_coverage_range 1668 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1684 : (List.range' 1684 3).all checkCoverage=true := indexed_coverage_range 1684 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1687_12714 : (List.range' 12714 5).all (neighborCheck 1687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1687_12719 : (List.range' 12719 5).all (neighborCheck 1687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1687_12724 : (List.range' 12724 5).all (neighborCheck 1687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1687_12729 : (List.range' 12729 5).all (neighborCheck 1687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1687_12734 : (List.range' 12734 5).all (neighborCheck 1687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1687_12739 : (List.range' 12739 5).all (neighborCheck 1687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1687_12744 : (List.range' 12744 6).all (neighborCheck 1687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1687_12750 : (List.range' 12750 10).all (neighborCheck 1687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1687_12760 : (List.range' 12760 10).all (neighborCheck 1687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1687_12770 : (List.range' 12770 10).all (neighborCheck 1687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1687_12780 : (List.range' 12780 10).all (neighborCheck 1687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1687_12790 : (List.range' 12790 10).all (neighborCheck 1687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1687_12800 : (List.range' 12800 10).all (neighborCheck 1687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1687_12810 : (List.range' 12810 10).all (neighborCheck 1687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1687_12820 : (List.range' 12820 7).all (neighborCheck 1687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1687 : (List.range' 1687 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1687 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners1687_12714
        (checked_append 12719 5 5 partners1687_12719 partners1687_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners1687_12729 partners1687_12734)
        (checked_append 12739 5 6 partners1687_12739 partners1687_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners1687_12750 partners1687_12760)
        (checked_append 12770 10 10 partners1687_12770 partners1687_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners1687_12790 partners1687_12800)
        (checked_append 12810 10 7 partners1687_12810 partners1687_12820)))))

theorem coverRun1687 : (List.range' 1687 1).all checkCoverage=true :=
  cornerCoverage1687
set_option maxRecDepth 20000 in
theorem coverRun1688 : (List.range' 1688 3).all checkCoverage=true := indexed_coverage_range 1688 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1691_6467 : (List.range' 6467 5).all (neighborCheck 1691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1691_6472 : (List.range' 6472 5).all (neighborCheck 1691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1691_6477 : (List.range' 6477 5).all (neighborCheck 1691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1691_6482 : (List.range' 6482 5).all (neighborCheck 1691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1691_6487 : (List.range' 6487 5).all (neighborCheck 1691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1691_6492 : (List.range' 6492 5).all (neighborCheck 1691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1691_6497 : (List.range' 6497 8).all (neighborCheck 1691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1691_6505 : (List.range' 6505 10).all (neighborCheck 1691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1691_6515 : (List.range' 6515 10).all (neighborCheck 1691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1691_6525 : (List.range' 6525 10).all (neighborCheck 1691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1691_6535 : (List.range' 6535 10).all (neighborCheck 1691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1691_6545 : (List.range' 6545 10).all (neighborCheck 1691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1691_6555 : (List.range' 6555 10).all (neighborCheck 1691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1691_6565 : (List.range' 6565 5).all (neighborCheck 1691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1691 : (List.range' 1691 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1691 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1691_6467
        (checked_append 6472 5 5 partners1691_6472 partners1691_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1691_6482 partners1691_6487)
        (checked_append 6492 5 8 partners1691_6492 partners1691_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1691_6505
        (checked_append 6515 10 10 partners1691_6515 partners1691_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1691_6535 partners1691_6545)
        (checked_append 6555 10 5 partners1691_6555 partners1691_6565)))))

theorem coverRun1691 : (List.range' 1691 1).all checkCoverage=true :=
  cornerCoverage1691
set_option maxRecDepth 20000 in
theorem coverRun1692 : (List.range' 1692 16).all checkCoverage=true := indexed_coverage_range 1692 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1708 : (List.range' 1708 2).all checkCoverage=true := indexed_coverage_range 1708 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1710_12714 : (List.range' 12714 5).all (neighborCheck 1710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1710_12719 : (List.range' 12719 5).all (neighborCheck 1710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1710_12724 : (List.range' 12724 5).all (neighborCheck 1710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1710_12729 : (List.range' 12729 5).all (neighborCheck 1710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1710_12734 : (List.range' 12734 5).all (neighborCheck 1710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1710_12739 : (List.range' 12739 5).all (neighborCheck 1710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1710_12744 : (List.range' 12744 6).all (neighborCheck 1710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1710_12750 : (List.range' 12750 10).all (neighborCheck 1710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1710_12760 : (List.range' 12760 10).all (neighborCheck 1710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1710_12770 : (List.range' 12770 10).all (neighborCheck 1710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1710_12780 : (List.range' 12780 10).all (neighborCheck 1710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1710_12790 : (List.range' 12790 10).all (neighborCheck 1710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1710_12800 : (List.range' 12800 10).all (neighborCheck 1710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1710_12810 : (List.range' 12810 10).all (neighborCheck 1710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1710_12820 : (List.range' 12820 7).all (neighborCheck 1710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1710 : (List.range' 1710 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1710 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners1710_12714
        (checked_append 12719 5 5 partners1710_12719 partners1710_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners1710_12729 partners1710_12734)
        (checked_append 12739 5 6 partners1710_12739 partners1710_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners1710_12750 partners1710_12760)
        (checked_append 12770 10 10 partners1710_12770 partners1710_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners1710_12790 partners1710_12800)
        (checked_append 12810 10 7 partners1710_12810 partners1710_12820)))))

theorem coverRun1710 : (List.range' 1710 1).all checkCoverage=true :=
  cornerCoverage1710
set_option maxRecDepth 20000 in
private theorem partners1711_6467 : (List.range' 6467 5).all (neighborCheck 1711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1711_6472 : (List.range' 6472 5).all (neighborCheck 1711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1711_6477 : (List.range' 6477 5).all (neighborCheck 1711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1711_6482 : (List.range' 6482 5).all (neighborCheck 1711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1711_6487 : (List.range' 6487 5).all (neighborCheck 1711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1711_6492 : (List.range' 6492 5).all (neighborCheck 1711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1711_6497 : (List.range' 6497 8).all (neighborCheck 1711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1711_6505 : (List.range' 6505 10).all (neighborCheck 1711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1711_6515 : (List.range' 6515 10).all (neighborCheck 1711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1711_6525 : (List.range' 6525 10).all (neighborCheck 1711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1711_6535 : (List.range' 6535 10).all (neighborCheck 1711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1711_6545 : (List.range' 6545 10).all (neighborCheck 1711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1711_6555 : (List.range' 6555 10).all (neighborCheck 1711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1711_6565 : (List.range' 6565 5).all (neighborCheck 1711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1711 : (List.range' 1711 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1711 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1711_6467
        (checked_append 6472 5 5 partners1711_6472 partners1711_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1711_6482 partners1711_6487)
        (checked_append 6492 5 8 partners1711_6492 partners1711_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1711_6505
        (checked_append 6515 10 10 partners1711_6515 partners1711_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1711_6535 partners1711_6545)
        (checked_append 6555 10 5 partners1711_6555 partners1711_6565)))))

theorem coverRun1711 : (List.range' 1711 1).all checkCoverage=true :=
  cornerCoverage1711
set_option maxRecDepth 20000 in
theorem coverRun1712 : (List.range' 1712 1).all checkCoverage=true := indexed_coverage_range 1712 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar3_0 (a : Nat) (lo : 1620≤a) (hi : a<1713) : checkCoverage a=true := by
  by_cases s1688 : a<1688
  ·
    by_cases s1668 : a<1668
    ·
      by_cases s1636 : a<1636
      ·
        exact List.all_eq_true.mp coverRun1620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1652 : a<1652
        ·
          exact List.all_eq_true.mp coverRun1636 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun1652 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1684 : a<1684
      ·
        exact List.all_eq_true.mp coverRun1668 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1687 : a<1687
        ·
          exact List.all_eq_true.mp coverRun1684 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun1687 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1708 : a<1708
    ·
      by_cases s1691 : a<1691
      ·
        exact List.all_eq_true.mp coverRun1688 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1692 : a<1692
        ·
          exact List.all_eq_true.mp coverRun1691 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun1692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1711 : a<1711
      ·
        by_cases s1710 : a<1710
        ·
          exact List.all_eq_true.mp coverRun1708 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun1710 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1712 : a<1712
        ·
          exact List.all_eq_true.mp coverRun1711 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun1712 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
