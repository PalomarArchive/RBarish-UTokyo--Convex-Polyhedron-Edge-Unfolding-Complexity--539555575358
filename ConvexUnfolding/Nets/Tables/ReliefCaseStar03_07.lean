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
private theorem partners1785_6467 : (List.range' 6467 5).all (neighborCheck 1785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1785_6472 : (List.range' 6472 5).all (neighborCheck 1785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1785_6477 : (List.range' 6477 5).all (neighborCheck 1785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1785_6482 : (List.range' 6482 5).all (neighborCheck 1785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1785_6487 : (List.range' 6487 5).all (neighborCheck 1785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1785_6492 : (List.range' 6492 5).all (neighborCheck 1785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1785_6497 : (List.range' 6497 8).all (neighborCheck 1785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1785_6505 : (List.range' 6505 10).all (neighborCheck 1785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1785_6515 : (List.range' 6515 10).all (neighborCheck 1785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1785_6525 : (List.range' 6525 10).all (neighborCheck 1785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1785_6535 : (List.range' 6535 10).all (neighborCheck 1785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1785_6545 : (List.range' 6545 10).all (neighborCheck 1785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1785_6555 : (List.range' 6555 10).all (neighborCheck 1785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1785_6565 : (List.range' 6565 5).all (neighborCheck 1785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1785 : (List.range' 1785 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1785 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1785_6467
        (checked_append 6472 5 5 partners1785_6472 partners1785_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1785_6482 partners1785_6487)
        (checked_append 6492 5 8 partners1785_6492 partners1785_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1785_6505
        (checked_append 6515 10 10 partners1785_6515 partners1785_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1785_6535 partners1785_6545)
        (checked_append 6555 10 5 partners1785_6555 partners1785_6565)))))

theorem coverRun1785 : (List.range' 1785 1).all checkCoverage=true :=
  cornerCoverage1785
set_option maxRecDepth 20000 in
theorem coverRun1786 : (List.range' 1786 2).all checkCoverage=true := indexed_coverage_range 1786 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1788_6467 : (List.range' 6467 5).all (neighborCheck 1788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1788_6472 : (List.range' 6472 5).all (neighborCheck 1788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1788_6477 : (List.range' 6477 5).all (neighborCheck 1788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1788_6482 : (List.range' 6482 5).all (neighborCheck 1788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1788_6487 : (List.range' 6487 5).all (neighborCheck 1788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1788_6492 : (List.range' 6492 5).all (neighborCheck 1788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1788_6497 : (List.range' 6497 8).all (neighborCheck 1788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1788_6505 : (List.range' 6505 10).all (neighborCheck 1788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1788_6515 : (List.range' 6515 10).all (neighborCheck 1788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1788_6525 : (List.range' 6525 10).all (neighborCheck 1788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1788_6535 : (List.range' 6535 10).all (neighborCheck 1788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1788_6545 : (List.range' 6545 10).all (neighborCheck 1788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1788_6555 : (List.range' 6555 10).all (neighborCheck 1788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1788_6565 : (List.range' 6565 5).all (neighborCheck 1788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1788 : (List.range' 1788 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1788 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1788_6467
        (checked_append 6472 5 5 partners1788_6472 partners1788_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1788_6482 partners1788_6487)
        (checked_append 6492 5 8 partners1788_6492 partners1788_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1788_6505
        (checked_append 6515 10 10 partners1788_6515 partners1788_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1788_6535 partners1788_6545)
        (checked_append 6555 10 5 partners1788_6555 partners1788_6565)))))

theorem coverRun1788 : (List.range' 1788 1).all checkCoverage=true :=
  cornerCoverage1788
set_option maxRecDepth 20000 in
theorem coverRun1789 : (List.range' 1789 2).all checkCoverage=true := indexed_coverage_range 1789 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1791_6467 : (List.range' 6467 5).all (neighborCheck 1791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1791_6472 : (List.range' 6472 5).all (neighborCheck 1791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1791_6477 : (List.range' 6477 5).all (neighborCheck 1791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1791_6482 : (List.range' 6482 5).all (neighborCheck 1791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1791_6487 : (List.range' 6487 5).all (neighborCheck 1791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1791_6492 : (List.range' 6492 5).all (neighborCheck 1791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1791_6497 : (List.range' 6497 8).all (neighborCheck 1791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1791_6505 : (List.range' 6505 10).all (neighborCheck 1791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1791_6515 : (List.range' 6515 10).all (neighborCheck 1791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1791_6525 : (List.range' 6525 10).all (neighborCheck 1791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1791_6535 : (List.range' 6535 10).all (neighborCheck 1791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1791_6545 : (List.range' 6545 10).all (neighborCheck 1791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1791_6555 : (List.range' 6555 10).all (neighborCheck 1791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1791_6565 : (List.range' 6565 5).all (neighborCheck 1791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1791 : (List.range' 1791 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1791 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1791_6467
        (checked_append 6472 5 5 partners1791_6472 partners1791_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1791_6482 partners1791_6487)
        (checked_append 6492 5 8 partners1791_6492 partners1791_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1791_6505
        (checked_append 6515 10 10 partners1791_6515 partners1791_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1791_6535 partners1791_6545)
        (checked_append 6555 10 5 partners1791_6555 partners1791_6565)))))

theorem coverRun1791 : (List.range' 1791 1).all checkCoverage=true :=
  cornerCoverage1791
set_option maxRecDepth 20000 in
theorem coverRun1792 : (List.range' 1792 16).all checkCoverage=true := indexed_coverage_range 1792 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1808 : (List.range' 1808 16).all checkCoverage=true := indexed_coverage_range 1808 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1824 : (List.range' 1824 16).all checkCoverage=true := indexed_coverage_range 1824 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1840 : (List.range' 1840 16).all checkCoverage=true := indexed_coverage_range 1840 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1856 : (List.range' 1856 16).all checkCoverage=true := indexed_coverage_range 1856 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1872 : (List.range' 1872 16).all checkCoverage=true := indexed_coverage_range 1872 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1888 : (List.range' 1888 16).all checkCoverage=true := indexed_coverage_range 1888 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1904 : (List.range' 1904 16).all checkCoverage=true := indexed_coverage_range 1904 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1920 : (List.range' 1920 16).all checkCoverage=true := indexed_coverage_range 1920 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1936 : (List.range' 1936 16).all checkCoverage=true := indexed_coverage_range 1936 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1952 : (List.range' 1952 13).all checkCoverage=true := indexed_coverage_range 1952 13 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar3_7 (a : Nat) (lo : 1785≤a) (hi : a<1965) : checkCoverage a=true := by
  by_cases s1840 : a<1840
  ·
    by_cases s1791 : a<1791
    ·
      by_cases s1788 : a<1788
      ·
        by_cases s1786 : a<1786
        ·
          exact List.all_eq_true.mp coverRun1785 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun1786 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1789 : a<1789
        ·
          exact List.all_eq_true.mp coverRun1788 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun1789 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1808 : a<1808
      ·
        by_cases s1792 : a<1792
        ·
          exact List.all_eq_true.mp coverRun1791 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun1792 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1824 : a<1824
        ·
          exact List.all_eq_true.mp coverRun1808 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun1824 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1904 : a<1904
    ·
      by_cases s1872 : a<1872
      ·
        by_cases s1856 : a<1856
        ·
          exact List.all_eq_true.mp coverRun1840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun1856 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1888 : a<1888
        ·
          exact List.all_eq_true.mp coverRun1872 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun1888 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1936 : a<1936
      ·
        by_cases s1920 : a<1920
        ·
          exact List.all_eq_true.mp coverRun1904 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun1920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1952 : a<1952
        ·
          exact List.all_eq_true.mp coverRun1936 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun1952 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
