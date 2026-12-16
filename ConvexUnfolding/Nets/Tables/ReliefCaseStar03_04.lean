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
private theorem partners1749_6467 : (List.range' 6467 5).all (neighborCheck 1749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1749_6472 : (List.range' 6472 5).all (neighborCheck 1749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1749_6477 : (List.range' 6477 5).all (neighborCheck 1749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1749_6482 : (List.range' 6482 5).all (neighborCheck 1749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1749_6487 : (List.range' 6487 5).all (neighborCheck 1749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1749_6492 : (List.range' 6492 5).all (neighborCheck 1749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1749_6497 : (List.range' 6497 8).all (neighborCheck 1749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1749_6505 : (List.range' 6505 10).all (neighborCheck 1749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1749_6515 : (List.range' 6515 10).all (neighborCheck 1749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1749_6525 : (List.range' 6525 10).all (neighborCheck 1749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1749_6535 : (List.range' 6535 10).all (neighborCheck 1749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1749_6545 : (List.range' 6545 10).all (neighborCheck 1749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1749_6555 : (List.range' 6555 10).all (neighborCheck 1749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1749_6565 : (List.range' 6565 5).all (neighborCheck 1749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1749 : (List.range' 1749 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1749 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1749_6467
        (checked_append 6472 5 5 partners1749_6472 partners1749_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1749_6482 partners1749_6487)
        (checked_append 6492 5 8 partners1749_6492 partners1749_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1749_6505
        (checked_append 6515 10 10 partners1749_6515 partners1749_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1749_6535 partners1749_6545)
        (checked_append 6555 10 5 partners1749_6555 partners1749_6565)))))

theorem coverRun1749 : (List.range' 1749 1).all checkCoverage=true :=
  cornerCoverage1749
set_option maxRecDepth 20000 in
theorem coverRun1750 : (List.range' 1750 2).all checkCoverage=true := indexed_coverage_range 1750 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1752_6467 : (List.range' 6467 5).all (neighborCheck 1752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1752_6472 : (List.range' 6472 5).all (neighborCheck 1752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1752_6477 : (List.range' 6477 5).all (neighborCheck 1752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1752_6482 : (List.range' 6482 5).all (neighborCheck 1752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1752_6487 : (List.range' 6487 5).all (neighborCheck 1752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1752_6492 : (List.range' 6492 5).all (neighborCheck 1752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1752_6497 : (List.range' 6497 8).all (neighborCheck 1752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1752_6505 : (List.range' 6505 10).all (neighborCheck 1752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1752_6515 : (List.range' 6515 10).all (neighborCheck 1752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1752_6525 : (List.range' 6525 10).all (neighborCheck 1752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1752_6535 : (List.range' 6535 10).all (neighborCheck 1752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1752_6545 : (List.range' 6545 10).all (neighborCheck 1752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1752_6555 : (List.range' 6555 10).all (neighborCheck 1752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1752_6565 : (List.range' 6565 5).all (neighborCheck 1752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1752 : (List.range' 1752 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1752 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1752_6467
        (checked_append 6472 5 5 partners1752_6472 partners1752_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1752_6482 partners1752_6487)
        (checked_append 6492 5 8 partners1752_6492 partners1752_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1752_6505
        (checked_append 6515 10 10 partners1752_6515 partners1752_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1752_6535 partners1752_6545)
        (checked_append 6555 10 5 partners1752_6555 partners1752_6565)))))

theorem coverRun1752 : (List.range' 1752 1).all checkCoverage=true :=
  cornerCoverage1752
set_option maxRecDepth 20000 in
theorem coverRun1753 : (List.range' 1753 2).all checkCoverage=true := indexed_coverage_range 1753 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1755_6467 : (List.range' 6467 5).all (neighborCheck 1755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1755_6472 : (List.range' 6472 5).all (neighborCheck 1755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1755_6477 : (List.range' 6477 5).all (neighborCheck 1755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1755_6482 : (List.range' 6482 5).all (neighborCheck 1755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1755_6487 : (List.range' 6487 5).all (neighborCheck 1755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1755_6492 : (List.range' 6492 5).all (neighborCheck 1755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1755_6497 : (List.range' 6497 8).all (neighborCheck 1755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1755_6505 : (List.range' 6505 10).all (neighborCheck 1755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1755_6515 : (List.range' 6515 10).all (neighborCheck 1755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1755_6525 : (List.range' 6525 10).all (neighborCheck 1755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1755_6535 : (List.range' 6535 10).all (neighborCheck 1755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1755_6545 : (List.range' 6545 10).all (neighborCheck 1755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1755_6555 : (List.range' 6555 10).all (neighborCheck 1755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1755_6565 : (List.range' 6565 5).all (neighborCheck 1755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1755 : (List.range' 1755 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1755 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1755_6467
        (checked_append 6472 5 5 partners1755_6472 partners1755_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1755_6482 partners1755_6487)
        (checked_append 6492 5 8 partners1755_6492 partners1755_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1755_6505
        (checked_append 6515 10 10 partners1755_6515 partners1755_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1755_6535 partners1755_6545)
        (checked_append 6555 10 5 partners1755_6555 partners1755_6565)))))

theorem coverRun1755 : (List.range' 1755 1).all checkCoverage=true :=
  cornerCoverage1755
set_option maxRecDepth 20000 in
theorem coverRun1756 : (List.range' 1756 2).all checkCoverage=true := indexed_coverage_range 1756 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1758_6467 : (List.range' 6467 5).all (neighborCheck 1758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1758_6472 : (List.range' 6472 5).all (neighborCheck 1758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1758_6477 : (List.range' 6477 5).all (neighborCheck 1758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1758_6482 : (List.range' 6482 5).all (neighborCheck 1758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1758_6487 : (List.range' 6487 5).all (neighborCheck 1758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1758_6492 : (List.range' 6492 5).all (neighborCheck 1758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1758_6497 : (List.range' 6497 8).all (neighborCheck 1758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1758_6505 : (List.range' 6505 10).all (neighborCheck 1758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1758_6515 : (List.range' 6515 10).all (neighborCheck 1758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1758_6525 : (List.range' 6525 10).all (neighborCheck 1758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1758_6535 : (List.range' 6535 10).all (neighborCheck 1758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1758_6545 : (List.range' 6545 10).all (neighborCheck 1758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1758_6555 : (List.range' 6555 10).all (neighborCheck 1758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1758_6565 : (List.range' 6565 5).all (neighborCheck 1758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1758 : (List.range' 1758 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1758 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1758_6467
        (checked_append 6472 5 5 partners1758_6472 partners1758_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1758_6482 partners1758_6487)
        (checked_append 6492 5 8 partners1758_6492 partners1758_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1758_6505
        (checked_append 6515 10 10 partners1758_6515 partners1758_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1758_6535 partners1758_6545)
        (checked_append 6555 10 5 partners1758_6555 partners1758_6565)))))

theorem coverRun1758 : (List.range' 1758 1).all checkCoverage=true :=
  cornerCoverage1758
set_option maxRecDepth 20000 in
theorem coverRun1759 : (List.range' 1759 2).all checkCoverage=true := indexed_coverage_range 1759 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar3_4 (a : Nat) (lo : 1749≤a) (hi : a<1761) : checkCoverage a=true := by
  by_cases s1755 : a<1755
  ·
    by_cases s1752 : a<1752
    ·
      by_cases s1750 : a<1750
      ·
        exact List.all_eq_true.mp coverRun1749 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1753 : a<1753
      ·
        exact List.all_eq_true.mp coverRun1752 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1753 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1758 : a<1758
    ·
      by_cases s1756 : a<1756
      ·
        exact List.all_eq_true.mp coverRun1755 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1756 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1759 : a<1759
      ·
        exact List.all_eq_true.mp coverRun1758 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1759 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
