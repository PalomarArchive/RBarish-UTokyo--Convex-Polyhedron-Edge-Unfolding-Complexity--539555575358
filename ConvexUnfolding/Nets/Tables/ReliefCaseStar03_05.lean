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
private theorem partners1761_6467 : (List.range' 6467 5).all (neighborCheck 1761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1761_6472 : (List.range' 6472 5).all (neighborCheck 1761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1761_6477 : (List.range' 6477 5).all (neighborCheck 1761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1761_6482 : (List.range' 6482 5).all (neighborCheck 1761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1761_6487 : (List.range' 6487 5).all (neighborCheck 1761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1761_6492 : (List.range' 6492 5).all (neighborCheck 1761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1761_6497 : (List.range' 6497 8).all (neighborCheck 1761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1761_6505 : (List.range' 6505 10).all (neighborCheck 1761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1761_6515 : (List.range' 6515 10).all (neighborCheck 1761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1761_6525 : (List.range' 6525 10).all (neighborCheck 1761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1761_6535 : (List.range' 6535 10).all (neighborCheck 1761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1761_6545 : (List.range' 6545 10).all (neighborCheck 1761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1761_6555 : (List.range' 6555 10).all (neighborCheck 1761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1761_6565 : (List.range' 6565 5).all (neighborCheck 1761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1761 : (List.range' 1761 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1761 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1761_6467
        (checked_append 6472 5 5 partners1761_6472 partners1761_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1761_6482 partners1761_6487)
        (checked_append 6492 5 8 partners1761_6492 partners1761_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1761_6505
        (checked_append 6515 10 10 partners1761_6515 partners1761_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1761_6535 partners1761_6545)
        (checked_append 6555 10 5 partners1761_6555 partners1761_6565)))))

theorem coverRun1761 : (List.range' 1761 1).all checkCoverage=true :=
  cornerCoverage1761
set_option maxRecDepth 20000 in
theorem coverRun1762 : (List.range' 1762 2).all checkCoverage=true := indexed_coverage_range 1762 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1764_6467 : (List.range' 6467 5).all (neighborCheck 1764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1764_6472 : (List.range' 6472 5).all (neighborCheck 1764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1764_6477 : (List.range' 6477 5).all (neighborCheck 1764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1764_6482 : (List.range' 6482 5).all (neighborCheck 1764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1764_6487 : (List.range' 6487 5).all (neighborCheck 1764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1764_6492 : (List.range' 6492 5).all (neighborCheck 1764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1764_6497 : (List.range' 6497 8).all (neighborCheck 1764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1764_6505 : (List.range' 6505 10).all (neighborCheck 1764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1764_6515 : (List.range' 6515 10).all (neighborCheck 1764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1764_6525 : (List.range' 6525 10).all (neighborCheck 1764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1764_6535 : (List.range' 6535 10).all (neighborCheck 1764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1764_6545 : (List.range' 6545 10).all (neighborCheck 1764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1764_6555 : (List.range' 6555 10).all (neighborCheck 1764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1764_6565 : (List.range' 6565 5).all (neighborCheck 1764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1764 : (List.range' 1764 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1764 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1764_6467
        (checked_append 6472 5 5 partners1764_6472 partners1764_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1764_6482 partners1764_6487)
        (checked_append 6492 5 8 partners1764_6492 partners1764_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1764_6505
        (checked_append 6515 10 10 partners1764_6515 partners1764_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1764_6535 partners1764_6545)
        (checked_append 6555 10 5 partners1764_6555 partners1764_6565)))))

theorem coverRun1764 : (List.range' 1764 1).all checkCoverage=true :=
  cornerCoverage1764
set_option maxRecDepth 20000 in
theorem coverRun1765 : (List.range' 1765 2).all checkCoverage=true := indexed_coverage_range 1765 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1767_6467 : (List.range' 6467 5).all (neighborCheck 1767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1767_6472 : (List.range' 6472 5).all (neighborCheck 1767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1767_6477 : (List.range' 6477 5).all (neighborCheck 1767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1767_6482 : (List.range' 6482 5).all (neighborCheck 1767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1767_6487 : (List.range' 6487 5).all (neighborCheck 1767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1767_6492 : (List.range' 6492 5).all (neighborCheck 1767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1767_6497 : (List.range' 6497 8).all (neighborCheck 1767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1767_6505 : (List.range' 6505 10).all (neighborCheck 1767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1767_6515 : (List.range' 6515 10).all (neighborCheck 1767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1767_6525 : (List.range' 6525 10).all (neighborCheck 1767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1767_6535 : (List.range' 6535 10).all (neighborCheck 1767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1767_6545 : (List.range' 6545 10).all (neighborCheck 1767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1767_6555 : (List.range' 6555 10).all (neighborCheck 1767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1767_6565 : (List.range' 6565 5).all (neighborCheck 1767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1767 : (List.range' 1767 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1767 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1767_6467
        (checked_append 6472 5 5 partners1767_6472 partners1767_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1767_6482 partners1767_6487)
        (checked_append 6492 5 8 partners1767_6492 partners1767_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1767_6505
        (checked_append 6515 10 10 partners1767_6515 partners1767_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1767_6535 partners1767_6545)
        (checked_append 6555 10 5 partners1767_6555 partners1767_6565)))))

theorem coverRun1767 : (List.range' 1767 1).all checkCoverage=true :=
  cornerCoverage1767
set_option maxRecDepth 20000 in
theorem coverRun1768 : (List.range' 1768 2).all checkCoverage=true := indexed_coverage_range 1768 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1770_6467 : (List.range' 6467 5).all (neighborCheck 1770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1770_6472 : (List.range' 6472 5).all (neighborCheck 1770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1770_6477 : (List.range' 6477 5).all (neighborCheck 1770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1770_6482 : (List.range' 6482 5).all (neighborCheck 1770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1770_6487 : (List.range' 6487 5).all (neighborCheck 1770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1770_6492 : (List.range' 6492 5).all (neighborCheck 1770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1770_6497 : (List.range' 6497 8).all (neighborCheck 1770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1770_6505 : (List.range' 6505 10).all (neighborCheck 1770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1770_6515 : (List.range' 6515 10).all (neighborCheck 1770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1770_6525 : (List.range' 6525 10).all (neighborCheck 1770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1770_6535 : (List.range' 6535 10).all (neighborCheck 1770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1770_6545 : (List.range' 6545 10).all (neighborCheck 1770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1770_6555 : (List.range' 6555 10).all (neighborCheck 1770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1770_6565 : (List.range' 6565 5).all (neighborCheck 1770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1770 : (List.range' 1770 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1770 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1770_6467
        (checked_append 6472 5 5 partners1770_6472 partners1770_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1770_6482 partners1770_6487)
        (checked_append 6492 5 8 partners1770_6492 partners1770_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1770_6505
        (checked_append 6515 10 10 partners1770_6515 partners1770_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1770_6535 partners1770_6545)
        (checked_append 6555 10 5 partners1770_6555 partners1770_6565)))))

theorem coverRun1770 : (List.range' 1770 1).all checkCoverage=true :=
  cornerCoverage1770
set_option maxRecDepth 20000 in
theorem coverRun1771 : (List.range' 1771 2).all checkCoverage=true := indexed_coverage_range 1771 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar3_5 (a : Nat) (lo : 1761≤a) (hi : a<1773) : checkCoverage a=true := by
  by_cases s1767 : a<1767
  ·
    by_cases s1764 : a<1764
    ·
      by_cases s1762 : a<1762
      ·
        exact List.all_eq_true.mp coverRun1761 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1762 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1765 : a<1765
      ·
        exact List.all_eq_true.mp coverRun1764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1765 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1770 : a<1770
    ·
      by_cases s1768 : a<1768
      ·
        exact List.all_eq_true.mp coverRun1767 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1768 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1771 : a<1771
      ·
        exact List.all_eq_true.mp coverRun1770 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1771 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
