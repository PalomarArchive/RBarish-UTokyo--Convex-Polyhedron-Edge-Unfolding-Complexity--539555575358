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
private theorem partners1773_6467 : (List.range' 6467 5).all (neighborCheck 1773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1773_6472 : (List.range' 6472 5).all (neighborCheck 1773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1773_6477 : (List.range' 6477 5).all (neighborCheck 1773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1773_6482 : (List.range' 6482 5).all (neighborCheck 1773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1773_6487 : (List.range' 6487 5).all (neighborCheck 1773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1773_6492 : (List.range' 6492 5).all (neighborCheck 1773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1773_6497 : (List.range' 6497 8).all (neighborCheck 1773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1773_6505 : (List.range' 6505 10).all (neighborCheck 1773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1773_6515 : (List.range' 6515 10).all (neighborCheck 1773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1773_6525 : (List.range' 6525 10).all (neighborCheck 1773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1773_6535 : (List.range' 6535 10).all (neighborCheck 1773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1773_6545 : (List.range' 6545 10).all (neighborCheck 1773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1773_6555 : (List.range' 6555 10).all (neighborCheck 1773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1773_6565 : (List.range' 6565 5).all (neighborCheck 1773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1773 : (List.range' 1773 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1773 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1773_6467
        (checked_append 6472 5 5 partners1773_6472 partners1773_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1773_6482 partners1773_6487)
        (checked_append 6492 5 8 partners1773_6492 partners1773_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1773_6505
        (checked_append 6515 10 10 partners1773_6515 partners1773_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1773_6535 partners1773_6545)
        (checked_append 6555 10 5 partners1773_6555 partners1773_6565)))))

theorem coverRun1773 : (List.range' 1773 1).all checkCoverage=true :=
  cornerCoverage1773
set_option maxRecDepth 20000 in
theorem coverRun1774 : (List.range' 1774 2).all checkCoverage=true := indexed_coverage_range 1774 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1776_6467 : (List.range' 6467 5).all (neighborCheck 1776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1776_6472 : (List.range' 6472 5).all (neighborCheck 1776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1776_6477 : (List.range' 6477 5).all (neighborCheck 1776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1776_6482 : (List.range' 6482 5).all (neighborCheck 1776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1776_6487 : (List.range' 6487 5).all (neighborCheck 1776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1776_6492 : (List.range' 6492 5).all (neighborCheck 1776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1776_6497 : (List.range' 6497 8).all (neighborCheck 1776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1776_6505 : (List.range' 6505 10).all (neighborCheck 1776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1776_6515 : (List.range' 6515 10).all (neighborCheck 1776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1776_6525 : (List.range' 6525 10).all (neighborCheck 1776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1776_6535 : (List.range' 6535 10).all (neighborCheck 1776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1776_6545 : (List.range' 6545 10).all (neighborCheck 1776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1776_6555 : (List.range' 6555 10).all (neighborCheck 1776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1776_6565 : (List.range' 6565 5).all (neighborCheck 1776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1776 : (List.range' 1776 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1776 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1776_6467
        (checked_append 6472 5 5 partners1776_6472 partners1776_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1776_6482 partners1776_6487)
        (checked_append 6492 5 8 partners1776_6492 partners1776_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1776_6505
        (checked_append 6515 10 10 partners1776_6515 partners1776_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1776_6535 partners1776_6545)
        (checked_append 6555 10 5 partners1776_6555 partners1776_6565)))))

theorem coverRun1776 : (List.range' 1776 1).all checkCoverage=true :=
  cornerCoverage1776
set_option maxRecDepth 20000 in
theorem coverRun1777 : (List.range' 1777 2).all checkCoverage=true := indexed_coverage_range 1777 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1779_6467 : (List.range' 6467 5).all (neighborCheck 1779)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1779_6472 : (List.range' 6472 5).all (neighborCheck 1779)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1779_6477 : (List.range' 6477 5).all (neighborCheck 1779)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1779_6482 : (List.range' 6482 5).all (neighborCheck 1779)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1779_6487 : (List.range' 6487 5).all (neighborCheck 1779)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1779_6492 : (List.range' 6492 5).all (neighborCheck 1779)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1779_6497 : (List.range' 6497 8).all (neighborCheck 1779)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1779_6505 : (List.range' 6505 10).all (neighborCheck 1779)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1779_6515 : (List.range' 6515 10).all (neighborCheck 1779)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1779_6525 : (List.range' 6525 10).all (neighborCheck 1779)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1779_6535 : (List.range' 6535 10).all (neighborCheck 1779)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1779_6545 : (List.range' 6545 10).all (neighborCheck 1779)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1779_6555 : (List.range' 6555 10).all (neighborCheck 1779)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1779_6565 : (List.range' 6565 5).all (neighborCheck 1779)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1779 : (List.range' 1779 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1779 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1779_6467
        (checked_append 6472 5 5 partners1779_6472 partners1779_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1779_6482 partners1779_6487)
        (checked_append 6492 5 8 partners1779_6492 partners1779_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1779_6505
        (checked_append 6515 10 10 partners1779_6515 partners1779_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1779_6535 partners1779_6545)
        (checked_append 6555 10 5 partners1779_6555 partners1779_6565)))))

theorem coverRun1779 : (List.range' 1779 1).all checkCoverage=true :=
  cornerCoverage1779
set_option maxRecDepth 20000 in
theorem coverRun1780 : (List.range' 1780 2).all checkCoverage=true := indexed_coverage_range 1780 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1782_6467 : (List.range' 6467 5).all (neighborCheck 1782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1782_6472 : (List.range' 6472 5).all (neighborCheck 1782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1782_6477 : (List.range' 6477 5).all (neighborCheck 1782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1782_6482 : (List.range' 6482 5).all (neighborCheck 1782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1782_6487 : (List.range' 6487 5).all (neighborCheck 1782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1782_6492 : (List.range' 6492 5).all (neighborCheck 1782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1782_6497 : (List.range' 6497 8).all (neighborCheck 1782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1782_6505 : (List.range' 6505 10).all (neighborCheck 1782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1782_6515 : (List.range' 6515 10).all (neighborCheck 1782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1782_6525 : (List.range' 6525 10).all (neighborCheck 1782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1782_6535 : (List.range' 6535 10).all (neighborCheck 1782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1782_6545 : (List.range' 6545 10).all (neighborCheck 1782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1782_6555 : (List.range' 6555 10).all (neighborCheck 1782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1782_6565 : (List.range' 6565 5).all (neighborCheck 1782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1782 : (List.range' 1782 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1782 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners1782_6467
        (checked_append 6472 5 5 partners1782_6472 partners1782_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners1782_6482 partners1782_6487)
        (checked_append 6492 5 8 partners1782_6492 partners1782_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners1782_6505
        (checked_append 6515 10 10 partners1782_6515 partners1782_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners1782_6535 partners1782_6545)
        (checked_append 6555 10 5 partners1782_6555 partners1782_6565)))))

theorem coverRun1782 : (List.range' 1782 1).all checkCoverage=true :=
  cornerCoverage1782
set_option maxRecDepth 20000 in
theorem coverRun1783 : (List.range' 1783 2).all checkCoverage=true := indexed_coverage_range 1783 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar3_6 (a : Nat) (lo : 1773≤a) (hi : a<1785) : checkCoverage a=true := by
  by_cases s1779 : a<1779
  ·
    by_cases s1776 : a<1776
    ·
      by_cases s1774 : a<1774
      ·
        exact List.all_eq_true.mp coverRun1773 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1774 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1777 : a<1777
      ·
        exact List.all_eq_true.mp coverRun1776 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1777 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1782 : a<1782
    ·
      by_cases s1780 : a<1780
      ·
        exact List.all_eq_true.mp coverRun1779 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1783 : a<1783
      ·
        exact List.all_eq_true.mp coverRun1782 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1783 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
