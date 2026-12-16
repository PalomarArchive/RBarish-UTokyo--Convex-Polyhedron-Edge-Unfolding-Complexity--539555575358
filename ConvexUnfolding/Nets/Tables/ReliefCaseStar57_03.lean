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
theorem coverRun30984 : (List.range' 30984 16).all checkCoverage=true := indexed_coverage_range 30984 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31000 : (List.range' 31000 16).all checkCoverage=true := indexed_coverage_range 31000 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31016 : (List.range' 31016 16).all checkCoverage=true := indexed_coverage_range 31016 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31032 : (List.range' 31032 16).all checkCoverage=true := indexed_coverage_range 31032 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31048 : (List.range' 31048 16).all checkCoverage=true := indexed_coverage_range 31048 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31064 : (List.range' 31064 16).all checkCoverage=true := indexed_coverage_range 31064 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31080 : (List.range' 31080 16).all checkCoverage=true := indexed_coverage_range 31080 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31096 : (List.range' 31096 14).all checkCoverage=true := indexed_coverage_range 31096 14 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31110_1681 : (List.range' 1681 6).all (neighborCheck 31110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31110_1687 : (List.range' 1687 5).all (neighborCheck 31110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31110_1692 : (List.range' 1692 5).all (neighborCheck 31110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31110_1697 : (List.range' 1697 30).all (neighborCheck 31110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31110_1727 : (List.range' 1727 26).all (neighborCheck 31110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31110_1753 : (List.range' 1753 5).all (neighborCheck 31110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31110_1758 : (List.range' 1758 5).all (neighborCheck 31110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31110_1763 : (List.range' 1763 2).all (neighborCheck 31110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31110 : (List.range' 31110 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31110 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31110_1681 partners31110_1687)
      (checked_append 1692 5 30 partners31110_1692 partners31110_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31110_1727 partners31110_1753)
      (checked_append 1758 5 2 partners31110_1758 partners31110_1763))))

theorem coverRun31110 : (List.range' 31110 1).all checkCoverage=true :=
  cornerCoverage31110
set_option maxRecDepth 20000 in
theorem coverRun31111 : (List.range' 31111 2).all checkCoverage=true := indexed_coverage_range 31111 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31113_1681 : (List.range' 1681 6).all (neighborCheck 31113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31113_1687 : (List.range' 1687 5).all (neighborCheck 31113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31113_1692 : (List.range' 1692 5).all (neighborCheck 31113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31113_1697 : (List.range' 1697 30).all (neighborCheck 31113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31113_1727 : (List.range' 1727 26).all (neighborCheck 31113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31113_1753 : (List.range' 1753 5).all (neighborCheck 31113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31113_1758 : (List.range' 1758 5).all (neighborCheck 31113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31113_1763 : (List.range' 1763 2).all (neighborCheck 31113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31113 : (List.range' 31113 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31113 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31113_1681 partners31113_1687)
      (checked_append 1692 5 30 partners31113_1692 partners31113_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31113_1727 partners31113_1753)
      (checked_append 1758 5 2 partners31113_1758 partners31113_1763))))

theorem coverRun31113 : (List.range' 31113 1).all checkCoverage=true :=
  cornerCoverage31113
set_option maxRecDepth 20000 in
theorem coverRun31114 : (List.range' 31114 2).all checkCoverage=true := indexed_coverage_range 31114 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31116_1681 : (List.range' 1681 6).all (neighborCheck 31116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31116_1687 : (List.range' 1687 5).all (neighborCheck 31116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31116_1692 : (List.range' 1692 5).all (neighborCheck 31116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31116_1697 : (List.range' 1697 30).all (neighborCheck 31116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31116_1727 : (List.range' 1727 26).all (neighborCheck 31116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31116_1753 : (List.range' 1753 5).all (neighborCheck 31116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31116_1758 : (List.range' 1758 5).all (neighborCheck 31116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31116_1763 : (List.range' 1763 2).all (neighborCheck 31116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31116 : (List.range' 31116 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31116 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31116_1681 partners31116_1687)
      (checked_append 1692 5 30 partners31116_1692 partners31116_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31116_1727 partners31116_1753)
      (checked_append 1758 5 2 partners31116_1758 partners31116_1763))))

theorem coverRun31116 : (List.range' 31116 1).all checkCoverage=true :=
  cornerCoverage31116
set_option maxRecDepth 20000 in
theorem coverRun31117 : (List.range' 31117 2).all checkCoverage=true := indexed_coverage_range 31117 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31119_1681 : (List.range' 1681 6).all (neighborCheck 31119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31119_1687 : (List.range' 1687 5).all (neighborCheck 31119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31119_1692 : (List.range' 1692 5).all (neighborCheck 31119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31119_1697 : (List.range' 1697 30).all (neighborCheck 31119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31119_1727 : (List.range' 1727 26).all (neighborCheck 31119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31119_1753 : (List.range' 1753 5).all (neighborCheck 31119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31119_1758 : (List.range' 1758 5).all (neighborCheck 31119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31119_1763 : (List.range' 1763 2).all (neighborCheck 31119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31119 : (List.range' 31119 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31119 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31119_1681 partners31119_1687)
      (checked_append 1692 5 30 partners31119_1692 partners31119_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31119_1727 partners31119_1753)
      (checked_append 1758 5 2 partners31119_1758 partners31119_1763))))

theorem coverRun31119 : (List.range' 31119 1).all checkCoverage=true :=
  cornerCoverage31119
set_option maxRecDepth 20000 in
theorem coverRun31120 : (List.range' 31120 2).all checkCoverage=true := indexed_coverage_range 31120 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31122_1681 : (List.range' 1681 6).all (neighborCheck 31122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31122_1687 : (List.range' 1687 5).all (neighborCheck 31122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31122_1692 : (List.range' 1692 5).all (neighborCheck 31122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31122_1697 : (List.range' 1697 30).all (neighborCheck 31122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31122_1727 : (List.range' 1727 26).all (neighborCheck 31122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31122_1753 : (List.range' 1753 5).all (neighborCheck 31122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31122_1758 : (List.range' 1758 5).all (neighborCheck 31122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31122_1763 : (List.range' 1763 2).all (neighborCheck 31122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31122 : (List.range' 31122 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31122 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31122_1681 partners31122_1687)
      (checked_append 1692 5 30 partners31122_1692 partners31122_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31122_1727 partners31122_1753)
      (checked_append 1758 5 2 partners31122_1758 partners31122_1763))))

theorem coverRun31122 : (List.range' 31122 1).all checkCoverage=true :=
  cornerCoverage31122
set_option maxRecDepth 20000 in
theorem coverRun31123 : (List.range' 31123 2).all checkCoverage=true := indexed_coverage_range 31123 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31125_1681 : (List.range' 1681 6).all (neighborCheck 31125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31125_1687 : (List.range' 1687 5).all (neighborCheck 31125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31125_1692 : (List.range' 1692 5).all (neighborCheck 31125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31125_1697 : (List.range' 1697 30).all (neighborCheck 31125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31125_1727 : (List.range' 1727 26).all (neighborCheck 31125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31125_1753 : (List.range' 1753 5).all (neighborCheck 31125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31125_1758 : (List.range' 1758 5).all (neighborCheck 31125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31125_1763 : (List.range' 1763 2).all (neighborCheck 31125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31125 : (List.range' 31125 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31125 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31125_1681 partners31125_1687)
      (checked_append 1692 5 30 partners31125_1692 partners31125_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31125_1727 partners31125_1753)
      (checked_append 1758 5 2 partners31125_1758 partners31125_1763))))

theorem coverRun31125 : (List.range' 31125 1).all checkCoverage=true :=
  cornerCoverage31125
set_option maxRecDepth 20000 in
theorem coverRun31126 : (List.range' 31126 2).all checkCoverage=true := indexed_coverage_range 31126 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31128_1681 : (List.range' 1681 6).all (neighborCheck 31128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31128_1687 : (List.range' 1687 5).all (neighborCheck 31128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31128_1692 : (List.range' 1692 5).all (neighborCheck 31128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31128_1697 : (List.range' 1697 30).all (neighborCheck 31128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31128_1727 : (List.range' 1727 26).all (neighborCheck 31128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31128_1753 : (List.range' 1753 5).all (neighborCheck 31128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31128_1758 : (List.range' 1758 5).all (neighborCheck 31128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31128_1763 : (List.range' 1763 2).all (neighborCheck 31128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31128 : (List.range' 31128 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31128 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31128_1681 partners31128_1687)
      (checked_append 1692 5 30 partners31128_1692 partners31128_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31128_1727 partners31128_1753)
      (checked_append 1758 5 2 partners31128_1758 partners31128_1763))))

theorem coverRun31128 : (List.range' 31128 1).all checkCoverage=true :=
  cornerCoverage31128
set_option maxRecDepth 20000 in
theorem coverRun31129 : (List.range' 31129 2).all checkCoverage=true := indexed_coverage_range 31129 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31131_1681 : (List.range' 1681 6).all (neighborCheck 31131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31131_1687 : (List.range' 1687 5).all (neighborCheck 31131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31131_1692 : (List.range' 1692 5).all (neighborCheck 31131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31131_1697 : (List.range' 1697 30).all (neighborCheck 31131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31131_1727 : (List.range' 1727 26).all (neighborCheck 31131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31131_1753 : (List.range' 1753 5).all (neighborCheck 31131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31131_1758 : (List.range' 1758 5).all (neighborCheck 31131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31131_1763 : (List.range' 1763 2).all (neighborCheck 31131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31131 : (List.range' 31131 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31131 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31131_1681 partners31131_1687)
      (checked_append 1692 5 30 partners31131_1692 partners31131_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31131_1727 partners31131_1753)
      (checked_append 1758 5 2 partners31131_1758 partners31131_1763))))

theorem coverRun31131 : (List.range' 31131 1).all checkCoverage=true :=
  cornerCoverage31131
set_option maxRecDepth 20000 in
theorem coverRun31132 : (List.range' 31132 16).all checkCoverage=true := indexed_coverage_range 31132 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31148 : (List.range' 31148 16).all checkCoverage=true := indexed_coverage_range 31148 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar57_3 (a : Nat) (lo : 30984≤a) (hi : a<31164) : checkCoverage a=true := by
  by_cases s31116 : a<31116
  ·
    by_cases s31080 : a<31080
    ·
      by_cases s31032 : a<31032
      ·
        by_cases s31000 : a<31000
        ·
          exact List.all_eq_true.mp coverRun30984 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31016 : a<31016
          ·
            exact List.all_eq_true.mp coverRun31000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31016 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31048 : a<31048
        ·
          exact List.all_eq_true.mp coverRun31032 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31064 : a<31064
          ·
            exact List.all_eq_true.mp coverRun31048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31064 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31111 : a<31111
      ·
        by_cases s31096 : a<31096
        ·
          exact List.all_eq_true.mp coverRun31080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31110 : a<31110
          ·
            exact List.all_eq_true.mp coverRun31096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31110 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31113 : a<31113
        ·
          exact List.all_eq_true.mp coverRun31111 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31114 : a<31114
          ·
            exact List.all_eq_true.mp coverRun31113 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31114 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31125 : a<31125
    ·
      by_cases s31120 : a<31120
      ·
        by_cases s31117 : a<31117
        ·
          exact List.all_eq_true.mp coverRun31116 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31119 : a<31119
          ·
            exact List.all_eq_true.mp coverRun31117 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31119 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31122 : a<31122
        ·
          exact List.all_eq_true.mp coverRun31120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31123 : a<31123
          ·
            exact List.all_eq_true.mp coverRun31122 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31123 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31129 : a<31129
      ·
        by_cases s31126 : a<31126
        ·
          exact List.all_eq_true.mp coverRun31125 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31128 : a<31128
          ·
            exact List.all_eq_true.mp coverRun31126 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31128 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31132 : a<31132
        ·
          by_cases s31131 : a<31131
          ·
            exact List.all_eq_true.mp coverRun31129 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31131 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31148 : a<31148
          ·
            exact List.all_eq_true.mp coverRun31132 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31148 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
