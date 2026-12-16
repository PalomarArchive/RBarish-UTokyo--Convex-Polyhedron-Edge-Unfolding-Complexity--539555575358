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
private theorem partners30336_1681 : (List.range' 1681 6).all (neighborCheck 30336)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30336_1687 : (List.range' 1687 5).all (neighborCheck 30336)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30336_1692 : (List.range' 1692 5).all (neighborCheck 30336)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30336_1697 : (List.range' 1697 30).all (neighborCheck 30336)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30336_1727 : (List.range' 1727 26).all (neighborCheck 30336)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30336_1753 : (List.range' 1753 5).all (neighborCheck 30336)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30336_1758 : (List.range' 1758 5).all (neighborCheck 30336)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30336_1763 : (List.range' 1763 2).all (neighborCheck 30336)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30336 : (List.range' 30336 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30336 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30336_1681 partners30336_1687)
      (checked_append 1692 5 30 partners30336_1692 partners30336_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30336_1727 partners30336_1753)
      (checked_append 1758 5 2 partners30336_1758 partners30336_1763))))

theorem coverRun30336 : (List.range' 30336 1).all checkCoverage=true :=
  cornerCoverage30336
set_option maxRecDepth 20000 in
theorem coverRun30337 : (List.range' 30337 2).all checkCoverage=true := indexed_coverage_range 30337 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30339_1681 : (List.range' 1681 6).all (neighborCheck 30339)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30339_1687 : (List.range' 1687 5).all (neighborCheck 30339)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30339_1692 : (List.range' 1692 5).all (neighborCheck 30339)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30339_1697 : (List.range' 1697 30).all (neighborCheck 30339)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30339_1727 : (List.range' 1727 26).all (neighborCheck 30339)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30339_1753 : (List.range' 1753 5).all (neighborCheck 30339)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30339_1758 : (List.range' 1758 5).all (neighborCheck 30339)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30339_1763 : (List.range' 1763 2).all (neighborCheck 30339)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30339 : (List.range' 30339 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30339 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30339_1681 partners30339_1687)
      (checked_append 1692 5 30 partners30339_1692 partners30339_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30339_1727 partners30339_1753)
      (checked_append 1758 5 2 partners30339_1758 partners30339_1763))))

theorem coverRun30339 : (List.range' 30339 1).all checkCoverage=true :=
  cornerCoverage30339
set_option maxRecDepth 20000 in
theorem coverRun30340 : (List.range' 30340 2).all checkCoverage=true := indexed_coverage_range 30340 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30342_1681 : (List.range' 1681 6).all (neighborCheck 30342)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30342_1687 : (List.range' 1687 5).all (neighborCheck 30342)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30342_1692 : (List.range' 1692 5).all (neighborCheck 30342)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30342_1697 : (List.range' 1697 30).all (neighborCheck 30342)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30342_1727 : (List.range' 1727 26).all (neighborCheck 30342)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30342_1753 : (List.range' 1753 5).all (neighborCheck 30342)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30342_1758 : (List.range' 1758 5).all (neighborCheck 30342)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30342_1763 : (List.range' 1763 2).all (neighborCheck 30342)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30342 : (List.range' 30342 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30342 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30342_1681 partners30342_1687)
      (checked_append 1692 5 30 partners30342_1692 partners30342_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30342_1727 partners30342_1753)
      (checked_append 1758 5 2 partners30342_1758 partners30342_1763))))

theorem coverRun30342 : (List.range' 30342 1).all checkCoverage=true :=
  cornerCoverage30342
set_option maxRecDepth 20000 in
theorem coverRun30343 : (List.range' 30343 2).all checkCoverage=true := indexed_coverage_range 30343 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30345_1681 : (List.range' 1681 6).all (neighborCheck 30345)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30345_1687 : (List.range' 1687 5).all (neighborCheck 30345)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30345_1692 : (List.range' 1692 5).all (neighborCheck 30345)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30345_1697 : (List.range' 1697 30).all (neighborCheck 30345)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30345_1727 : (List.range' 1727 26).all (neighborCheck 30345)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30345_1753 : (List.range' 1753 5).all (neighborCheck 30345)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30345_1758 : (List.range' 1758 5).all (neighborCheck 30345)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30345_1763 : (List.range' 1763 2).all (neighborCheck 30345)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30345 : (List.range' 30345 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30345 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30345_1681 partners30345_1687)
      (checked_append 1692 5 30 partners30345_1692 partners30345_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30345_1727 partners30345_1753)
      (checked_append 1758 5 2 partners30345_1758 partners30345_1763))))

theorem coverRun30345 : (List.range' 30345 1).all checkCoverage=true :=
  cornerCoverage30345
set_option maxRecDepth 20000 in
theorem coverRun30346 : (List.range' 30346 2).all checkCoverage=true := indexed_coverage_range 30346 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30348_1681 : (List.range' 1681 6).all (neighborCheck 30348)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30348_1687 : (List.range' 1687 5).all (neighborCheck 30348)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30348_1692 : (List.range' 1692 5).all (neighborCheck 30348)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30348_1697 : (List.range' 1697 30).all (neighborCheck 30348)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30348_1727 : (List.range' 1727 26).all (neighborCheck 30348)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30348_1753 : (List.range' 1753 5).all (neighborCheck 30348)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30348_1758 : (List.range' 1758 5).all (neighborCheck 30348)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30348_1763 : (List.range' 1763 2).all (neighborCheck 30348)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30348 : (List.range' 30348 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30348 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30348_1681 partners30348_1687)
      (checked_append 1692 5 30 partners30348_1692 partners30348_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30348_1727 partners30348_1753)
      (checked_append 1758 5 2 partners30348_1758 partners30348_1763))))

theorem coverRun30348 : (List.range' 30348 1).all checkCoverage=true :=
  cornerCoverage30348
set_option maxRecDepth 20000 in
theorem coverRun30349 : (List.range' 30349 16).all checkCoverage=true := indexed_coverage_range 30349 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30365 : (List.range' 30365 16).all checkCoverage=true := indexed_coverage_range 30365 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30381 : (List.range' 30381 16).all checkCoverage=true := indexed_coverage_range 30381 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30397 : (List.range' 30397 16).all checkCoverage=true := indexed_coverage_range 30397 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30413 : (List.range' 30413 16).all checkCoverage=true := indexed_coverage_range 30413 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30429 : (List.range' 30429 16).all checkCoverage=true := indexed_coverage_range 30429 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30445 : (List.range' 30445 16).all checkCoverage=true := indexed_coverage_range 30445 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30461 : (List.range' 30461 16).all checkCoverage=true := indexed_coverage_range 30461 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30477 : (List.range' 30477 16).all checkCoverage=true := indexed_coverage_range 30477 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30493 : (List.range' 30493 16).all checkCoverage=true := indexed_coverage_range 30493 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30509 : (List.range' 30509 7).all checkCoverage=true := indexed_coverage_range 30509 7 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar56_1 (a : Nat) (lo : 30336≤a) (hi : a<30516) : checkCoverage a=true := by
  by_cases s30365 : a<30365
  ·
    by_cases s30343 : a<30343
    ·
      by_cases s30339 : a<30339
      ·
        by_cases s30337 : a<30337
        ·
          exact List.all_eq_true.mp coverRun30336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30337 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30340 : a<30340
        ·
          exact List.all_eq_true.mp coverRun30339 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30342 : a<30342
          ·
            exact List.all_eq_true.mp coverRun30340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun30342 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30346 : a<30346
      ·
        by_cases s30345 : a<30345
        ·
          exact List.all_eq_true.mp coverRun30343 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30345 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30348 : a<30348
        ·
          exact List.all_eq_true.mp coverRun30346 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30349 : a<30349
          ·
            exact List.all_eq_true.mp coverRun30348 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun30349 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s30445 : a<30445
    ·
      by_cases s30397 : a<30397
      ·
        by_cases s30381 : a<30381
        ·
          exact List.all_eq_true.mp coverRun30365 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30381 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30413 : a<30413
        ·
          exact List.all_eq_true.mp coverRun30397 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30429 : a<30429
          ·
            exact List.all_eq_true.mp coverRun30413 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun30429 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30477 : a<30477
      ·
        by_cases s30461 : a<30461
        ·
          exact List.all_eq_true.mp coverRun30445 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30461 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30493 : a<30493
        ·
          exact List.all_eq_true.mp coverRun30477 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30509 : a<30509
          ·
            exact List.all_eq_true.mp coverRun30493 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun30509 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
