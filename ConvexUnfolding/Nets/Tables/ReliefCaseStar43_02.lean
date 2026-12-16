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
private theorem partners23343_1681 : (List.range' 1681 23).all (neighborCheck 23343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23343_1704 : (List.range' 1704 5).all (neighborCheck 23343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23343_1709 : (List.range' 1709 5).all (neighborCheck 23343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23343_1714 : (List.range' 1714 5).all (neighborCheck 23343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23343_1719 : (List.range' 1719 5).all (neighborCheck 23343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23343_1724 : (List.range' 1724 5).all (neighborCheck 23343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23343_1729 : (List.range' 1729 5).all (neighborCheck 23343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23343_1734 : (List.range' 1734 5).all (neighborCheck 23343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23343_1739 : (List.range' 1739 5).all (neighborCheck 23343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23343_1744 : (List.range' 1744 21).all (neighborCheck 23343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23343 : (List.range' 23343 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23343 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23343_1681 partners23343_1704)
      (checked_append 1709 5 10
        partners23343_1709
        (checked_append 1714 5 5 partners23343_1714 partners23343_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23343_1724 partners23343_1729)
      (checked_append 1734 5 26
        partners23343_1734
        (checked_append 1739 5 21 partners23343_1739 partners23343_1744)))))

theorem coverRun23343 : (List.range' 23343 1).all checkCoverage=true :=
  cornerCoverage23343
set_option maxRecDepth 20000 in
theorem coverRun23344 : (List.range' 23344 2).all checkCoverage=true := indexed_coverage_range 23344 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23346_1681 : (List.range' 1681 23).all (neighborCheck 23346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23346_1704 : (List.range' 1704 5).all (neighborCheck 23346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23346_1709 : (List.range' 1709 5).all (neighborCheck 23346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23346_1714 : (List.range' 1714 5).all (neighborCheck 23346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23346_1719 : (List.range' 1719 5).all (neighborCheck 23346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23346_1724 : (List.range' 1724 5).all (neighborCheck 23346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23346_1729 : (List.range' 1729 5).all (neighborCheck 23346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23346_1734 : (List.range' 1734 5).all (neighborCheck 23346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23346_1739 : (List.range' 1739 5).all (neighborCheck 23346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23346_1744 : (List.range' 1744 21).all (neighborCheck 23346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23346 : (List.range' 23346 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23346 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23346_1681 partners23346_1704)
      (checked_append 1709 5 10
        partners23346_1709
        (checked_append 1714 5 5 partners23346_1714 partners23346_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23346_1724 partners23346_1729)
      (checked_append 1734 5 26
        partners23346_1734
        (checked_append 1739 5 21 partners23346_1739 partners23346_1744)))))

theorem coverRun23346 : (List.range' 23346 1).all checkCoverage=true :=
  cornerCoverage23346
set_option maxRecDepth 20000 in
theorem coverRun23347 : (List.range' 23347 2).all checkCoverage=true := indexed_coverage_range 23347 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23349_1681 : (List.range' 1681 23).all (neighborCheck 23349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23349_1704 : (List.range' 1704 5).all (neighborCheck 23349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23349_1709 : (List.range' 1709 5).all (neighborCheck 23349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23349_1714 : (List.range' 1714 5).all (neighborCheck 23349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23349_1719 : (List.range' 1719 5).all (neighborCheck 23349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23349_1724 : (List.range' 1724 5).all (neighborCheck 23349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23349_1729 : (List.range' 1729 5).all (neighborCheck 23349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23349_1734 : (List.range' 1734 5).all (neighborCheck 23349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23349_1739 : (List.range' 1739 5).all (neighborCheck 23349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23349_1744 : (List.range' 1744 21).all (neighborCheck 23349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23349 : (List.range' 23349 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23349 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23349_1681 partners23349_1704)
      (checked_append 1709 5 10
        partners23349_1709
        (checked_append 1714 5 5 partners23349_1714 partners23349_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23349_1724 partners23349_1729)
      (checked_append 1734 5 26
        partners23349_1734
        (checked_append 1739 5 21 partners23349_1739 partners23349_1744)))))

theorem coverRun23349 : (List.range' 23349 1).all checkCoverage=true :=
  cornerCoverage23349
set_option maxRecDepth 20000 in
theorem coverRun23350 : (List.range' 23350 2).all checkCoverage=true := indexed_coverage_range 23350 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23352_1681 : (List.range' 1681 23).all (neighborCheck 23352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23352_1704 : (List.range' 1704 5).all (neighborCheck 23352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23352_1709 : (List.range' 1709 5).all (neighborCheck 23352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23352_1714 : (List.range' 1714 5).all (neighborCheck 23352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23352_1719 : (List.range' 1719 5).all (neighborCheck 23352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23352_1724 : (List.range' 1724 5).all (neighborCheck 23352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23352_1729 : (List.range' 1729 5).all (neighborCheck 23352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23352_1734 : (List.range' 1734 5).all (neighborCheck 23352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23352_1739 : (List.range' 1739 5).all (neighborCheck 23352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23352_1744 : (List.range' 1744 21).all (neighborCheck 23352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23352 : (List.range' 23352 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23352 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23352_1681 partners23352_1704)
      (checked_append 1709 5 10
        partners23352_1709
        (checked_append 1714 5 5 partners23352_1714 partners23352_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23352_1724 partners23352_1729)
      (checked_append 1734 5 26
        partners23352_1734
        (checked_append 1739 5 21 partners23352_1739 partners23352_1744)))))

theorem coverRun23352 : (List.range' 23352 1).all checkCoverage=true :=
  cornerCoverage23352
set_option maxRecDepth 20000 in
theorem coverRun23353 : (List.range' 23353 2).all checkCoverage=true := indexed_coverage_range 23353 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23355_1681 : (List.range' 1681 23).all (neighborCheck 23355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23355_1704 : (List.range' 1704 5).all (neighborCheck 23355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23355_1709 : (List.range' 1709 5).all (neighborCheck 23355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23355_1714 : (List.range' 1714 5).all (neighborCheck 23355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23355_1719 : (List.range' 1719 5).all (neighborCheck 23355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23355_1724 : (List.range' 1724 5).all (neighborCheck 23355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23355_1729 : (List.range' 1729 5).all (neighborCheck 23355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23355_1734 : (List.range' 1734 5).all (neighborCheck 23355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23355_1739 : (List.range' 1739 5).all (neighborCheck 23355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23355_1744 : (List.range' 1744 21).all (neighborCheck 23355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23355 : (List.range' 23355 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23355 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23355_1681 partners23355_1704)
      (checked_append 1709 5 10
        partners23355_1709
        (checked_append 1714 5 5 partners23355_1714 partners23355_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23355_1724 partners23355_1729)
      (checked_append 1734 5 26
        partners23355_1734
        (checked_append 1739 5 21 partners23355_1739 partners23355_1744)))))

theorem coverRun23355 : (List.range' 23355 1).all checkCoverage=true :=
  cornerCoverage23355
set_option maxRecDepth 20000 in
theorem coverRun23356 : (List.range' 23356 16).all checkCoverage=true := indexed_coverage_range 23356 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23372 : (List.range' 23372 16).all checkCoverage=true := indexed_coverage_range 23372 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23388 : (List.range' 23388 16).all checkCoverage=true := indexed_coverage_range 23388 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23404 : (List.range' 23404 16).all checkCoverage=true := indexed_coverage_range 23404 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23420 : (List.range' 23420 16).all checkCoverage=true := indexed_coverage_range 23420 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23436 : (List.range' 23436 16).all checkCoverage=true := indexed_coverage_range 23436 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23452 : (List.range' 23452 16).all checkCoverage=true := indexed_coverage_range 23452 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23468 : (List.range' 23468 16).all checkCoverage=true := indexed_coverage_range 23468 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23484 : (List.range' 23484 16).all checkCoverage=true := indexed_coverage_range 23484 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23500 : (List.range' 23500 16).all checkCoverage=true := indexed_coverage_range 23500 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23516 : (List.range' 23516 7).all checkCoverage=true := indexed_coverage_range 23516 7 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar43_2 (a : Nat) (lo : 23343≤a) (hi : a<23523) : checkCoverage a=true := by
  by_cases s23372 : a<23372
  ·
    by_cases s23350 : a<23350
    ·
      by_cases s23346 : a<23346
      ·
        by_cases s23344 : a<23344
        ·
          exact List.all_eq_true.mp coverRun23343 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23344 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23347 : a<23347
        ·
          exact List.all_eq_true.mp coverRun23346 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23349 : a<23349
          ·
            exact List.all_eq_true.mp coverRun23347 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun23349 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23353 : a<23353
      ·
        by_cases s23352 : a<23352
        ·
          exact List.all_eq_true.mp coverRun23350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23352 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23355 : a<23355
        ·
          exact List.all_eq_true.mp coverRun23353 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23356 : a<23356
          ·
            exact List.all_eq_true.mp coverRun23355 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun23356 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s23452 : a<23452
    ·
      by_cases s23404 : a<23404
      ·
        by_cases s23388 : a<23388
        ·
          exact List.all_eq_true.mp coverRun23372 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23388 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23420 : a<23420
        ·
          exact List.all_eq_true.mp coverRun23404 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23436 : a<23436
          ·
            exact List.all_eq_true.mp coverRun23420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun23436 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23484 : a<23484
      ·
        by_cases s23468 : a<23468
        ·
          exact List.all_eq_true.mp coverRun23452 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23468 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23500 : a<23500
        ·
          exact List.all_eq_true.mp coverRun23484 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23516 : a<23516
          ·
            exact List.all_eq_true.mp coverRun23500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun23516 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
