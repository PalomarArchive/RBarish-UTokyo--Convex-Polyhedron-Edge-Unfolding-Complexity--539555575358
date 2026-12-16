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
private theorem partners23325_1681 : (List.range' 1681 23).all (neighborCheck 23325)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23325_1704 : (List.range' 1704 5).all (neighborCheck 23325)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23325_1709 : (List.range' 1709 5).all (neighborCheck 23325)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23325_1714 : (List.range' 1714 5).all (neighborCheck 23325)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23325_1719 : (List.range' 1719 5).all (neighborCheck 23325)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23325_1724 : (List.range' 1724 5).all (neighborCheck 23325)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23325_1729 : (List.range' 1729 5).all (neighborCheck 23325)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23325_1734 : (List.range' 1734 5).all (neighborCheck 23325)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23325_1739 : (List.range' 1739 5).all (neighborCheck 23325)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23325_1744 : (List.range' 1744 21).all (neighborCheck 23325)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23325 : (List.range' 23325 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23325 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23325_1681 partners23325_1704)
      (checked_append 1709 5 10
        partners23325_1709
        (checked_append 1714 5 5 partners23325_1714 partners23325_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23325_1724 partners23325_1729)
      (checked_append 1734 5 26
        partners23325_1734
        (checked_append 1739 5 21 partners23325_1739 partners23325_1744)))))

theorem coverRun23325 : (List.range' 23325 1).all checkCoverage=true :=
  cornerCoverage23325
set_option maxRecDepth 20000 in
theorem coverRun23326 : (List.range' 23326 2).all checkCoverage=true := indexed_coverage_range 23326 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23328_1681 : (List.range' 1681 23).all (neighborCheck 23328)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23328_1704 : (List.range' 1704 5).all (neighborCheck 23328)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23328_1709 : (List.range' 1709 5).all (neighborCheck 23328)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23328_1714 : (List.range' 1714 5).all (neighborCheck 23328)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23328_1719 : (List.range' 1719 5).all (neighborCheck 23328)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23328_1724 : (List.range' 1724 5).all (neighborCheck 23328)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23328_1729 : (List.range' 1729 5).all (neighborCheck 23328)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23328_1734 : (List.range' 1734 5).all (neighborCheck 23328)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23328_1739 : (List.range' 1739 5).all (neighborCheck 23328)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23328_1744 : (List.range' 1744 21).all (neighborCheck 23328)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23328 : (List.range' 23328 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23328 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23328_1681 partners23328_1704)
      (checked_append 1709 5 10
        partners23328_1709
        (checked_append 1714 5 5 partners23328_1714 partners23328_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23328_1724 partners23328_1729)
      (checked_append 1734 5 26
        partners23328_1734
        (checked_append 1739 5 21 partners23328_1739 partners23328_1744)))))

theorem coverRun23328 : (List.range' 23328 1).all checkCoverage=true :=
  cornerCoverage23328
set_option maxRecDepth 20000 in
theorem coverRun23329 : (List.range' 23329 2).all checkCoverage=true := indexed_coverage_range 23329 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23331_1681 : (List.range' 1681 23).all (neighborCheck 23331)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23331_1704 : (List.range' 1704 5).all (neighborCheck 23331)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23331_1709 : (List.range' 1709 5).all (neighborCheck 23331)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23331_1714 : (List.range' 1714 5).all (neighborCheck 23331)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23331_1719 : (List.range' 1719 5).all (neighborCheck 23331)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23331_1724 : (List.range' 1724 5).all (neighborCheck 23331)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23331_1729 : (List.range' 1729 5).all (neighborCheck 23331)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23331_1734 : (List.range' 1734 5).all (neighborCheck 23331)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23331_1739 : (List.range' 1739 5).all (neighborCheck 23331)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23331_1744 : (List.range' 1744 21).all (neighborCheck 23331)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23331 : (List.range' 23331 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23331 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23331_1681 partners23331_1704)
      (checked_append 1709 5 10
        partners23331_1709
        (checked_append 1714 5 5 partners23331_1714 partners23331_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23331_1724 partners23331_1729)
      (checked_append 1734 5 26
        partners23331_1734
        (checked_append 1739 5 21 partners23331_1739 partners23331_1744)))))

theorem coverRun23331 : (List.range' 23331 1).all checkCoverage=true :=
  cornerCoverage23331
set_option maxRecDepth 20000 in
theorem coverRun23332 : (List.range' 23332 2).all checkCoverage=true := indexed_coverage_range 23332 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23334_1681 : (List.range' 1681 23).all (neighborCheck 23334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23334_1704 : (List.range' 1704 5).all (neighborCheck 23334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23334_1709 : (List.range' 1709 5).all (neighborCheck 23334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23334_1714 : (List.range' 1714 5).all (neighborCheck 23334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23334_1719 : (List.range' 1719 5).all (neighborCheck 23334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23334_1724 : (List.range' 1724 5).all (neighborCheck 23334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23334_1729 : (List.range' 1729 5).all (neighborCheck 23334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23334_1734 : (List.range' 1734 5).all (neighborCheck 23334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23334_1739 : (List.range' 1739 5).all (neighborCheck 23334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23334_1744 : (List.range' 1744 21).all (neighborCheck 23334)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23334 : (List.range' 23334 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23334 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23334_1681 partners23334_1704)
      (checked_append 1709 5 10
        partners23334_1709
        (checked_append 1714 5 5 partners23334_1714 partners23334_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23334_1724 partners23334_1729)
      (checked_append 1734 5 26
        partners23334_1734
        (checked_append 1739 5 21 partners23334_1739 partners23334_1744)))))

theorem coverRun23334 : (List.range' 23334 1).all checkCoverage=true :=
  cornerCoverage23334
set_option maxRecDepth 20000 in
theorem coverRun23335 : (List.range' 23335 2).all checkCoverage=true := indexed_coverage_range 23335 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23337_1681 : (List.range' 1681 23).all (neighborCheck 23337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23337_1704 : (List.range' 1704 5).all (neighborCheck 23337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23337_1709 : (List.range' 1709 5).all (neighborCheck 23337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23337_1714 : (List.range' 1714 5).all (neighborCheck 23337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23337_1719 : (List.range' 1719 5).all (neighborCheck 23337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23337_1724 : (List.range' 1724 5).all (neighborCheck 23337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23337_1729 : (List.range' 1729 5).all (neighborCheck 23337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23337_1734 : (List.range' 1734 5).all (neighborCheck 23337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23337_1739 : (List.range' 1739 5).all (neighborCheck 23337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23337_1744 : (List.range' 1744 21).all (neighborCheck 23337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23337 : (List.range' 23337 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23337 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23337_1681 partners23337_1704)
      (checked_append 1709 5 10
        partners23337_1709
        (checked_append 1714 5 5 partners23337_1714 partners23337_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23337_1724 partners23337_1729)
      (checked_append 1734 5 26
        partners23337_1734
        (checked_append 1739 5 21 partners23337_1739 partners23337_1744)))))

theorem coverRun23337 : (List.range' 23337 1).all checkCoverage=true :=
  cornerCoverage23337
set_option maxRecDepth 20000 in
theorem coverRun23338 : (List.range' 23338 2).all checkCoverage=true := indexed_coverage_range 23338 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23340_1681 : (List.range' 1681 23).all (neighborCheck 23340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23340_1704 : (List.range' 1704 5).all (neighborCheck 23340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23340_1709 : (List.range' 1709 5).all (neighborCheck 23340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23340_1714 : (List.range' 1714 5).all (neighborCheck 23340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23340_1719 : (List.range' 1719 5).all (neighborCheck 23340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23340_1724 : (List.range' 1724 5).all (neighborCheck 23340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23340_1729 : (List.range' 1729 5).all (neighborCheck 23340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23340_1734 : (List.range' 1734 5).all (neighborCheck 23340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23340_1739 : (List.range' 1739 5).all (neighborCheck 23340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23340_1744 : (List.range' 1744 21).all (neighborCheck 23340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23340 : (List.range' 23340 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23340 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23340_1681 partners23340_1704)
      (checked_append 1709 5 10
        partners23340_1709
        (checked_append 1714 5 5 partners23340_1714 partners23340_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23340_1724 partners23340_1729)
      (checked_append 1734 5 26
        partners23340_1734
        (checked_append 1739 5 21 partners23340_1739 partners23340_1744)))))

theorem coverRun23340 : (List.range' 23340 1).all checkCoverage=true :=
  cornerCoverage23340
set_option maxRecDepth 20000 in
theorem coverRun23341 : (List.range' 23341 2).all checkCoverage=true := indexed_coverage_range 23341 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar43_1 (a : Nat) (lo : 23325≤a) (hi : a<23343) : checkCoverage a=true := by
  by_cases s23334 : a<23334
  ·
    by_cases s23329 : a<23329
    ·
      by_cases s23326 : a<23326
      ·
        exact List.all_eq_true.mp coverRun23325 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23328 : a<23328
        ·
          exact List.all_eq_true.mp coverRun23326 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23328 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23331 : a<23331
      ·
        exact List.all_eq_true.mp coverRun23329 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23332 : a<23332
        ·
          exact List.all_eq_true.mp coverRun23331 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23332 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s23338 : a<23338
    ·
      by_cases s23335 : a<23335
      ·
        exact List.all_eq_true.mp coverRun23334 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23337 : a<23337
        ·
          exact List.all_eq_true.mp coverRun23335 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23337 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23340 : a<23340
      ·
        exact List.all_eq_true.mp coverRun23338 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23341 : a<23341
        ·
          exact List.all_eq_true.mp coverRun23340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23341 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
