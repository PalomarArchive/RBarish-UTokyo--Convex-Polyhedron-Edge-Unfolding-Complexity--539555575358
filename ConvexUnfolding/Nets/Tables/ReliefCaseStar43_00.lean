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
theorem coverRun23220 : (List.range' 23220 16).all checkCoverage=true := indexed_coverage_range 23220 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23236 : (List.range' 23236 16).all checkCoverage=true := indexed_coverage_range 23236 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23252 : (List.range' 23252 3).all checkCoverage=true := indexed_coverage_range 23252 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23255_1681 : (List.range' 1681 23).all (neighborCheck 23255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23255_1704 : (List.range' 1704 5).all (neighborCheck 23255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23255_1709 : (List.range' 1709 5).all (neighborCheck 23255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23255_1714 : (List.range' 1714 5).all (neighborCheck 23255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23255_1719 : (List.range' 1719 5).all (neighborCheck 23255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23255_1724 : (List.range' 1724 5).all (neighborCheck 23255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23255_1729 : (List.range' 1729 5).all (neighborCheck 23255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23255_1734 : (List.range' 1734 5).all (neighborCheck 23255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23255_1739 : (List.range' 1739 5).all (neighborCheck 23255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23255_1744 : (List.range' 1744 21).all (neighborCheck 23255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23255 : (List.range' 23255 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23255 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23255_1681 partners23255_1704)
      (checked_append 1709 5 10
        partners23255_1709
        (checked_append 1714 5 5 partners23255_1714 partners23255_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23255_1724 partners23255_1729)
      (checked_append 1734 5 26
        partners23255_1734
        (checked_append 1739 5 21 partners23255_1739 partners23255_1744)))))

theorem coverRun23255 : (List.range' 23255 1).all checkCoverage=true :=
  cornerCoverage23255
set_option maxRecDepth 20000 in
theorem coverRun23256 : (List.range' 23256 16).all checkCoverage=true := indexed_coverage_range 23256 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23272 : (List.range' 23272 3).all checkCoverage=true := indexed_coverage_range 23272 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23275_1681 : (List.range' 1681 23).all (neighborCheck 23275)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23275_1704 : (List.range' 1704 5).all (neighborCheck 23275)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23275_1709 : (List.range' 1709 5).all (neighborCheck 23275)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23275_1714 : (List.range' 1714 5).all (neighborCheck 23275)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23275_1719 : (List.range' 1719 5).all (neighborCheck 23275)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23275_1724 : (List.range' 1724 5).all (neighborCheck 23275)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23275_1729 : (List.range' 1729 5).all (neighborCheck 23275)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23275_1734 : (List.range' 1734 5).all (neighborCheck 23275)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23275_1739 : (List.range' 1739 5).all (neighborCheck 23275)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23275_1744 : (List.range' 1744 21).all (neighborCheck 23275)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23275 : (List.range' 23275 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23275 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23275_1681 partners23275_1704)
      (checked_append 1709 5 10
        partners23275_1709
        (checked_append 1714 5 5 partners23275_1714 partners23275_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23275_1724 partners23275_1729)
      (checked_append 1734 5 26
        partners23275_1734
        (checked_append 1739 5 21 partners23275_1739 partners23275_1744)))))

theorem coverRun23275 : (List.range' 23275 1).all checkCoverage=true :=
  cornerCoverage23275
set_option maxRecDepth 20000 in
theorem coverRun23276 : (List.range' 23276 16).all checkCoverage=true := indexed_coverage_range 23276 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23292 : (List.range' 23292 16).all checkCoverage=true := indexed_coverage_range 23292 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23308 : (List.range' 23308 5).all checkCoverage=true := indexed_coverage_range 23308 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23313_1681 : (List.range' 1681 23).all (neighborCheck 23313)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23313_1704 : (List.range' 1704 5).all (neighborCheck 23313)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23313_1709 : (List.range' 1709 5).all (neighborCheck 23313)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23313_1714 : (List.range' 1714 5).all (neighborCheck 23313)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23313_1719 : (List.range' 1719 5).all (neighborCheck 23313)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23313_1724 : (List.range' 1724 5).all (neighborCheck 23313)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23313_1729 : (List.range' 1729 5).all (neighborCheck 23313)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23313_1734 : (List.range' 1734 5).all (neighborCheck 23313)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23313_1739 : (List.range' 1739 5).all (neighborCheck 23313)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23313_1744 : (List.range' 1744 21).all (neighborCheck 23313)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23313 : (List.range' 23313 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23313 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23313_1681 partners23313_1704)
      (checked_append 1709 5 10
        partners23313_1709
        (checked_append 1714 5 5 partners23313_1714 partners23313_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23313_1724 partners23313_1729)
      (checked_append 1734 5 26
        partners23313_1734
        (checked_append 1739 5 21 partners23313_1739 partners23313_1744)))))

theorem coverRun23313 : (List.range' 23313 1).all checkCoverage=true :=
  cornerCoverage23313
set_option maxRecDepth 20000 in
theorem coverRun23314 : (List.range' 23314 2).all checkCoverage=true := indexed_coverage_range 23314 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23316_1681 : (List.range' 1681 23).all (neighborCheck 23316)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23316_1704 : (List.range' 1704 5).all (neighborCheck 23316)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23316_1709 : (List.range' 1709 5).all (neighborCheck 23316)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23316_1714 : (List.range' 1714 5).all (neighborCheck 23316)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23316_1719 : (List.range' 1719 5).all (neighborCheck 23316)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23316_1724 : (List.range' 1724 5).all (neighborCheck 23316)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23316_1729 : (List.range' 1729 5).all (neighborCheck 23316)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23316_1734 : (List.range' 1734 5).all (neighborCheck 23316)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23316_1739 : (List.range' 1739 5).all (neighborCheck 23316)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23316_1744 : (List.range' 1744 21).all (neighborCheck 23316)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23316 : (List.range' 23316 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23316 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23316_1681 partners23316_1704)
      (checked_append 1709 5 10
        partners23316_1709
        (checked_append 1714 5 5 partners23316_1714 partners23316_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23316_1724 partners23316_1729)
      (checked_append 1734 5 26
        partners23316_1734
        (checked_append 1739 5 21 partners23316_1739 partners23316_1744)))))

theorem coverRun23316 : (List.range' 23316 1).all checkCoverage=true :=
  cornerCoverage23316
set_option maxRecDepth 20000 in
theorem coverRun23317 : (List.range' 23317 2).all checkCoverage=true := indexed_coverage_range 23317 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23319_1681 : (List.range' 1681 23).all (neighborCheck 23319)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23319_1704 : (List.range' 1704 5).all (neighborCheck 23319)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23319_1709 : (List.range' 1709 5).all (neighborCheck 23319)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23319_1714 : (List.range' 1714 5).all (neighborCheck 23319)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23319_1719 : (List.range' 1719 5).all (neighborCheck 23319)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23319_1724 : (List.range' 1724 5).all (neighborCheck 23319)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23319_1729 : (List.range' 1729 5).all (neighborCheck 23319)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23319_1734 : (List.range' 1734 5).all (neighborCheck 23319)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23319_1739 : (List.range' 1739 5).all (neighborCheck 23319)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23319_1744 : (List.range' 1744 21).all (neighborCheck 23319)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23319 : (List.range' 23319 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23319 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23319_1681 partners23319_1704)
      (checked_append 1709 5 10
        partners23319_1709
        (checked_append 1714 5 5 partners23319_1714 partners23319_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23319_1724 partners23319_1729)
      (checked_append 1734 5 26
        partners23319_1734
        (checked_append 1739 5 21 partners23319_1739 partners23319_1744)))))

theorem coverRun23319 : (List.range' 23319 1).all checkCoverage=true :=
  cornerCoverage23319
set_option maxRecDepth 20000 in
theorem coverRun23320 : (List.range' 23320 2).all checkCoverage=true := indexed_coverage_range 23320 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23322_1681 : (List.range' 1681 23).all (neighborCheck 23322)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23322_1704 : (List.range' 1704 5).all (neighborCheck 23322)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23322_1709 : (List.range' 1709 5).all (neighborCheck 23322)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23322_1714 : (List.range' 1714 5).all (neighborCheck 23322)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23322_1719 : (List.range' 1719 5).all (neighborCheck 23322)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23322_1724 : (List.range' 1724 5).all (neighborCheck 23322)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23322_1729 : (List.range' 1729 5).all (neighborCheck 23322)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23322_1734 : (List.range' 1734 5).all (neighborCheck 23322)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23322_1739 : (List.range' 1739 5).all (neighborCheck 23322)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23322_1744 : (List.range' 1744 21).all (neighborCheck 23322)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23322 : (List.range' 23322 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23322 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23322_1681 partners23322_1704)
      (checked_append 1709 5 10
        partners23322_1709
        (checked_append 1714 5 5 partners23322_1714 partners23322_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23322_1724 partners23322_1729)
      (checked_append 1734 5 26
        partners23322_1734
        (checked_append 1739 5 21 partners23322_1739 partners23322_1744)))))

theorem coverRun23322 : (List.range' 23322 1).all checkCoverage=true :=
  cornerCoverage23322
set_option maxRecDepth 20000 in
theorem coverRun23323 : (List.range' 23323 2).all checkCoverage=true := indexed_coverage_range 23323 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar43_0 (a : Nat) (lo : 23220≤a) (hi : a<23325) : checkCoverage a=true := by
  by_cases s23308 : a<23308
  ·
    by_cases s23256 : a<23256
    ·
      by_cases s23252 : a<23252
      ·
        by_cases s23236 : a<23236
        ·
          exact List.all_eq_true.mp coverRun23220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23236 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23255 : a<23255
        ·
          exact List.all_eq_true.mp coverRun23252 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23255 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23275 : a<23275
      ·
        by_cases s23272 : a<23272
        ·
          exact List.all_eq_true.mp coverRun23256 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23272 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23276 : a<23276
        ·
          exact List.all_eq_true.mp coverRun23275 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23292 : a<23292
          ·
            exact List.all_eq_true.mp coverRun23276 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun23292 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s23317 : a<23317
    ·
      by_cases s23314 : a<23314
      ·
        by_cases s23313 : a<23313
        ·
          exact List.all_eq_true.mp coverRun23308 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23313 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23316 : a<23316
        ·
          exact List.all_eq_true.mp coverRun23314 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23316 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23320 : a<23320
      ·
        by_cases s23319 : a<23319
        ·
          exact List.all_eq_true.mp coverRun23317 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23319 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23322 : a<23322
        ·
          exact List.all_eq_true.mp coverRun23320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23323 : a<23323
          ·
            exact List.all_eq_true.mp coverRun23322 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun23323 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
