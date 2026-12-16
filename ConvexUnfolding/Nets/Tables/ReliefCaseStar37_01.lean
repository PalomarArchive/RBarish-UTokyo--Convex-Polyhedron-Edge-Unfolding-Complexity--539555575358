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
theorem coverRun20160 : (List.range' 20160 16).all checkCoverage=true := indexed_coverage_range 20160 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20176 : (List.range' 20176 16).all checkCoverage=true := indexed_coverage_range 20176 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20192 : (List.range' 20192 16).all checkCoverage=true := indexed_coverage_range 20192 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20208 : (List.range' 20208 16).all checkCoverage=true := indexed_coverage_range 20208 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20224 : (List.range' 20224 16).all checkCoverage=true := indexed_coverage_range 20224 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20240 : (List.range' 20240 16).all checkCoverage=true := indexed_coverage_range 20240 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20256 : (List.range' 20256 16).all checkCoverage=true := indexed_coverage_range 20256 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20272 : (List.range' 20272 16).all checkCoverage=true := indexed_coverage_range 20272 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20288 : (List.range' 20288 16).all checkCoverage=true := indexed_coverage_range 20288 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20304 : (List.range' 20304 16).all checkCoverage=true := indexed_coverage_range 20304 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20320 : (List.range' 20320 10).all checkCoverage=true := indexed_coverage_range 20320 10 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20330_17365 : (List.range' 17365 5).all (neighborCheck 20330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20330_17370 : (List.range' 17370 10).all (neighborCheck 20330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20330_17380 : (List.range' 17380 10).all (neighborCheck 20330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20330_17390 : (List.range' 17390 10).all (neighborCheck 20330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20330_17400 : (List.range' 17400 10).all (neighborCheck 20330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20330_17410 : (List.range' 17410 10).all (neighborCheck 20330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20330_17420 : (List.range' 17420 10).all (neighborCheck 20330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20330_17430 : (List.range' 17430 10).all (neighborCheck 20330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20330_17440 : (List.range' 17440 10).all (neighborCheck 20330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20330_17450 : (List.range' 17450 10).all (neighborCheck 20330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20330 : (List.range' 20330 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20330 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners20330_17365 partners20330_17370)
      (checked_append 17380 10 20
        partners20330_17380
        (checked_append 17390 10 10 partners20330_17390 partners20330_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners20330_17410 partners20330_17420)
      (checked_append 17430 10 20
        partners20330_17430
        (checked_append 17440 10 10 partners20330_17440 partners20330_17450)))))

theorem coverRun20330 : (List.range' 20330 1).all checkCoverage=true :=
  cornerCoverage20330
set_option maxRecDepth 20000 in
theorem coverRun20331 : (List.range' 20331 1).all checkCoverage=true := indexed_coverage_range 20331 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20332_12649 : (List.range' 12649 8).all (neighborCheck 20332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20332_12657 : (List.range' 12657 10).all (neighborCheck 20332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20332_12667 : (List.range' 12667 10).all (neighborCheck 20332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20332_12677 : (List.range' 12677 10).all (neighborCheck 20332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20332_12687 : (List.range' 12687 10).all (neighborCheck 20332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20332_12697 : (List.range' 12697 10).all (neighborCheck 20332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20332_12707 : (List.range' 12707 7).all (neighborCheck 20332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20332 : (List.range' 20332 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20332 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20332_12649
      (checked_append 12657 10 10 partners20332_12657 partners20332_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20332_12677 partners20332_12687)
      (checked_append 12697 10 7 partners20332_12697 partners20332_12707))))

theorem coverRun20332 : (List.range' 20332 1).all checkCoverage=true :=
  cornerCoverage20332
set_option maxRecDepth 20000 in
theorem coverRun20333 : (List.range' 20333 7).all checkCoverage=true := indexed_coverage_range 20333 7 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar37_1 (a : Nat) (lo : 20160≤a) (hi : a<20340) : checkCoverage a=true := by
  by_cases s20272 : a<20272
  ·
    by_cases s20208 : a<20208
    ·
      by_cases s20176 : a<20176
      ·
        exact List.all_eq_true.mp coverRun20160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20192 : a<20192
        ·
          exact List.all_eq_true.mp coverRun20176 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20240 : a<20240
      ·
        by_cases s20224 : a<20224
        ·
          exact List.all_eq_true.mp coverRun20208 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20224 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20256 : a<20256
        ·
          exact List.all_eq_true.mp coverRun20240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20256 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s20330 : a<20330
    ·
      by_cases s20304 : a<20304
      ·
        by_cases s20288 : a<20288
        ·
          exact List.all_eq_true.mp coverRun20272 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20320 : a<20320
        ·
          exact List.all_eq_true.mp coverRun20304 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20332 : a<20332
      ·
        by_cases s20331 : a<20331
        ·
          exact List.all_eq_true.mp coverRun20330 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20331 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20333 : a<20333
        ·
          exact List.all_eq_true.mp coverRun20332 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20333 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
