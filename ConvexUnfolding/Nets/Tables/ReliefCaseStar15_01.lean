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
theorem coverRun8280 : (List.range' 8280 16).all checkCoverage=true := indexed_coverage_range 8280 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8296 : (List.range' 8296 16).all checkCoverage=true := indexed_coverage_range 8296 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8312 : (List.range' 8312 2).all checkCoverage=true := indexed_coverage_range 8312 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8314_17287 : (List.range' 17287 5).all (neighborCheck 8314)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8314_17292 : (List.range' 17292 5).all (neighborCheck 8314)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8314_17297 : (List.range' 17297 5).all (neighborCheck 8314)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8314_17302 : (List.range' 17302 10).all (neighborCheck 8314)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8314_17312 : (List.range' 17312 10).all (neighborCheck 8314)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8314_17322 : (List.range' 17322 10).all (neighborCheck 8314)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8314_17332 : (List.range' 17332 10).all (neighborCheck 8314)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8314_17342 : (List.range' 17342 10).all (neighborCheck 8314)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8314_17352 : (List.range' 17352 10).all (neighborCheck 8314)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8314_17362 : (List.range' 17362 3).all (neighborCheck 8314)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8314 : (List.range' 8314 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8314 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8314_17287 partners8314_17292)
      (checked_append 17297 5 20
        partners8314_17297
        (checked_append 17302 10 10 partners8314_17302 partners8314_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8314_17322 partners8314_17332)
      (checked_append 17342 10 13
        partners8314_17342
        (checked_append 17352 10 3 partners8314_17352 partners8314_17362)))))

theorem coverRun8314 : (List.range' 8314 1).all checkCoverage=true :=
  cornerCoverage8314
set_option maxRecDepth 20000 in
theorem coverRun8315 : (List.range' 8315 3).all checkCoverage=true := indexed_coverage_range 8315 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8318_12714 : (List.range' 12714 5).all (neighborCheck 8318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8318_12719 : (List.range' 12719 5).all (neighborCheck 8318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8318_12724 : (List.range' 12724 5).all (neighborCheck 8318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8318_12729 : (List.range' 12729 5).all (neighborCheck 8318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8318_12734 : (List.range' 12734 5).all (neighborCheck 8318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8318_12739 : (List.range' 12739 5).all (neighborCheck 8318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8318_12744 : (List.range' 12744 5).all (neighborCheck 8318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8318_12749 : (List.range' 12749 10).all (neighborCheck 8318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8318_12759 : (List.range' 12759 10).all (neighborCheck 8318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8318_12769 : (List.range' 12769 10).all (neighborCheck 8318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8318_12779 : (List.range' 12779 10).all (neighborCheck 8318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8318_12789 : (List.range' 12789 10).all (neighborCheck 8318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8318_12799 : (List.range' 12799 10).all (neighborCheck 8318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8318_12809 : (List.range' 12809 10).all (neighborCheck 8318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8318_12819 : (List.range' 12819 8).all (neighborCheck 8318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8318 : (List.range' 8318 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8318 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8318_12714
        (checked_append 12719 5 5 partners8318_12719 partners8318_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8318_12729 partners8318_12734)
        (checked_append 12739 5 5 partners8318_12739 partners8318_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8318_12749 partners8318_12759)
        (checked_append 12769 10 10 partners8318_12769 partners8318_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8318_12789 partners8318_12799)
        (checked_append 12809 10 8 partners8318_12809 partners8318_12819)))))

theorem coverRun8318 : (List.range' 8318 1).all checkCoverage=true :=
  cornerCoverage8318
set_option maxRecDepth 20000 in
theorem coverRun8319 : (List.range' 8319 16).all checkCoverage=true := indexed_coverage_range 8319 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8335 : (List.range' 8335 2).all checkCoverage=true := indexed_coverage_range 8335 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8337_17287 : (List.range' 17287 5).all (neighborCheck 8337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8337_17292 : (List.range' 17292 5).all (neighborCheck 8337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8337_17297 : (List.range' 17297 5).all (neighborCheck 8337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8337_17302 : (List.range' 17302 10).all (neighborCheck 8337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8337_17312 : (List.range' 17312 10).all (neighborCheck 8337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8337_17322 : (List.range' 17322 10).all (neighborCheck 8337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8337_17332 : (List.range' 17332 10).all (neighborCheck 8337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8337_17342 : (List.range' 17342 10).all (neighborCheck 8337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8337_17352 : (List.range' 17352 10).all (neighborCheck 8337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8337_17362 : (List.range' 17362 3).all (neighborCheck 8337)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8337 : (List.range' 8337 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8337 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8337_17287 partners8337_17292)
      (checked_append 17297 5 20
        partners8337_17297
        (checked_append 17302 10 10 partners8337_17302 partners8337_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8337_17322 partners8337_17332)
      (checked_append 17342 10 13
        partners8337_17342
        (checked_append 17352 10 3 partners8337_17352 partners8337_17362)))))

theorem coverRun8337 : (List.range' 8337 1).all checkCoverage=true :=
  cornerCoverage8337
set_option maxRecDepth 20000 in
private theorem partners8338_12714 : (List.range' 12714 5).all (neighborCheck 8338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8338_12719 : (List.range' 12719 5).all (neighborCheck 8338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8338_12724 : (List.range' 12724 5).all (neighborCheck 8338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8338_12729 : (List.range' 12729 5).all (neighborCheck 8338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8338_12734 : (List.range' 12734 5).all (neighborCheck 8338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8338_12739 : (List.range' 12739 5).all (neighborCheck 8338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8338_12744 : (List.range' 12744 5).all (neighborCheck 8338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8338_12749 : (List.range' 12749 10).all (neighborCheck 8338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8338_12759 : (List.range' 12759 10).all (neighborCheck 8338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8338_12769 : (List.range' 12769 10).all (neighborCheck 8338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8338_12779 : (List.range' 12779 10).all (neighborCheck 8338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8338_12789 : (List.range' 12789 10).all (neighborCheck 8338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8338_12799 : (List.range' 12799 10).all (neighborCheck 8338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8338_12809 : (List.range' 12809 10).all (neighborCheck 8338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8338_12819 : (List.range' 12819 8).all (neighborCheck 8338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8338 : (List.range' 8338 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8338 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8338_12714
        (checked_append 12719 5 5 partners8338_12719 partners8338_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8338_12729 partners8338_12734)
        (checked_append 12739 5 5 partners8338_12739 partners8338_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8338_12749 partners8338_12759)
        (checked_append 12769 10 10 partners8338_12769 partners8338_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8338_12789 partners8338_12799)
        (checked_append 12809 10 8 partners8338_12809 partners8338_12819)))))

theorem coverRun8338 : (List.range' 8338 1).all checkCoverage=true :=
  cornerCoverage8338
set_option maxRecDepth 20000 in
theorem coverRun8339 : (List.range' 8339 1).all checkCoverage=true := indexed_coverage_range 8339 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8340_17287 : (List.range' 17287 5).all (neighborCheck 8340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8340_17292 : (List.range' 17292 5).all (neighborCheck 8340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8340_17297 : (List.range' 17297 5).all (neighborCheck 8340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8340_17302 : (List.range' 17302 10).all (neighborCheck 8340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8340_17312 : (List.range' 17312 10).all (neighborCheck 8340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8340_17322 : (List.range' 17322 10).all (neighborCheck 8340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8340_17332 : (List.range' 17332 10).all (neighborCheck 8340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8340_17342 : (List.range' 17342 10).all (neighborCheck 8340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8340_17352 : (List.range' 17352 10).all (neighborCheck 8340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8340_17362 : (List.range' 17362 3).all (neighborCheck 8340)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8340 : (List.range' 8340 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8340 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8340_17287 partners8340_17292)
      (checked_append 17297 5 20
        partners8340_17297
        (checked_append 17302 10 10 partners8340_17302 partners8340_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8340_17322 partners8340_17332)
      (checked_append 17342 10 13
        partners8340_17342
        (checked_append 17352 10 3 partners8340_17352 partners8340_17362)))))

theorem coverRun8340 : (List.range' 8340 1).all checkCoverage=true :=
  cornerCoverage8340
set_option maxRecDepth 20000 in
theorem coverRun8341 : (List.range' 8341 2).all checkCoverage=true := indexed_coverage_range 8341 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar15_1 (a : Nat) (lo : 8280≤a) (hi : a<8343) : checkCoverage a=true := by
  by_cases s8319 : a<8319
  ·
    by_cases s8314 : a<8314
    ·
      by_cases s8296 : a<8296
      ·
        exact List.all_eq_true.mp coverRun8280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8312 : a<8312
        ·
          exact List.all_eq_true.mp coverRun8296 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8315 : a<8315
      ·
        exact List.all_eq_true.mp coverRun8314 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8318 : a<8318
        ·
          exact List.all_eq_true.mp coverRun8315 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8318 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8338 : a<8338
    ·
      by_cases s8335 : a<8335
      ·
        exact List.all_eq_true.mp coverRun8319 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8337 : a<8337
        ·
          exact List.all_eq_true.mp coverRun8335 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8337 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8340 : a<8340
      ·
        by_cases s8339 : a<8339
        ·
          exact List.all_eq_true.mp coverRun8338 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8339 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8341 : a<8341
        ·
          exact List.all_eq_true.mp coverRun8340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8341 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
