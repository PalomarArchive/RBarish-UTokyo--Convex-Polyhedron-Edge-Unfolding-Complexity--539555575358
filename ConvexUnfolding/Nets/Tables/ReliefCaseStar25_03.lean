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
private theorem partners13761_17287 : (List.range' 17287 5).all (neighborCheck 13761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13761_17292 : (List.range' 17292 5).all (neighborCheck 13761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13761_17297 : (List.range' 17297 5).all (neighborCheck 13761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13761_17302 : (List.range' 17302 9).all (neighborCheck 13761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13761_17311 : (List.range' 17311 10).all (neighborCheck 13761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13761_17321 : (List.range' 17321 10).all (neighborCheck 13761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13761_17331 : (List.range' 17331 10).all (neighborCheck 13761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13761_17341 : (List.range' 17341 10).all (neighborCheck 13761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13761_17351 : (List.range' 17351 10).all (neighborCheck 13761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13761_17361 : (List.range' 17361 4).all (neighborCheck 13761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13761 : (List.range' 13761 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13761 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13761_17287 partners13761_17292)
      (checked_append 17297 5 19
        partners13761_17297
        (checked_append 17302 9 10 partners13761_17302 partners13761_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13761_17321 partners13761_17331)
      (checked_append 17341 10 14
        partners13761_17341
        (checked_append 17351 10 4 partners13761_17351 partners13761_17361)))))

theorem coverRun13761 : (List.range' 13761 1).all checkCoverage=true :=
  cornerCoverage13761
set_option maxRecDepth 20000 in
theorem coverRun13762 : (List.range' 13762 2).all checkCoverage=true := indexed_coverage_range 13762 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13764_17287 : (List.range' 17287 5).all (neighborCheck 13764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13764_17292 : (List.range' 17292 5).all (neighborCheck 13764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13764_17297 : (List.range' 17297 5).all (neighborCheck 13764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13764_17302 : (List.range' 17302 9).all (neighborCheck 13764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13764_17311 : (List.range' 17311 10).all (neighborCheck 13764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13764_17321 : (List.range' 17321 10).all (neighborCheck 13764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13764_17331 : (List.range' 17331 10).all (neighborCheck 13764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13764_17341 : (List.range' 17341 10).all (neighborCheck 13764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13764_17351 : (List.range' 17351 10).all (neighborCheck 13764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13764_17361 : (List.range' 17361 4).all (neighborCheck 13764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13764 : (List.range' 13764 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13764 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13764_17287 partners13764_17292)
      (checked_append 17297 5 19
        partners13764_17297
        (checked_append 17302 9 10 partners13764_17302 partners13764_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13764_17321 partners13764_17331)
      (checked_append 17341 10 14
        partners13764_17341
        (checked_append 17351 10 4 partners13764_17351 partners13764_17361)))))

theorem coverRun13764 : (List.range' 13764 1).all checkCoverage=true :=
  cornerCoverage13764
set_option maxRecDepth 20000 in
theorem coverRun13765 : (List.range' 13765 16).all checkCoverage=true := indexed_coverage_range 13765 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13781 : (List.range' 13781 16).all checkCoverage=true := indexed_coverage_range 13781 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13797 : (List.range' 13797 16).all checkCoverage=true := indexed_coverage_range 13797 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13813 : (List.range' 13813 16).all checkCoverage=true := indexed_coverage_range 13813 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13829 : (List.range' 13829 16).all checkCoverage=true := indexed_coverage_range 13829 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13845 : (List.range' 13845 16).all checkCoverage=true := indexed_coverage_range 13845 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13861 : (List.range' 13861 16).all checkCoverage=true := indexed_coverage_range 13861 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13877 : (List.range' 13877 16).all checkCoverage=true := indexed_coverage_range 13877 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13893 : (List.range' 13893 16).all checkCoverage=true := indexed_coverage_range 13893 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13909 : (List.range' 13909 16).all checkCoverage=true := indexed_coverage_range 13909 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13925 : (List.range' 13925 16).all checkCoverage=true := indexed_coverage_range 13925 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar25_3 (a : Nat) (lo : 13761≤a) (hi : a<13941) : checkCoverage a=true := by
  by_cases s13829 : a<13829
  ·
    by_cases s13765 : a<13765
    ·
      by_cases s13762 : a<13762
      ·
        exact List.all_eq_true.mp coverRun13761 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13764 : a<13764
        ·
          exact List.all_eq_true.mp coverRun13762 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13797 : a<13797
      ·
        by_cases s13781 : a<13781
        ·
          exact List.all_eq_true.mp coverRun13765 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13781 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13813 : a<13813
        ·
          exact List.all_eq_true.mp coverRun13797 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13813 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13877 : a<13877
    ·
      by_cases s13845 : a<13845
      ·
        exact List.all_eq_true.mp coverRun13829 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13861 : a<13861
        ·
          exact List.all_eq_true.mp coverRun13845 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13861 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13909 : a<13909
      ·
        by_cases s13893 : a<13893
        ·
          exact List.all_eq_true.mp coverRun13877 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13893 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13925 : a<13925
        ·
          exact List.all_eq_true.mp coverRun13909 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13925 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
