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
private theorem cornerBlock33838 : (List.range' 33838 2).all checkCoverage=true := indexed_coverage_range 33838 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33840_6989 : (List.range' 6989 6).all (neighborCheck 33840)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33840_6995 : (List.range' 6995 5).all (neighborCheck 33840)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33840_7000 : (List.range' 7000 5).all (neighborCheck 33840)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33840_7005 : (List.range' 7005 5).all (neighborCheck 33840)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33840 : (List.range' 33840 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33840 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 11 10
    (checked_append 6989 6 5 partners33840_6989 partners33840_6995)
    (checked_append 7000 5 5 partners33840_7000 partners33840_7005)))

theorem coverRun33838 : (List.range' 33838 3).all checkCoverage=true :=
  (checked_append 33838 2 1 cornerBlock33838 cornerCoverage33840)
set_option maxRecDepth 20000 in
theorem coverRun33841 : (List.range' 33841 2).all checkCoverage=true := indexed_coverage_range 33841 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33843_6989 : (List.range' 6989 5).all (neighborCheck 33843)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33843_6994 : (List.range' 6994 6).all (neighborCheck 33843)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33843_7000 : (List.range' 7000 5).all (neighborCheck 33843)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33843_7005 : (List.range' 7005 5).all (neighborCheck 33843)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33843 : (List.range' 33843 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33843 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 11 10
    (checked_append 6989 5 6 partners33843_6989 partners33843_6994)
    (checked_append 7000 5 5 partners33843_7000 partners33843_7005)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33844 : (List.range' 33844 1).all checkCoverage=true := indexed_coverage_range 33844 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33843 : (List.range' 33843 2).all checkCoverage=true :=
  (checked_append 33843 1 1 cornerCoverage33843 cornerBlock33844)
set_option maxRecDepth 20000 in
private theorem cornerBlock33845 : (List.range' 33845 1).all checkCoverage=true := indexed_coverage_range 33845 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33846_6989 : (List.range' 6989 5).all (neighborCheck 33846)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33846_6994 : (List.range' 6994 6).all (neighborCheck 33846)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33846_7000 : (List.range' 7000 5).all (neighborCheck 33846)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33846_7005 : (List.range' 7005 5).all (neighborCheck 33846)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33846 : (List.range' 33846 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33846 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 11 10
    (checked_append 6989 5 6 partners33846_6989 partners33846_6994)
    (checked_append 7000 5 5 partners33846_7000 partners33846_7005)))

theorem coverRun33845 : (List.range' 33845 2).all checkCoverage=true :=
  (checked_append 33845 1 1 cornerBlock33845 cornerCoverage33846)
set_option maxRecDepth 20000 in
private theorem partners33847_7509 : (List.range' 7509 6).all (neighborCheck 33847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33847_7515 : (List.range' 7515 5).all (neighborCheck 33847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33847_7520 : (List.range' 7520 2).all (neighborCheck 33847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33847 : (List.range' 33847 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33847 7509 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7509 6 7
    partners33847_7509
    (checked_append 7515 5 2 partners33847_7515 partners33847_7520)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33848 : (List.range' 33848 1).all checkCoverage=true := indexed_coverage_range 33848 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33847 : (List.range' 33847 2).all checkCoverage=true :=
  (checked_append 33847 1 1 cornerCoverage33847 cornerBlock33848)
set_option maxRecDepth 20000 in
private theorem partners33849_6989 : (List.range' 6989 5).all (neighborCheck 33849)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33849_6994 : (List.range' 6994 6).all (neighborCheck 33849)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33849_7000 : (List.range' 7000 5).all (neighborCheck 33849)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33849_7005 : (List.range' 7005 5).all (neighborCheck 33849)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33849 : (List.range' 33849 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33849 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 11 10
    (checked_append 6989 5 6 partners33849_6989 partners33849_6994)
    (checked_append 7000 5 5 partners33849_7000 partners33849_7005)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33850 : (List.range' 33850 1).all checkCoverage=true := indexed_coverage_range 33850 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33849 : (List.range' 33849 2).all checkCoverage=true :=
  (checked_append 33849 1 1 cornerCoverage33849 cornerBlock33850)
set_option maxRecDepth 20000 in
private theorem cornerBlock33851 : (List.range' 33851 1).all checkCoverage=true := indexed_coverage_range 33851 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33852_6989 : (List.range' 6989 5).all (neighborCheck 33852)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33852_6994 : (List.range' 6994 6).all (neighborCheck 33852)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33852_7000 : (List.range' 7000 5).all (neighborCheck 33852)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33852_7005 : (List.range' 7005 5).all (neighborCheck 33852)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33852 : (List.range' 33852 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33852 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 11 10
    (checked_append 6989 5 6 partners33852_6989 partners33852_6994)
    (checked_append 7000 5 5 partners33852_7000 partners33852_7005)))

theorem coverRun33851 : (List.range' 33851 2).all checkCoverage=true :=
  (checked_append 33851 1 1 cornerBlock33851 cornerCoverage33852)
set_option maxRecDepth 20000 in
private theorem partners33853_7250 : (List.range' 7250 6).all (neighborCheck 33853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33853_7256 : (List.range' 7256 5).all (neighborCheck 33853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33853_7261 : (List.range' 7261 5).all (neighborCheck 33853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33853_7266 : (List.range' 7266 2).all (neighborCheck 33853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33853 : (List.range' 33853 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33853 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 11 7
    (checked_append 7250 6 5 partners33853_7250 partners33853_7256)
    (checked_append 7261 5 2 partners33853_7261 partners33853_7266)))

theorem coverRun33853 : (List.range' 33853 1).all checkCoverage=true :=
  cornerCoverage33853
set_option maxRecDepth 20000 in
private theorem partners33854_7509 : (List.range' 7509 6).all (neighborCheck 33854)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33854_7515 : (List.range' 7515 5).all (neighborCheck 33854)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33854_7520 : (List.range' 7520 2).all (neighborCheck 33854)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33854 : (List.range' 33854 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33854 7509 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7509 6 7
    partners33854_7509
    (checked_append 7515 5 2 partners33854_7515 partners33854_7520)))

theorem coverRun33854 : (List.range' 33854 1).all checkCoverage=true :=
  cornerCoverage33854
set_option maxRecDepth 20000 in
private theorem partners33855_6989 : (List.range' 6989 5).all (neighborCheck 33855)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33855_6994 : (List.range' 6994 6).all (neighborCheck 33855)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33855_7000 : (List.range' 7000 5).all (neighborCheck 33855)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33855_7005 : (List.range' 7005 5).all (neighborCheck 33855)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33855 : (List.range' 33855 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33855 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 11 10
    (checked_append 6989 5 6 partners33855_6989 partners33855_6994)
    (checked_append 7000 5 5 partners33855_7000 partners33855_7005)))

theorem coverRun33855 : (List.range' 33855 1).all checkCoverage=true :=
  cornerCoverage33855
set_option maxRecDepth 20000 in
theorem coverRun33856 : (List.range' 33856 2).all checkCoverage=true := indexed_coverage_range 33856 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33858_6989 : (List.range' 6989 5).all (neighborCheck 33858)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33858_6994 : (List.range' 6994 5).all (neighborCheck 33858)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33858_6999 : (List.range' 6999 6).all (neighborCheck 33858)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33858_7005 : (List.range' 7005 5).all (neighborCheck 33858)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33858 : (List.range' 33858 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33858 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 10 11
    (checked_append 6989 5 5 partners33858_6989 partners33858_6994)
    (checked_append 6999 6 5 partners33858_6999 partners33858_7005)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33859 : (List.range' 33859 1).all checkCoverage=true := indexed_coverage_range 33859 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33858 : (List.range' 33858 2).all checkCoverage=true :=
  (checked_append 33858 1 1 cornerCoverage33858 cornerBlock33859)
set_option maxRecDepth 20000 in
private theorem cornerBlock33860 : (List.range' 33860 1).all checkCoverage=true := indexed_coverage_range 33860 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33861_6989 : (List.range' 6989 5).all (neighborCheck 33861)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33861_6994 : (List.range' 6994 5).all (neighborCheck 33861)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33861_6999 : (List.range' 6999 6).all (neighborCheck 33861)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33861_7005 : (List.range' 7005 5).all (neighborCheck 33861)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33861 : (List.range' 33861 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33861 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 10 11
    (checked_append 6989 5 5 partners33861_6989 partners33861_6994)
    (checked_append 6999 6 5 partners33861_6999 partners33861_7005)))

theorem coverRun33860 : (List.range' 33860 2).all checkCoverage=true :=
  (checked_append 33860 1 1 cornerBlock33860 cornerCoverage33861)
set_option maxRecDepth 20000 in
theorem coverRun33862 : (List.range' 33862 2).all checkCoverage=true := indexed_coverage_range 33862 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33864_6989 : (List.range' 6989 5).all (neighborCheck 33864)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33864_6994 : (List.range' 6994 5).all (neighborCheck 33864)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33864_6999 : (List.range' 6999 6).all (neighborCheck 33864)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33864_7005 : (List.range' 7005 5).all (neighborCheck 33864)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33864 : (List.range' 33864 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33864 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 10 11
    (checked_append 6989 5 5 partners33864_6989 partners33864_6994)
    (checked_append 6999 6 5 partners33864_6999 partners33864_7005)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33865 : (List.range' 33865 2).all checkCoverage=true := indexed_coverage_range 33865 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33864 : (List.range' 33864 3).all checkCoverage=true :=
  (checked_append 33864 1 2 cornerCoverage33864 cornerBlock33865)
set_option maxRecDepth 20000 in
private theorem partners33867_6989 : (List.range' 6989 5).all (neighborCheck 33867)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33867_6994 : (List.range' 6994 5).all (neighborCheck 33867)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33867_6999 : (List.range' 6999 6).all (neighborCheck 33867)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33867_7005 : (List.range' 7005 5).all (neighborCheck 33867)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33867 : (List.range' 33867 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33867 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 10 11
    (checked_append 6989 5 5 partners33867_6989 partners33867_6994)
    (checked_append 6999 6 5 partners33867_6999 partners33867_7005)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33868 : (List.range' 33868 2).all checkCoverage=true := indexed_coverage_range 33868 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33867 : (List.range' 33867 3).all checkCoverage=true :=
  (checked_append 33867 1 2 cornerCoverage33867 cornerBlock33868)
theorem coverageStar62_21 (a : Nat) (lo : 33838≤a) (hi : a<33870) : checkCoverage a=true := by
  by_cases s33854 : a<33854
  ·
    by_cases s33847 : a<33847
    ·
      by_cases s33843 : a<33843
      ·
        by_cases s33841 : a<33841
        ·
          exact List.all_eq_true.mp coverRun33838 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33841 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33845 : a<33845
        ·
          exact List.all_eq_true.mp coverRun33843 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33845 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33851 : a<33851
      ·
        by_cases s33849 : a<33849
        ·
          exact List.all_eq_true.mp coverRun33847 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33849 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33853 : a<33853
        ·
          exact List.all_eq_true.mp coverRun33851 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33853 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33860 : a<33860
    ·
      by_cases s33856 : a<33856
      ·
        by_cases s33855 : a<33855
        ·
          exact List.all_eq_true.mp coverRun33854 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33855 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33858 : a<33858
        ·
          exact List.all_eq_true.mp coverRun33856 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33858 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33864 : a<33864
      ·
        by_cases s33862 : a<33862
        ·
          exact List.all_eq_true.mp coverRun33860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33862 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33867 : a<33867
        ·
          exact List.all_eq_true.mp coverRun33864 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33867 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
