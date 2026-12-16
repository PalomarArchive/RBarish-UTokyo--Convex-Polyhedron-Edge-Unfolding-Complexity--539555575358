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
private theorem partners33018_14750 : (List.range' 14750 5).all (neighborCheck 33018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33018_14755 : (List.range' 14755 5).all (neighborCheck 33018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33018_14760 : (List.range' 14760 6).all (neighborCheck 33018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33018_14766 : (List.range' 14766 5).all (neighborCheck 33018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33018 : (List.range' 33018 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33018 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 10 11
    (checked_append 14750 5 5 partners33018_14750 partners33018_14755)
    (checked_append 14760 6 5 partners33018_14760 partners33018_14766)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33019 : (List.range' 33019 1).all checkCoverage=true := indexed_coverage_range 33019 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33018 : (List.range' 33018 2).all checkCoverage=true :=
  (checked_append 33018 1 1 cornerCoverage33018 cornerBlock33019)
set_option maxRecDepth 20000 in
private theorem cornerBlock33020 : (List.range' 33020 1).all checkCoverage=true := indexed_coverage_range 33020 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33021_14750 : (List.range' 14750 5).all (neighborCheck 33021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33021_14755 : (List.range' 14755 5).all (neighborCheck 33021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33021_14760 : (List.range' 14760 6).all (neighborCheck 33021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33021_14766 : (List.range' 14766 5).all (neighborCheck 33021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33021 : (List.range' 33021 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33021 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 10 11
    (checked_append 14750 5 5 partners33021_14750 partners33021_14755)
    (checked_append 14760 6 5 partners33021_14760 partners33021_14766)))

theorem coverRun33020 : (List.range' 33020 2).all checkCoverage=true :=
  (checked_append 33020 1 1 cornerBlock33020 cornerCoverage33021)
set_option maxRecDepth 20000 in
theorem coverRun33022 : (List.range' 33022 2).all checkCoverage=true := indexed_coverage_range 33022 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33024_14750 : (List.range' 14750 5).all (neighborCheck 33024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33024_14755 : (List.range' 14755 5).all (neighborCheck 33024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33024_14760 : (List.range' 14760 6).all (neighborCheck 33024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33024_14766 : (List.range' 14766 5).all (neighborCheck 33024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33024 : (List.range' 33024 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33024 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 10 11
    (checked_append 14750 5 5 partners33024_14750 partners33024_14755)
    (checked_append 14760 6 5 partners33024_14760 partners33024_14766)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33025 : (List.range' 33025 2).all checkCoverage=true := indexed_coverage_range 33025 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33024 : (List.range' 33024 3).all checkCoverage=true :=
  (checked_append 33024 1 2 cornerCoverage33024 cornerBlock33025)
set_option maxRecDepth 20000 in
private theorem partners33027_14750 : (List.range' 14750 5).all (neighborCheck 33027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33027_14755 : (List.range' 14755 5).all (neighborCheck 33027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33027_14760 : (List.range' 14760 6).all (neighborCheck 33027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33027_14766 : (List.range' 14766 5).all (neighborCheck 33027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33027 : (List.range' 33027 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33027 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 10 11
    (checked_append 14750 5 5 partners33027_14750 partners33027_14755)
    (checked_append 14760 6 5 partners33027_14760 partners33027_14766)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33028 : (List.range' 33028 2).all checkCoverage=true := indexed_coverage_range 33028 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33027 : (List.range' 33027 3).all checkCoverage=true :=
  (checked_append 33027 1 2 cornerCoverage33027 cornerBlock33028)
set_option maxRecDepth 20000 in
private theorem partners33030_14750 : (List.range' 14750 5).all (neighborCheck 33030)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33030_14755 : (List.range' 14755 5).all (neighborCheck 33030)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33030_14760 : (List.range' 14760 6).all (neighborCheck 33030)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33030_14766 : (List.range' 14766 5).all (neighborCheck 33030)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33030 : (List.range' 33030 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33030 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 10 11
    (checked_append 14750 5 5 partners33030_14750 partners33030_14755)
    (checked_append 14760 6 5 partners33030_14760 partners33030_14766)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33031 : (List.range' 33031 2).all checkCoverage=true := indexed_coverage_range 33031 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33030 : (List.range' 33030 3).all checkCoverage=true :=
  (checked_append 33030 1 2 cornerCoverage33030 cornerBlock33031)
set_option maxRecDepth 20000 in
private theorem partners33033_14750 : (List.range' 14750 5).all (neighborCheck 33033)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33033_14755 : (List.range' 14755 5).all (neighborCheck 33033)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33033_14760 : (List.range' 14760 5).all (neighborCheck 33033)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33033_14765 : (List.range' 14765 6).all (neighborCheck 33033)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33033 : (List.range' 33033 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33033 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 10 11
    (checked_append 14750 5 5 partners33033_14750 partners33033_14755)
    (checked_append 14760 5 6 partners33033_14760 partners33033_14765)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33034 : (List.range' 33034 2).all checkCoverage=true := indexed_coverage_range 33034 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33033 : (List.range' 33033 3).all checkCoverage=true :=
  (checked_append 33033 1 2 cornerCoverage33033 cornerBlock33034)
set_option maxRecDepth 20000 in
private theorem partners33036_14750 : (List.range' 14750 5).all (neighborCheck 33036)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33036_14755 : (List.range' 14755 5).all (neighborCheck 33036)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33036_14760 : (List.range' 14760 5).all (neighborCheck 33036)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33036_14765 : (List.range' 14765 6).all (neighborCheck 33036)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33036 : (List.range' 33036 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33036 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 10 11
    (checked_append 14750 5 5 partners33036_14750 partners33036_14755)
    (checked_append 14760 5 6 partners33036_14760 partners33036_14765)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33037 : (List.range' 33037 1).all checkCoverage=true := indexed_coverage_range 33037 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33036 : (List.range' 33036 2).all checkCoverage=true :=
  (checked_append 33036 1 1 cornerCoverage33036 cornerBlock33037)
set_option maxRecDepth 20000 in
private theorem cornerBlock33038 : (List.range' 33038 1).all checkCoverage=true := indexed_coverage_range 33038 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33039_14750 : (List.range' 14750 5).all (neighborCheck 33039)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33039_14755 : (List.range' 14755 5).all (neighborCheck 33039)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33039_14760 : (List.range' 14760 5).all (neighborCheck 33039)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33039_14765 : (List.range' 14765 6).all (neighborCheck 33039)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33039 : (List.range' 33039 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33039 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 10 11
    (checked_append 14750 5 5 partners33039_14750 partners33039_14755)
    (checked_append 14760 5 6 partners33039_14760 partners33039_14765)))

theorem coverRun33038 : (List.range' 33038 2).all checkCoverage=true :=
  (checked_append 33038 1 1 cornerBlock33038 cornerCoverage33039)
set_option maxRecDepth 20000 in
private theorem cornerBlock33040 : (List.range' 33040 2).all checkCoverage=true := indexed_coverage_range 33040 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33042_14750 : (List.range' 14750 5).all (neighborCheck 33042)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33042_14755 : (List.range' 14755 5).all (neighborCheck 33042)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33042_14760 : (List.range' 14760 5).all (neighborCheck 33042)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33042_14765 : (List.range' 14765 6).all (neighborCheck 33042)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33042 : (List.range' 33042 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33042 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 10 11
    (checked_append 14750 5 5 partners33042_14750 partners33042_14755)
    (checked_append 14760 5 6 partners33042_14760 partners33042_14765)))

theorem coverRun33040 : (List.range' 33040 3).all checkCoverage=true :=
  (checked_append 33040 2 1 cornerBlock33040 cornerCoverage33042)
set_option maxRecDepth 20000 in
private theorem cornerBlock33043 : (List.range' 33043 2).all checkCoverage=true := indexed_coverage_range 33043 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33045_14750 : (List.range' 14750 5).all (neighborCheck 33045)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33045_14755 : (List.range' 14755 5).all (neighborCheck 33045)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33045_14760 : (List.range' 14760 5).all (neighborCheck 33045)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33045_14765 : (List.range' 14765 6).all (neighborCheck 33045)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33045 : (List.range' 33045 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33045 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 10 11
    (checked_append 14750 5 5 partners33045_14750 partners33045_14755)
    (checked_append 14760 5 6 partners33045_14760 partners33045_14765)))

theorem coverRun33043 : (List.range' 33043 3).all checkCoverage=true :=
  (checked_append 33043 2 1 cornerBlock33043 cornerCoverage33045)
set_option maxRecDepth 20000 in
private theorem partners33046_13808 : (List.range' 13808 6).all (neighborCheck 33046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33046_13814 : (List.range' 13814 5).all (neighborCheck 33046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33046_13819 : (List.range' 13819 5).all (neighborCheck 33046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33046_13824 : (List.range' 13824 2).all (neighborCheck 33046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33046 : (List.range' 33046 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33046 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 11 7
    (checked_append 13808 6 5 partners33046_13808 partners33046_13814)
    (checked_append 13819 5 2 partners33046_13819 partners33046_13824)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33047 : (List.range' 33047 2).all checkCoverage=true := indexed_coverage_range 33047 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33046 : (List.range' 33046 3).all checkCoverage=true :=
  (checked_append 33046 1 2 cornerCoverage33046 cornerBlock33047)
set_option maxRecDepth 20000 in
theorem coverRun33049 : (List.range' 33049 5).all checkCoverage=true := indexed_coverage_range 33049 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar61_2 (a : Nat) (lo : 33018≤a) (hi : a<33054) : checkCoverage a=true := by
  by_cases s33033 : a<33033
  ·
    by_cases s33024 : a<33024
    ·
      by_cases s33020 : a<33020
      ·
        exact List.all_eq_true.mp coverRun33018 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33022 : a<33022
        ·
          exact List.all_eq_true.mp coverRun33020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33022 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33027 : a<33027
      ·
        exact List.all_eq_true.mp coverRun33024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33030 : a<33030
        ·
          exact List.all_eq_true.mp coverRun33027 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33030 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33040 : a<33040
    ·
      by_cases s33036 : a<33036
      ·
        exact List.all_eq_true.mp coverRun33033 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33038 : a<33038
        ·
          exact List.all_eq_true.mp coverRun33036 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33038 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33046 : a<33046
      ·
        by_cases s33043 : a<33043
        ·
          exact List.all_eq_true.mp coverRun33040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33043 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33049 : a<33049
        ·
          exact List.all_eq_true.mp coverRun33046 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33049 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
