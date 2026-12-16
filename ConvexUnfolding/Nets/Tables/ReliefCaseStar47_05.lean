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
private theorem partners25809_12649 : (List.range' 12649 7).all (neighborCheck 25809)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25809_12656 : (List.range' 12656 10).all (neighborCheck 25809)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25809_12666 : (List.range' 12666 10).all (neighborCheck 25809)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25809_12676 : (List.range' 12676 10).all (neighborCheck 25809)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25809_12686 : (List.range' 12686 10).all (neighborCheck 25809)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25809_12696 : (List.range' 12696 10).all (neighborCheck 25809)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25809_12706 : (List.range' 12706 8).all (neighborCheck 25809)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25809 : (List.range' 25809 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25809 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25809_12649
      (checked_append 12656 10 10 partners25809_12656 partners25809_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25809_12676 partners25809_12686)
      (checked_append 12696 10 8 partners25809_12696 partners25809_12706))))

theorem coverRun25809 : (List.range' 25809 1).all checkCoverage=true :=
  cornerCoverage25809
set_option maxRecDepth 20000 in
theorem coverRun25810 : (List.range' 25810 2).all checkCoverage=true := indexed_coverage_range 25810 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25812_12649 : (List.range' 12649 7).all (neighborCheck 25812)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25812_12656 : (List.range' 12656 10).all (neighborCheck 25812)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25812_12666 : (List.range' 12666 10).all (neighborCheck 25812)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25812_12676 : (List.range' 12676 10).all (neighborCheck 25812)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25812_12686 : (List.range' 12686 10).all (neighborCheck 25812)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25812_12696 : (List.range' 12696 10).all (neighborCheck 25812)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25812_12706 : (List.range' 12706 8).all (neighborCheck 25812)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25812 : (List.range' 25812 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25812 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25812_12649
      (checked_append 12656 10 10 partners25812_12656 partners25812_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25812_12676 partners25812_12686)
      (checked_append 12696 10 8 partners25812_12696 partners25812_12706))))

theorem coverRun25812 : (List.range' 25812 1).all checkCoverage=true :=
  cornerCoverage25812
set_option maxRecDepth 20000 in
theorem coverRun25813 : (List.range' 25813 2).all checkCoverage=true := indexed_coverage_range 25813 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25815_12649 : (List.range' 12649 7).all (neighborCheck 25815)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25815_12656 : (List.range' 12656 10).all (neighborCheck 25815)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25815_12666 : (List.range' 12666 10).all (neighborCheck 25815)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25815_12676 : (List.range' 12676 10).all (neighborCheck 25815)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25815_12686 : (List.range' 12686 10).all (neighborCheck 25815)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25815_12696 : (List.range' 12696 10).all (neighborCheck 25815)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25815_12706 : (List.range' 12706 8).all (neighborCheck 25815)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25815 : (List.range' 25815 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25815 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25815_12649
      (checked_append 12656 10 10 partners25815_12656 partners25815_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25815_12676 partners25815_12686)
      (checked_append 12696 10 8 partners25815_12696 partners25815_12706))))

theorem coverRun25815 : (List.range' 25815 1).all checkCoverage=true :=
  cornerCoverage25815
set_option maxRecDepth 20000 in
theorem coverRun25816 : (List.range' 25816 2).all checkCoverage=true := indexed_coverage_range 25816 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25818_12649 : (List.range' 12649 7).all (neighborCheck 25818)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25818_12656 : (List.range' 12656 10).all (neighborCheck 25818)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25818_12666 : (List.range' 12666 10).all (neighborCheck 25818)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25818_12676 : (List.range' 12676 10).all (neighborCheck 25818)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25818_12686 : (List.range' 12686 10).all (neighborCheck 25818)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25818_12696 : (List.range' 12696 10).all (neighborCheck 25818)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25818_12706 : (List.range' 12706 8).all (neighborCheck 25818)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25818 : (List.range' 25818 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25818 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25818_12649
      (checked_append 12656 10 10 partners25818_12656 partners25818_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25818_12676 partners25818_12686)
      (checked_append 12696 10 8 partners25818_12696 partners25818_12706))))

theorem coverRun25818 : (List.range' 25818 1).all checkCoverage=true :=
  cornerCoverage25818
set_option maxRecDepth 20000 in
theorem coverRun25819 : (List.range' 25819 2).all checkCoverage=true := indexed_coverage_range 25819 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25821_12649 : (List.range' 12649 7).all (neighborCheck 25821)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25821_12656 : (List.range' 12656 10).all (neighborCheck 25821)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25821_12666 : (List.range' 12666 10).all (neighborCheck 25821)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25821_12676 : (List.range' 12676 10).all (neighborCheck 25821)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25821_12686 : (List.range' 12686 10).all (neighborCheck 25821)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25821_12696 : (List.range' 12696 10).all (neighborCheck 25821)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25821_12706 : (List.range' 12706 8).all (neighborCheck 25821)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25821 : (List.range' 25821 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25821 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25821_12649
      (checked_append 12656 10 10 partners25821_12656 partners25821_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25821_12676 partners25821_12686)
      (checked_append 12696 10 8 partners25821_12696 partners25821_12706))))

theorem coverRun25821 : (List.range' 25821 1).all checkCoverage=true :=
  cornerCoverage25821
set_option maxRecDepth 20000 in
theorem coverRun25822 : (List.range' 25822 2).all checkCoverage=true := indexed_coverage_range 25822 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25824_12649 : (List.range' 12649 7).all (neighborCheck 25824)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25824_12656 : (List.range' 12656 10).all (neighborCheck 25824)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25824_12666 : (List.range' 12666 10).all (neighborCheck 25824)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25824_12676 : (List.range' 12676 10).all (neighborCheck 25824)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25824_12686 : (List.range' 12686 10).all (neighborCheck 25824)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25824_12696 : (List.range' 12696 10).all (neighborCheck 25824)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25824_12706 : (List.range' 12706 8).all (neighborCheck 25824)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25824 : (List.range' 25824 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25824 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25824_12649
      (checked_append 12656 10 10 partners25824_12656 partners25824_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25824_12676 partners25824_12686)
      (checked_append 12696 10 8 partners25824_12696 partners25824_12706))))

theorem coverRun25824 : (List.range' 25824 1).all checkCoverage=true :=
  cornerCoverage25824
set_option maxRecDepth 20000 in
theorem coverRun25825 : (List.range' 25825 16).all checkCoverage=true := indexed_coverage_range 25825 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25841 : (List.range' 25841 16).all checkCoverage=true := indexed_coverage_range 25841 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25857 : (List.range' 25857 16).all checkCoverage=true := indexed_coverage_range 25857 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25873 : (List.range' 25873 16).all checkCoverage=true := indexed_coverage_range 25873 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25889 : (List.range' 25889 16).all checkCoverage=true := indexed_coverage_range 25889 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25905 : (List.range' 25905 15).all checkCoverage=true := indexed_coverage_range 25905 15 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar47_5 (a : Nat) (lo : 25809≤a) (hi : a<25920) : checkCoverage a=true := by
  by_cases s25821 : a<25821
  ·
    by_cases s25815 : a<25815
    ·
      by_cases s25812 : a<25812
      ·
        by_cases s25810 : a<25810
        ·
          exact List.all_eq_true.mp coverRun25809 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25810 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25813 : a<25813
        ·
          exact List.all_eq_true.mp coverRun25812 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25813 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25818 : a<25818
      ·
        by_cases s25816 : a<25816
        ·
          exact List.all_eq_true.mp coverRun25815 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25816 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25819 : a<25819
        ·
          exact List.all_eq_true.mp coverRun25818 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25819 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s25841 : a<25841
    ·
      by_cases s25824 : a<25824
      ·
        by_cases s25822 : a<25822
        ·
          exact List.all_eq_true.mp coverRun25821 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25822 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25825 : a<25825
        ·
          exact List.all_eq_true.mp coverRun25824 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25825 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25873 : a<25873
      ·
        by_cases s25857 : a<25857
        ·
          exact List.all_eq_true.mp coverRun25841 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25857 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25889 : a<25889
        ·
          exact List.all_eq_true.mp coverRun25873 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25905 : a<25905
          ·
            exact List.all_eq_true.mp coverRun25889 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun25905 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
