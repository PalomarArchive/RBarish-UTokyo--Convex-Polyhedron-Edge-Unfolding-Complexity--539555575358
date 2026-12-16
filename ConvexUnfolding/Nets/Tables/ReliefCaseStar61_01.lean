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
private theorem partners32982_14387 : (List.range' 14387 5).all (neighborCheck 32982)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32982_14392 : (List.range' 14392 5).all (neighborCheck 32982)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32982_14397 : (List.range' 14397 5).all (neighborCheck 32982)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32982_14402 : (List.range' 14402 3).all (neighborCheck 32982)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32982 : (List.range' 32982 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32982 14387 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14387 10 8
    (checked_append 14387 5 5 partners32982_14387 partners32982_14392)
    (checked_append 14397 5 3 partners32982_14397 partners32982_14402)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32983 : (List.range' 32983 2).all checkCoverage=true := indexed_coverage_range 32983 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32982 : (List.range' 32982 3).all checkCoverage=true :=
  (checked_append 32982 1 2 cornerCoverage32982 cornerBlock32983)
set_option maxRecDepth 20000 in
private theorem partners32985_14387 : (List.range' 14387 5).all (neighborCheck 32985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32985_14392 : (List.range' 14392 5).all (neighborCheck 32985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32985_14397 : (List.range' 14397 5).all (neighborCheck 32985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32985_14402 : (List.range' 14402 3).all (neighborCheck 32985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32985 : (List.range' 32985 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32985 14387 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14387 10 8
    (checked_append 14387 5 5 partners32985_14387 partners32985_14392)
    (checked_append 14397 5 3 partners32985_14397 partners32985_14402)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32986 : (List.range' 32986 2).all checkCoverage=true := indexed_coverage_range 32986 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32985 : (List.range' 32985 3).all checkCoverage=true :=
  (checked_append 32985 1 2 cornerCoverage32985 cornerBlock32986)
set_option maxRecDepth 20000 in
theorem coverRun32988 : (List.range' 32988 4).all checkCoverage=true := indexed_coverage_range 32988 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32992 : (List.range' 32992 5).all checkCoverage=true := indexed_coverage_range 32992 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32997 : (List.range' 32997 3).all checkCoverage=true := indexed_coverage_range 32997 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33000_14750 : (List.range' 14750 6).all (neighborCheck 33000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33000_14756 : (List.range' 14756 5).all (neighborCheck 33000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33000_14761 : (List.range' 14761 5).all (neighborCheck 33000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33000_14766 : (List.range' 14766 5).all (neighborCheck 33000)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33000 : (List.range' 33000 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33000 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 11 10
    (checked_append 14750 6 5 partners33000_14750 partners33000_14756)
    (checked_append 14761 5 5 partners33000_14761 partners33000_14766)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33001 : (List.range' 33001 1).all checkCoverage=true := indexed_coverage_range 33001 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33000 : (List.range' 33000 2).all checkCoverage=true :=
  (checked_append 33000 1 1 cornerCoverage33000 cornerBlock33001)
set_option maxRecDepth 20000 in
private theorem cornerBlock33002 : (List.range' 33002 1).all checkCoverage=true := indexed_coverage_range 33002 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33003_14750 : (List.range' 14750 5).all (neighborCheck 33003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33003_14755 : (List.range' 14755 6).all (neighborCheck 33003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33003_14761 : (List.range' 14761 5).all (neighborCheck 33003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33003_14766 : (List.range' 14766 5).all (neighborCheck 33003)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33003 : (List.range' 33003 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33003 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 11 10
    (checked_append 14750 5 6 partners33003_14750 partners33003_14755)
    (checked_append 14761 5 5 partners33003_14761 partners33003_14766)))

theorem coverRun33002 : (List.range' 33002 2).all checkCoverage=true :=
  (checked_append 33002 1 1 cornerBlock33002 cornerCoverage33003)
set_option maxRecDepth 20000 in
theorem coverRun33004 : (List.range' 33004 2).all checkCoverage=true := indexed_coverage_range 33004 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33006_14750 : (List.range' 14750 5).all (neighborCheck 33006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33006_14755 : (List.range' 14755 6).all (neighborCheck 33006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33006_14761 : (List.range' 14761 5).all (neighborCheck 33006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33006_14766 : (List.range' 14766 5).all (neighborCheck 33006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33006 : (List.range' 33006 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33006 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 11 10
    (checked_append 14750 5 6 partners33006_14750 partners33006_14755)
    (checked_append 14761 5 5 partners33006_14761 partners33006_14766)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33007 : (List.range' 33007 1).all checkCoverage=true := indexed_coverage_range 33007 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33006 : (List.range' 33006 2).all checkCoverage=true :=
  (checked_append 33006 1 1 cornerCoverage33006 cornerBlock33007)
set_option maxRecDepth 20000 in
private theorem partners33008_14097 : (List.range' 14097 6).all (neighborCheck 33008)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33008_14103 : (List.range' 14103 5).all (neighborCheck 33008)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33008_14108 : (List.range' 14108 2).all (neighborCheck 33008)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33008 : (List.range' 33008 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33008 14097 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14097 6 7
    partners33008_14097
    (checked_append 14103 5 2 partners33008_14103 partners33008_14108)))

theorem coverRun33008 : (List.range' 33008 1).all checkCoverage=true :=
  cornerCoverage33008
set_option maxRecDepth 20000 in
private theorem partners33009_14750 : (List.range' 14750 5).all (neighborCheck 33009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33009_14755 : (List.range' 14755 6).all (neighborCheck 33009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33009_14761 : (List.range' 14761 5).all (neighborCheck 33009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33009_14766 : (List.range' 14766 5).all (neighborCheck 33009)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33009 : (List.range' 33009 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33009 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 11 10
    (checked_append 14750 5 6 partners33009_14750 partners33009_14755)
    (checked_append 14761 5 5 partners33009_14761 partners33009_14766)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33010 : (List.range' 33010 1).all checkCoverage=true := indexed_coverage_range 33010 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33009 : (List.range' 33009 2).all checkCoverage=true :=
  (checked_append 33009 1 1 cornerCoverage33009 cornerBlock33010)
set_option maxRecDepth 20000 in
private theorem cornerBlock33011 : (List.range' 33011 1).all checkCoverage=true := indexed_coverage_range 33011 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33012_14750 : (List.range' 14750 5).all (neighborCheck 33012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33012_14755 : (List.range' 14755 6).all (neighborCheck 33012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33012_14761 : (List.range' 14761 5).all (neighborCheck 33012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33012_14766 : (List.range' 14766 5).all (neighborCheck 33012)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33012 : (List.range' 33012 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33012 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 11 10
    (checked_append 14750 5 6 partners33012_14750 partners33012_14755)
    (checked_append 14761 5 5 partners33012_14761 partners33012_14766)))

theorem coverRun33011 : (List.range' 33011 2).all checkCoverage=true :=
  (checked_append 33011 1 1 cornerBlock33011 cornerCoverage33012)
set_option maxRecDepth 20000 in
private theorem partners33013_14097 : (List.range' 14097 6).all (neighborCheck 33013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33013_14103 : (List.range' 14103 5).all (neighborCheck 33013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33013_14108 : (List.range' 14108 2).all (neighborCheck 33013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33013 : (List.range' 33013 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33013 14097 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14097 6 7
    partners33013_14097
    (checked_append 14103 5 2 partners33013_14103 partners33013_14108)))

theorem coverRun33013 : (List.range' 33013 1).all checkCoverage=true :=
  cornerCoverage33013
set_option maxRecDepth 20000 in
private theorem partners33014_13808 : (List.range' 13808 6).all (neighborCheck 33014)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33014_13814 : (List.range' 13814 5).all (neighborCheck 33014)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33014_13819 : (List.range' 13819 5).all (neighborCheck 33014)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33014_13824 : (List.range' 13824 2).all (neighborCheck 33014)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33014 : (List.range' 33014 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33014 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 11 7
    (checked_append 13808 6 5 partners33014_13808 partners33014_13814)
    (checked_append 13819 5 2 partners33014_13819 partners33014_13824)))

theorem coverRun33014 : (List.range' 33014 1).all checkCoverage=true :=
  cornerCoverage33014
set_option maxRecDepth 20000 in
private theorem partners33015_14750 : (List.range' 14750 5).all (neighborCheck 33015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33015_14755 : (List.range' 14755 6).all (neighborCheck 33015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33015_14761 : (List.range' 14761 5).all (neighborCheck 33015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33015_14766 : (List.range' 14766 5).all (neighborCheck 33015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33015 : (List.range' 33015 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33015 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 11 10
    (checked_append 14750 5 6 partners33015_14750 partners33015_14755)
    (checked_append 14761 5 5 partners33015_14761 partners33015_14766)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33016 : (List.range' 33016 1).all checkCoverage=true := indexed_coverage_range 33016 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33015 : (List.range' 33015 2).all checkCoverage=true :=
  (checked_append 33015 1 1 cornerCoverage33015 cornerBlock33016)
set_option maxRecDepth 20000 in
theorem coverRun33017 : (List.range' 33017 1).all checkCoverage=true := indexed_coverage_range 33017 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar61_1 (a : Nat) (lo : 32982≤a) (hi : a<33018) : checkCoverage a=true := by
  by_cases s33006 : a<33006
  ·
    by_cases s32997 : a<32997
    ·
      by_cases s32988 : a<32988
      ·
        by_cases s32985 : a<32985
        ·
          exact List.all_eq_true.mp coverRun32982 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32985 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32992 : a<32992
        ·
          exact List.all_eq_true.mp coverRun32988 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32992 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33002 : a<33002
      ·
        by_cases s33000 : a<33000
        ·
          exact List.all_eq_true.mp coverRun32997 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33004 : a<33004
        ·
          exact List.all_eq_true.mp coverRun33002 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33004 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33013 : a<33013
    ·
      by_cases s33009 : a<33009
      ·
        by_cases s33008 : a<33008
        ·
          exact List.all_eq_true.mp coverRun33006 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33008 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33011 : a<33011
        ·
          exact List.all_eq_true.mp coverRun33009 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33011 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33015 : a<33015
      ·
        by_cases s33014 : a<33014
        ·
          exact List.all_eq_true.mp coverRun33013 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33014 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33017 : a<33017
        ·
          exact List.all_eq_true.mp coverRun33015 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33017 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
