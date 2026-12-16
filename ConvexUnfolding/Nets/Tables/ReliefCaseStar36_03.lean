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
theorem coverRun19779 : (List.range' 19779 16).all checkCoverage=true := indexed_coverage_range 19779 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19795 : (List.range' 19795 16).all checkCoverage=true := indexed_coverage_range 19795 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19811 : (List.range' 19811 16).all checkCoverage=true := indexed_coverage_range 19811 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19827 : (List.range' 19827 16).all checkCoverage=true := indexed_coverage_range 19827 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19843 : (List.range' 19843 16).all checkCoverage=true := indexed_coverage_range 19843 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19859 : (List.range' 19859 16).all checkCoverage=true := indexed_coverage_range 19859 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19875 : (List.range' 19875 16).all checkCoverage=true := indexed_coverage_range 19875 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19891 : (List.range' 19891 16).all checkCoverage=true := indexed_coverage_range 19891 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19907 : (List.range' 19907 12).all checkCoverage=true := indexed_coverage_range 19907 12 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19919_12649 : (List.range' 12649 8).all (neighborCheck 19919)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19919_12657 : (List.range' 12657 10).all (neighborCheck 19919)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19919_12667 : (List.range' 12667 10).all (neighborCheck 19919)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19919_12677 : (List.range' 12677 10).all (neighborCheck 19919)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19919_12687 : (List.range' 12687 10).all (neighborCheck 19919)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19919_12697 : (List.range' 12697 10).all (neighborCheck 19919)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19919_12707 : (List.range' 12707 7).all (neighborCheck 19919)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19919 : (List.range' 19919 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19919 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners19919_12649
      (checked_append 12657 10 10 partners19919_12657 partners19919_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners19919_12677 partners19919_12687)
      (checked_append 12697 10 7 partners19919_12697 partners19919_12707))))

theorem coverRun19919 : (List.range' 19919 1).all checkCoverage=true :=
  cornerCoverage19919
set_option maxRecDepth 20000 in
theorem coverRun19920 : (List.range' 19920 16).all checkCoverage=true := indexed_coverage_range 19920 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19936 : (List.range' 19936 5).all checkCoverage=true := indexed_coverage_range 19936 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19941_12649 : (List.range' 12649 8).all (neighborCheck 19941)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19941_12657 : (List.range' 12657 10).all (neighborCheck 19941)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19941_12667 : (List.range' 12667 10).all (neighborCheck 19941)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19941_12677 : (List.range' 12677 10).all (neighborCheck 19941)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19941_12687 : (List.range' 12687 10).all (neighborCheck 19941)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19941_12697 : (List.range' 12697 10).all (neighborCheck 19941)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19941_12707 : (List.range' 12707 7).all (neighborCheck 19941)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19941 : (List.range' 19941 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19941 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners19941_12649
      (checked_append 12657 10 10 partners19941_12657 partners19941_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners19941_12677 partners19941_12687)
      (checked_append 12697 10 7 partners19941_12697 partners19941_12707))))

theorem coverRun19941 : (List.range' 19941 1).all checkCoverage=true :=
  cornerCoverage19941
set_option maxRecDepth 20000 in
theorem coverRun19942 : (List.range' 19942 2).all checkCoverage=true := indexed_coverage_range 19942 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19944_12649 : (List.range' 12649 8).all (neighborCheck 19944)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19944_12657 : (List.range' 12657 10).all (neighborCheck 19944)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19944_12667 : (List.range' 12667 10).all (neighborCheck 19944)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19944_12677 : (List.range' 12677 10).all (neighborCheck 19944)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19944_12687 : (List.range' 12687 10).all (neighborCheck 19944)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19944_12697 : (List.range' 12697 10).all (neighborCheck 19944)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19944_12707 : (List.range' 12707 7).all (neighborCheck 19944)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19944 : (List.range' 19944 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19944 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners19944_12649
      (checked_append 12657 10 10 partners19944_12657 partners19944_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners19944_12677 partners19944_12687)
      (checked_append 12697 10 7 partners19944_12697 partners19944_12707))))

theorem coverRun19944 : (List.range' 19944 1).all checkCoverage=true :=
  cornerCoverage19944
set_option maxRecDepth 20000 in
theorem coverRun19945 : (List.range' 19945 2).all checkCoverage=true := indexed_coverage_range 19945 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19947_12649 : (List.range' 12649 8).all (neighborCheck 19947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19947_12657 : (List.range' 12657 10).all (neighborCheck 19947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19947_12667 : (List.range' 12667 10).all (neighborCheck 19947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19947_12677 : (List.range' 12677 10).all (neighborCheck 19947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19947_12687 : (List.range' 12687 10).all (neighborCheck 19947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19947_12697 : (List.range' 12697 10).all (neighborCheck 19947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19947_12707 : (List.range' 12707 7).all (neighborCheck 19947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19947 : (List.range' 19947 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19947 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners19947_12649
      (checked_append 12657 10 10 partners19947_12657 partners19947_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners19947_12677 partners19947_12687)
      (checked_append 12697 10 7 partners19947_12697 partners19947_12707))))

theorem coverRun19947 : (List.range' 19947 1).all checkCoverage=true :=
  cornerCoverage19947
set_option maxRecDepth 20000 in
theorem coverRun19948 : (List.range' 19948 2).all checkCoverage=true := indexed_coverage_range 19948 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19950_12649 : (List.range' 12649 8).all (neighborCheck 19950)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19950_12657 : (List.range' 12657 10).all (neighborCheck 19950)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19950_12667 : (List.range' 12667 10).all (neighborCheck 19950)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19950_12677 : (List.range' 12677 10).all (neighborCheck 19950)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19950_12687 : (List.range' 12687 10).all (neighborCheck 19950)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19950_12697 : (List.range' 12697 10).all (neighborCheck 19950)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19950_12707 : (List.range' 12707 7).all (neighborCheck 19950)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19950 : (List.range' 19950 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19950 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners19950_12649
      (checked_append 12657 10 10 partners19950_12657 partners19950_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners19950_12677 partners19950_12687)
      (checked_append 12697 10 7 partners19950_12697 partners19950_12707))))

theorem coverRun19950 : (List.range' 19950 1).all checkCoverage=true :=
  cornerCoverage19950
set_option maxRecDepth 20000 in
theorem coverRun19951 : (List.range' 19951 2).all checkCoverage=true := indexed_coverage_range 19951 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19953_12649 : (List.range' 12649 8).all (neighborCheck 19953)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19953_12657 : (List.range' 12657 10).all (neighborCheck 19953)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19953_12667 : (List.range' 12667 10).all (neighborCheck 19953)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19953_12677 : (List.range' 12677 10).all (neighborCheck 19953)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19953_12687 : (List.range' 12687 10).all (neighborCheck 19953)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19953_12697 : (List.range' 12697 10).all (neighborCheck 19953)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19953_12707 : (List.range' 12707 7).all (neighborCheck 19953)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19953 : (List.range' 19953 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19953 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners19953_12649
      (checked_append 12657 10 10 partners19953_12657 partners19953_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners19953_12677 partners19953_12687)
      (checked_append 12697 10 7 partners19953_12697 partners19953_12707))))

theorem coverRun19953 : (List.range' 19953 1).all checkCoverage=true :=
  cornerCoverage19953
set_option maxRecDepth 20000 in
theorem coverRun19954 : (List.range' 19954 2).all checkCoverage=true := indexed_coverage_range 19954 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19956_12649 : (List.range' 12649 8).all (neighborCheck 19956)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19956_12657 : (List.range' 12657 10).all (neighborCheck 19956)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19956_12667 : (List.range' 12667 10).all (neighborCheck 19956)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19956_12677 : (List.range' 12677 10).all (neighborCheck 19956)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19956_12687 : (List.range' 12687 10).all (neighborCheck 19956)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19956_12697 : (List.range' 12697 10).all (neighborCheck 19956)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19956_12707 : (List.range' 12707 7).all (neighborCheck 19956)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19956 : (List.range' 19956 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19956 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners19956_12649
      (checked_append 12657 10 10 partners19956_12657 partners19956_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners19956_12677 partners19956_12687)
      (checked_append 12697 10 7 partners19956_12697 partners19956_12707))))

theorem coverRun19956 : (List.range' 19956 1).all checkCoverage=true :=
  cornerCoverage19956
set_option maxRecDepth 20000 in
theorem coverRun19957 : (List.range' 19957 2).all checkCoverage=true := indexed_coverage_range 19957 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar36_3 (a : Nat) (lo : 19779≤a) (hi : a<19959) : checkCoverage a=true := by
  by_cases s19941 : a<19941
  ·
    by_cases s19875 : a<19875
    ·
      by_cases s19827 : a<19827
      ·
        by_cases s19795 : a<19795
        ·
          exact List.all_eq_true.mp coverRun19779 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19811 : a<19811
          ·
            exact List.all_eq_true.mp coverRun19795 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19811 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19843 : a<19843
        ·
          exact List.all_eq_true.mp coverRun19827 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19859 : a<19859
          ·
            exact List.all_eq_true.mp coverRun19843 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19859 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19919 : a<19919
      ·
        by_cases s19891 : a<19891
        ·
          exact List.all_eq_true.mp coverRun19875 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19907 : a<19907
          ·
            exact List.all_eq_true.mp coverRun19891 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19907 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19920 : a<19920
        ·
          exact List.all_eq_true.mp coverRun19919 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19936 : a<19936
          ·
            exact List.all_eq_true.mp coverRun19920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19936 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s19950 : a<19950
    ·
      by_cases s19945 : a<19945
      ·
        by_cases s19942 : a<19942
        ·
          exact List.all_eq_true.mp coverRun19941 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19944 : a<19944
          ·
            exact List.all_eq_true.mp coverRun19942 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19944 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19947 : a<19947
        ·
          exact List.all_eq_true.mp coverRun19945 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19948 : a<19948
          ·
            exact List.all_eq_true.mp coverRun19947 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19948 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19954 : a<19954
      ·
        by_cases s19951 : a<19951
        ·
          exact List.all_eq_true.mp coverRun19950 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19953 : a<19953
          ·
            exact List.all_eq_true.mp coverRun19951 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19953 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19956 : a<19956
        ·
          exact List.all_eq_true.mp coverRun19954 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19957 : a<19957
          ·
            exact List.all_eq_true.mp coverRun19956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19957 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
