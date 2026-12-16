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
private theorem partners19959_12649 : (List.range' 12649 8).all (neighborCheck 19959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19959_12657 : (List.range' 12657 10).all (neighborCheck 19959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19959_12667 : (List.range' 12667 10).all (neighborCheck 19959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19959_12677 : (List.range' 12677 10).all (neighborCheck 19959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19959_12687 : (List.range' 12687 10).all (neighborCheck 19959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19959_12697 : (List.range' 12697 10).all (neighborCheck 19959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19959_12707 : (List.range' 12707 7).all (neighborCheck 19959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19959 : (List.range' 19959 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19959 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners19959_12649
      (checked_append 12657 10 10 partners19959_12657 partners19959_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners19959_12677 partners19959_12687)
      (checked_append 12697 10 7 partners19959_12697 partners19959_12707))))

theorem coverRun19959 : (List.range' 19959 1).all checkCoverage=true :=
  cornerCoverage19959
set_option maxRecDepth 20000 in
theorem coverRun19960 : (List.range' 19960 2).all checkCoverage=true := indexed_coverage_range 19960 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19962_12649 : (List.range' 12649 8).all (neighborCheck 19962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19962_12657 : (List.range' 12657 10).all (neighborCheck 19962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19962_12667 : (List.range' 12667 10).all (neighborCheck 19962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19962_12677 : (List.range' 12677 10).all (neighborCheck 19962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19962_12687 : (List.range' 12687 10).all (neighborCheck 19962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19962_12697 : (List.range' 12697 10).all (neighborCheck 19962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19962_12707 : (List.range' 12707 7).all (neighborCheck 19962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19962 : (List.range' 19962 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19962 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners19962_12649
      (checked_append 12657 10 10 partners19962_12657 partners19962_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners19962_12677 partners19962_12687)
      (checked_append 12697 10 7 partners19962_12697 partners19962_12707))))

theorem coverRun19962 : (List.range' 19962 1).all checkCoverage=true :=
  cornerCoverage19962
set_option maxRecDepth 20000 in
theorem coverRun19963 : (List.range' 19963 2).all checkCoverage=true := indexed_coverage_range 19963 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19965_12649 : (List.range' 12649 8).all (neighborCheck 19965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19965_12657 : (List.range' 12657 10).all (neighborCheck 19965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19965_12667 : (List.range' 12667 10).all (neighborCheck 19965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19965_12677 : (List.range' 12677 10).all (neighborCheck 19965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19965_12687 : (List.range' 12687 10).all (neighborCheck 19965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19965_12697 : (List.range' 12697 10).all (neighborCheck 19965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19965_12707 : (List.range' 12707 7).all (neighborCheck 19965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19965 : (List.range' 19965 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19965 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners19965_12649
      (checked_append 12657 10 10 partners19965_12657 partners19965_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners19965_12677 partners19965_12687)
      (checked_append 12697 10 7 partners19965_12697 partners19965_12707))))

theorem coverRun19965 : (List.range' 19965 1).all checkCoverage=true :=
  cornerCoverage19965
set_option maxRecDepth 20000 in
theorem coverRun19966 : (List.range' 19966 2).all checkCoverage=true := indexed_coverage_range 19966 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19968_12649 : (List.range' 12649 8).all (neighborCheck 19968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19968_12657 : (List.range' 12657 10).all (neighborCheck 19968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19968_12667 : (List.range' 12667 10).all (neighborCheck 19968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19968_12677 : (List.range' 12677 10).all (neighborCheck 19968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19968_12687 : (List.range' 12687 10).all (neighborCheck 19968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19968_12697 : (List.range' 12697 10).all (neighborCheck 19968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19968_12707 : (List.range' 12707 7).all (neighborCheck 19968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19968 : (List.range' 19968 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19968 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners19968_12649
      (checked_append 12657 10 10 partners19968_12657 partners19968_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners19968_12677 partners19968_12687)
      (checked_append 12697 10 7 partners19968_12697 partners19968_12707))))

theorem coverRun19968 : (List.range' 19968 1).all checkCoverage=true :=
  cornerCoverage19968
set_option maxRecDepth 20000 in
theorem coverRun19969 : (List.range' 19969 2).all checkCoverage=true := indexed_coverage_range 19969 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19971_12649 : (List.range' 12649 8).all (neighborCheck 19971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19971_12657 : (List.range' 12657 10).all (neighborCheck 19971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19971_12667 : (List.range' 12667 10).all (neighborCheck 19971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19971_12677 : (List.range' 12677 10).all (neighborCheck 19971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19971_12687 : (List.range' 12687 10).all (neighborCheck 19971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19971_12697 : (List.range' 12697 10).all (neighborCheck 19971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19971_12707 : (List.range' 12707 7).all (neighborCheck 19971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19971 : (List.range' 19971 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19971 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners19971_12649
      (checked_append 12657 10 10 partners19971_12657 partners19971_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners19971_12677 partners19971_12687)
      (checked_append 12697 10 7 partners19971_12697 partners19971_12707))))

theorem coverRun19971 : (List.range' 19971 1).all checkCoverage=true :=
  cornerCoverage19971
set_option maxRecDepth 20000 in
theorem coverRun19972 : (List.range' 19972 2).all checkCoverage=true := indexed_coverage_range 19972 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19974_12649 : (List.range' 12649 8).all (neighborCheck 19974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19974_12657 : (List.range' 12657 10).all (neighborCheck 19974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19974_12667 : (List.range' 12667 10).all (neighborCheck 19974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19974_12677 : (List.range' 12677 10).all (neighborCheck 19974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19974_12687 : (List.range' 12687 10).all (neighborCheck 19974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19974_12697 : (List.range' 12697 10).all (neighborCheck 19974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19974_12707 : (List.range' 12707 7).all (neighborCheck 19974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19974 : (List.range' 19974 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19974 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners19974_12649
      (checked_append 12657 10 10 partners19974_12657 partners19974_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners19974_12677 partners19974_12687)
      (checked_append 12697 10 7 partners19974_12697 partners19974_12707))))

theorem coverRun19974 : (List.range' 19974 1).all checkCoverage=true :=
  cornerCoverage19974
set_option maxRecDepth 20000 in
theorem coverRun19975 : (List.range' 19975 2).all checkCoverage=true := indexed_coverage_range 19975 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19977_12649 : (List.range' 12649 8).all (neighborCheck 19977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19977_12657 : (List.range' 12657 10).all (neighborCheck 19977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19977_12667 : (List.range' 12667 10).all (neighborCheck 19977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19977_12677 : (List.range' 12677 10).all (neighborCheck 19977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19977_12687 : (List.range' 12687 10).all (neighborCheck 19977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19977_12697 : (List.range' 12697 10).all (neighborCheck 19977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19977_12707 : (List.range' 12707 7).all (neighborCheck 19977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19977 : (List.range' 19977 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19977 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners19977_12649
      (checked_append 12657 10 10 partners19977_12657 partners19977_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners19977_12677 partners19977_12687)
      (checked_append 12697 10 7 partners19977_12697 partners19977_12707))))

theorem coverRun19977 : (List.range' 19977 1).all checkCoverage=true :=
  cornerCoverage19977
set_option maxRecDepth 20000 in
theorem coverRun19978 : (List.range' 19978 2).all checkCoverage=true := indexed_coverage_range 19978 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar36_4 (a : Nat) (lo : 19959≤a) (hi : a<19980) : checkCoverage a=true := by
  by_cases s19969 : a<19969
  ·
    by_cases s19963 : a<19963
    ·
      by_cases s19960 : a<19960
      ·
        exact List.all_eq_true.mp coverRun19959 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19962 : a<19962
        ·
          exact List.all_eq_true.mp coverRun19960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19962 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19966 : a<19966
      ·
        by_cases s19965 : a<19965
        ·
          exact List.all_eq_true.mp coverRun19963 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19965 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19968 : a<19968
        ·
          exact List.all_eq_true.mp coverRun19966 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19968 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s19974 : a<19974
    ·
      by_cases s19971 : a<19971
      ·
        exact List.all_eq_true.mp coverRun19969 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19972 : a<19972
        ·
          exact List.all_eq_true.mp coverRun19971 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19972 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19977 : a<19977
      ·
        by_cases s19975 : a<19975
        ·
          exact List.all_eq_true.mp coverRun19974 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19975 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19978 : a<19978
        ·
          exact List.all_eq_true.mp coverRun19977 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19978 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
