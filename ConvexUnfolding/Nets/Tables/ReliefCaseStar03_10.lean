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
private theorem partners2121_12714 : (List.range' 12714 5).all (neighborCheck 2121)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2121_12719 : (List.range' 12719 5).all (neighborCheck 2121)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2121_12724 : (List.range' 12724 5).all (neighborCheck 2121)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2121_12729 : (List.range' 12729 5).all (neighborCheck 2121)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2121_12734 : (List.range' 12734 5).all (neighborCheck 2121)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2121_12739 : (List.range' 12739 5).all (neighborCheck 2121)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2121_12744 : (List.range' 12744 6).all (neighborCheck 2121)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2121_12750 : (List.range' 12750 10).all (neighborCheck 2121)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2121_12760 : (List.range' 12760 10).all (neighborCheck 2121)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2121_12770 : (List.range' 12770 10).all (neighborCheck 2121)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2121_12780 : (List.range' 12780 10).all (neighborCheck 2121)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2121_12790 : (List.range' 12790 10).all (neighborCheck 2121)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2121_12800 : (List.range' 12800 10).all (neighborCheck 2121)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2121_12810 : (List.range' 12810 10).all (neighborCheck 2121)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2121_12820 : (List.range' 12820 7).all (neighborCheck 2121)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2121 : (List.range' 2121 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2121 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners2121_12714
        (checked_append 12719 5 5 partners2121_12719 partners2121_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners2121_12729 partners2121_12734)
        (checked_append 12739 5 6 partners2121_12739 partners2121_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners2121_12750 partners2121_12760)
        (checked_append 12770 10 10 partners2121_12770 partners2121_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners2121_12790 partners2121_12800)
        (checked_append 12810 10 7 partners2121_12810 partners2121_12820)))))

theorem coverRun2121 : (List.range' 2121 1).all checkCoverage=true :=
  cornerCoverage2121
set_option maxRecDepth 20000 in
theorem coverRun2122 : (List.range' 2122 16).all checkCoverage=true := indexed_coverage_range 2122 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2138 : (List.range' 2138 16).all checkCoverage=true := indexed_coverage_range 2138 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2154 : (List.range' 2154 6).all checkCoverage=true := indexed_coverage_range 2154 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar3_10 (a : Nat) (lo : 2121≤a) (hi : a<2160) : checkCoverage a=true := by
  by_cases s2138 : a<2138
  ·
    by_cases s2122 : a<2122
    ·
      exact List.all_eq_true.mp coverRun2121 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun2122 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2154 : a<2154
    ·
      exact List.all_eq_true.mp coverRun2138 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun2154 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
