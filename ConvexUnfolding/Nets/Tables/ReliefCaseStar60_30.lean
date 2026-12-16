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
private theorem partners32874_12714 : (List.range' 12714 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12719 : (List.range' 12719 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12724 : (List.range' 12724 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12729 : (List.range' 12729 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12734 : (List.range' 12734 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12739 : (List.range' 12739 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12744 : (List.range' 12744 6).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12750 : (List.range' 12750 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12755 : (List.range' 12755 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12760 : (List.range' 12760 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12765 : (List.range' 12765 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12770 : (List.range' 12770 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12775 : (List.range' 12775 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12780 : (List.range' 12780 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12785 : (List.range' 12785 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12790 : (List.range' 12790 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12795 : (List.range' 12795 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12800 : (List.range' 12800 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12805 : (List.range' 12805 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12810 : (List.range' 12810 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12815 : (List.range' 12815 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12820 : (List.range' 12820 5).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32874_12825 : (List.range' 12825 2).all (neighborCheck 32874)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32874 : (List.range' 32874 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32874 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 25 31
      (checked_append 12714 10 15
        (checked_append 12714 5 5 partners32874_12714 partners32874_12719)
        (checked_append 12724 5 10
          partners32874_12724
          (checked_append 12729 5 5 partners32874_12729 partners32874_12734)))
      (checked_append 12739 16 15
        (checked_append 12739 5 11
          partners32874_12739
          (checked_append 12744 6 5 partners32874_12744 partners32874_12750))
        (checked_append 12755 5 10
          partners32874_12755
          (checked_append 12760 5 5 partners32874_12760 partners32874_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32874_12770
          (checked_append 12775 5 5 partners32874_12775 partners32874_12780))
        (checked_append 12785 5 10
          partners32874_12785
          (checked_append 12790 5 5 partners32874_12790 partners32874_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32874_12800
          (checked_append 12805 5 5 partners32874_12805 partners32874_12810))
        (checked_append 12815 5 7
          partners32874_12815
          (checked_append 12820 5 2 partners32874_12820 partners32874_12825))))))

theorem coverRun32874 : (List.range' 32874 1).all checkCoverage=true :=
  cornerCoverage32874
set_option maxRecDepth 20000 in
theorem coverRun32875 : (List.range' 32875 2).all checkCoverage=true := indexed_coverage_range 32875 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32877_12714 : (List.range' 12714 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12719 : (List.range' 12719 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12724 : (List.range' 12724 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12729 : (List.range' 12729 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12734 : (List.range' 12734 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12739 : (List.range' 12739 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12744 : (List.range' 12744 6).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12750 : (List.range' 12750 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12755 : (List.range' 12755 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12760 : (List.range' 12760 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12765 : (List.range' 12765 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12770 : (List.range' 12770 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12775 : (List.range' 12775 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12780 : (List.range' 12780 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12785 : (List.range' 12785 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12790 : (List.range' 12790 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12795 : (List.range' 12795 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12800 : (List.range' 12800 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12805 : (List.range' 12805 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12810 : (List.range' 12810 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12815 : (List.range' 12815 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12820 : (List.range' 12820 5).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32877_12825 : (List.range' 12825 2).all (neighborCheck 32877)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32877 : (List.range' 32877 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32877 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 25 31
      (checked_append 12714 10 15
        (checked_append 12714 5 5 partners32877_12714 partners32877_12719)
        (checked_append 12724 5 10
          partners32877_12724
          (checked_append 12729 5 5 partners32877_12729 partners32877_12734)))
      (checked_append 12739 16 15
        (checked_append 12739 5 11
          partners32877_12739
          (checked_append 12744 6 5 partners32877_12744 partners32877_12750))
        (checked_append 12755 5 10
          partners32877_12755
          (checked_append 12760 5 5 partners32877_12760 partners32877_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32877_12770
          (checked_append 12775 5 5 partners32877_12775 partners32877_12780))
        (checked_append 12785 5 10
          partners32877_12785
          (checked_append 12790 5 5 partners32877_12790 partners32877_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32877_12800
          (checked_append 12805 5 5 partners32877_12805 partners32877_12810))
        (checked_append 12815 5 7
          partners32877_12815
          (checked_append 12820 5 2 partners32877_12820 partners32877_12825))))))

theorem coverRun32877 : (List.range' 32877 1).all checkCoverage=true :=
  cornerCoverage32877
set_option maxRecDepth 20000 in
theorem coverRun32878 : (List.range' 32878 2).all checkCoverage=true := indexed_coverage_range 32878 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar60_30 (a : Nat) (lo : 32874≤a) (hi : a<32880) : checkCoverage a=true := by
  by_cases s32877 : a<32877
  ·
    by_cases s32875 : a<32875
    ·
      exact List.all_eq_true.mp coverRun32874 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32875 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32878 : a<32878
    ·
      exact List.all_eq_true.mp coverRun32877 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32878 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
