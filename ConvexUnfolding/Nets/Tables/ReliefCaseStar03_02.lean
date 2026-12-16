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
private theorem partners1725_12714 : (List.range' 12714 5).all (neighborCheck 1725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1725_12719 : (List.range' 12719 5).all (neighborCheck 1725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1725_12724 : (List.range' 12724 5).all (neighborCheck 1725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1725_12729 : (List.range' 12729 5).all (neighborCheck 1725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1725_12734 : (List.range' 12734 5).all (neighborCheck 1725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1725_12739 : (List.range' 12739 5).all (neighborCheck 1725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1725_12744 : (List.range' 12744 6).all (neighborCheck 1725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1725_12750 : (List.range' 12750 10).all (neighborCheck 1725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1725_12760 : (List.range' 12760 10).all (neighborCheck 1725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1725_12770 : (List.range' 12770 10).all (neighborCheck 1725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1725_12780 : (List.range' 12780 10).all (neighborCheck 1725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1725_12790 : (List.range' 12790 10).all (neighborCheck 1725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1725_12800 : (List.range' 12800 10).all (neighborCheck 1725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1725_12810 : (List.range' 12810 10).all (neighborCheck 1725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1725_12820 : (List.range' 12820 7).all (neighborCheck 1725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1725 : (List.range' 1725 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1725 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners1725_12714
        (checked_append 12719 5 5 partners1725_12719 partners1725_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners1725_12729 partners1725_12734)
        (checked_append 12739 5 6 partners1725_12739 partners1725_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners1725_12750 partners1725_12760)
        (checked_append 12770 10 10 partners1725_12770 partners1725_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners1725_12790 partners1725_12800)
        (checked_append 12810 10 7 partners1725_12810 partners1725_12820)))))

theorem coverRun1725 : (List.range' 1725 1).all checkCoverage=true :=
  cornerCoverage1725
set_option maxRecDepth 20000 in
theorem coverRun1726 : (List.range' 1726 2).all checkCoverage=true := indexed_coverage_range 1726 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1728_12714 : (List.range' 12714 5).all (neighborCheck 1728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1728_12719 : (List.range' 12719 5).all (neighborCheck 1728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1728_12724 : (List.range' 12724 5).all (neighborCheck 1728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1728_12729 : (List.range' 12729 5).all (neighborCheck 1728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1728_12734 : (List.range' 12734 5).all (neighborCheck 1728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1728_12739 : (List.range' 12739 5).all (neighborCheck 1728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1728_12744 : (List.range' 12744 6).all (neighborCheck 1728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1728_12750 : (List.range' 12750 10).all (neighborCheck 1728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1728_12760 : (List.range' 12760 10).all (neighborCheck 1728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1728_12770 : (List.range' 12770 10).all (neighborCheck 1728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1728_12780 : (List.range' 12780 10).all (neighborCheck 1728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1728_12790 : (List.range' 12790 10).all (neighborCheck 1728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1728_12800 : (List.range' 12800 10).all (neighborCheck 1728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1728_12810 : (List.range' 12810 10).all (neighborCheck 1728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1728_12820 : (List.range' 12820 7).all (neighborCheck 1728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1728 : (List.range' 1728 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1728 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners1728_12714
        (checked_append 12719 5 5 partners1728_12719 partners1728_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners1728_12729 partners1728_12734)
        (checked_append 12739 5 6 partners1728_12739 partners1728_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners1728_12750 partners1728_12760)
        (checked_append 12770 10 10 partners1728_12770 partners1728_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners1728_12790 partners1728_12800)
        (checked_append 12810 10 7 partners1728_12810 partners1728_12820)))))

theorem coverRun1728 : (List.range' 1728 1).all checkCoverage=true :=
  cornerCoverage1728
set_option maxRecDepth 20000 in
theorem coverRun1729 : (List.range' 1729 2).all checkCoverage=true := indexed_coverage_range 1729 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1731_12714 : (List.range' 12714 5).all (neighborCheck 1731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1731_12719 : (List.range' 12719 5).all (neighborCheck 1731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1731_12724 : (List.range' 12724 5).all (neighborCheck 1731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1731_12729 : (List.range' 12729 5).all (neighborCheck 1731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1731_12734 : (List.range' 12734 5).all (neighborCheck 1731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1731_12739 : (List.range' 12739 5).all (neighborCheck 1731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1731_12744 : (List.range' 12744 6).all (neighborCheck 1731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1731_12750 : (List.range' 12750 10).all (neighborCheck 1731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1731_12760 : (List.range' 12760 10).all (neighborCheck 1731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1731_12770 : (List.range' 12770 10).all (neighborCheck 1731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1731_12780 : (List.range' 12780 10).all (neighborCheck 1731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1731_12790 : (List.range' 12790 10).all (neighborCheck 1731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1731_12800 : (List.range' 12800 10).all (neighborCheck 1731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1731_12810 : (List.range' 12810 10).all (neighborCheck 1731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1731_12820 : (List.range' 12820 7).all (neighborCheck 1731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1731 : (List.range' 1731 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1731 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners1731_12714
        (checked_append 12719 5 5 partners1731_12719 partners1731_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners1731_12729 partners1731_12734)
        (checked_append 12739 5 6 partners1731_12739 partners1731_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners1731_12750 partners1731_12760)
        (checked_append 12770 10 10 partners1731_12770 partners1731_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners1731_12790 partners1731_12800)
        (checked_append 12810 10 7 partners1731_12810 partners1731_12820)))))

theorem coverRun1731 : (List.range' 1731 1).all checkCoverage=true :=
  cornerCoverage1731
set_option maxRecDepth 20000 in
theorem coverRun1732 : (List.range' 1732 2).all checkCoverage=true := indexed_coverage_range 1732 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners1734_12714 : (List.range' 12714 5).all (neighborCheck 1734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1734_12719 : (List.range' 12719 5).all (neighborCheck 1734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1734_12724 : (List.range' 12724 5).all (neighborCheck 1734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1734_12729 : (List.range' 12729 5).all (neighborCheck 1734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1734_12734 : (List.range' 12734 5).all (neighborCheck 1734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1734_12739 : (List.range' 12739 5).all (neighborCheck 1734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1734_12744 : (List.range' 12744 6).all (neighborCheck 1734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1734_12750 : (List.range' 12750 10).all (neighborCheck 1734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1734_12760 : (List.range' 12760 10).all (neighborCheck 1734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1734_12770 : (List.range' 12770 10).all (neighborCheck 1734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1734_12780 : (List.range' 12780 10).all (neighborCheck 1734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1734_12790 : (List.range' 12790 10).all (neighborCheck 1734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1734_12800 : (List.range' 12800 10).all (neighborCheck 1734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1734_12810 : (List.range' 12810 10).all (neighborCheck 1734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners1734_12820 : (List.range' 12820 7).all (neighborCheck 1734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage1734 : (List.range' 1734 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 1734 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners1734_12714
        (checked_append 12719 5 5 partners1734_12719 partners1734_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners1734_12729 partners1734_12734)
        (checked_append 12739 5 6 partners1734_12739 partners1734_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners1734_12750 partners1734_12760)
        (checked_append 12770 10 10 partners1734_12770 partners1734_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners1734_12790 partners1734_12800)
        (checked_append 12810 10 7 partners1734_12810 partners1734_12820)))))

theorem coverRun1734 : (List.range' 1734 1).all checkCoverage=true :=
  cornerCoverage1734
set_option maxRecDepth 20000 in
theorem coverRun1735 : (List.range' 1735 2).all checkCoverage=true := indexed_coverage_range 1735 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar3_2 (a : Nat) (lo : 1725≤a) (hi : a<1737) : checkCoverage a=true := by
  by_cases s1731 : a<1731
  ·
    by_cases s1728 : a<1728
    ·
      by_cases s1726 : a<1726
      ·
        exact List.all_eq_true.mp coverRun1725 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1726 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1729 : a<1729
      ·
        exact List.all_eq_true.mp coverRun1728 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1729 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1734 : a<1734
    ·
      by_cases s1732 : a<1732
      ·
        exact List.all_eq_true.mp coverRun1731 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1732 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1735 : a<1735
      ·
        exact List.all_eq_true.mp coverRun1734 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun1735 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
