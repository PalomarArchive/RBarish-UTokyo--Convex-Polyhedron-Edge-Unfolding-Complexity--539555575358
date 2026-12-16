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
private theorem partners32880_12714 : (List.range' 12714 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12719 : (List.range' 12719 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12724 : (List.range' 12724 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12729 : (List.range' 12729 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12734 : (List.range' 12734 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12739 : (List.range' 12739 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12744 : (List.range' 12744 6).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12750 : (List.range' 12750 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12755 : (List.range' 12755 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12760 : (List.range' 12760 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12765 : (List.range' 12765 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12770 : (List.range' 12770 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12775 : (List.range' 12775 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12780 : (List.range' 12780 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12785 : (List.range' 12785 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12790 : (List.range' 12790 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12795 : (List.range' 12795 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12800 : (List.range' 12800 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12805 : (List.range' 12805 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12810 : (List.range' 12810 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12815 : (List.range' 12815 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12820 : (List.range' 12820 5).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32880_12825 : (List.range' 12825 2).all (neighborCheck 32880)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32880 : (List.range' 32880 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32880 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 25 31
      (checked_append 12714 10 15
        (checked_append 12714 5 5 partners32880_12714 partners32880_12719)
        (checked_append 12724 5 10
          partners32880_12724
          (checked_append 12729 5 5 partners32880_12729 partners32880_12734)))
      (checked_append 12739 16 15
        (checked_append 12739 5 11
          partners32880_12739
          (checked_append 12744 6 5 partners32880_12744 partners32880_12750))
        (checked_append 12755 5 10
          partners32880_12755
          (checked_append 12760 5 5 partners32880_12760 partners32880_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32880_12770
          (checked_append 12775 5 5 partners32880_12775 partners32880_12780))
        (checked_append 12785 5 10
          partners32880_12785
          (checked_append 12790 5 5 partners32880_12790 partners32880_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32880_12800
          (checked_append 12805 5 5 partners32880_12805 partners32880_12810))
        (checked_append 12815 5 7
          partners32880_12815
          (checked_append 12820 5 2 partners32880_12820 partners32880_12825))))))

theorem coverRun32880 : (List.range' 32880 1).all checkCoverage=true :=
  cornerCoverage32880
set_option maxRecDepth 20000 in
theorem coverRun32881 : (List.range' 32881 2).all checkCoverage=true := indexed_coverage_range 32881 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32883_12714 : (List.range' 12714 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12719 : (List.range' 12719 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12724 : (List.range' 12724 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12729 : (List.range' 12729 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12734 : (List.range' 12734 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12739 : (List.range' 12739 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12744 : (List.range' 12744 6).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12750 : (List.range' 12750 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12755 : (List.range' 12755 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12760 : (List.range' 12760 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12765 : (List.range' 12765 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12770 : (List.range' 12770 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12775 : (List.range' 12775 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12780 : (List.range' 12780 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12785 : (List.range' 12785 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12790 : (List.range' 12790 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12795 : (List.range' 12795 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12800 : (List.range' 12800 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12805 : (List.range' 12805 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12810 : (List.range' 12810 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12815 : (List.range' 12815 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12820 : (List.range' 12820 5).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32883_12825 : (List.range' 12825 2).all (neighborCheck 32883)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32883 : (List.range' 32883 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32883 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 25 31
      (checked_append 12714 10 15
        (checked_append 12714 5 5 partners32883_12714 partners32883_12719)
        (checked_append 12724 5 10
          partners32883_12724
          (checked_append 12729 5 5 partners32883_12729 partners32883_12734)))
      (checked_append 12739 16 15
        (checked_append 12739 5 11
          partners32883_12739
          (checked_append 12744 6 5 partners32883_12744 partners32883_12750))
        (checked_append 12755 5 10
          partners32883_12755
          (checked_append 12760 5 5 partners32883_12760 partners32883_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32883_12770
          (checked_append 12775 5 5 partners32883_12775 partners32883_12780))
        (checked_append 12785 5 10
          partners32883_12785
          (checked_append 12790 5 5 partners32883_12790 partners32883_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32883_12800
          (checked_append 12805 5 5 partners32883_12805 partners32883_12810))
        (checked_append 12815 5 7
          partners32883_12815
          (checked_append 12820 5 2 partners32883_12820 partners32883_12825))))))

theorem coverRun32883 : (List.range' 32883 1).all checkCoverage=true :=
  cornerCoverage32883
set_option maxRecDepth 20000 in
private theorem cornerBlock32884 : (List.range' 32884 2).all checkCoverage=true := indexed_coverage_range 32884 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32886_14052 : (List.range' 14052 6).all (neighborCheck 32886)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32886_14058 : (List.range' 14058 5).all (neighborCheck 32886)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32886_14063 : (List.range' 14063 5).all (neighborCheck 32886)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32886 : (List.range' 32886 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32886 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 6 10
    partners32886_14052
    (checked_append 14058 5 5 partners32886_14058 partners32886_14063)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32887 : (List.range' 32887 1).all checkCoverage=true := indexed_coverage_range 32887 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32884 : (List.range' 32884 4).all checkCoverage=true :=
  (checked_append 32884 2 2
    cornerBlock32884
    (checked_append 32886 1 1 cornerCoverage32886 cornerBlock32887))
set_option maxRecDepth 20000 in
private theorem partners32888_14240 : (List.range' 14240 6).all (neighborCheck 32888)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32888_14246 : (List.range' 14246 5).all (neighborCheck 32888)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32888_14251 : (List.range' 14251 1).all (neighborCheck 32888)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32888 : (List.range' 32888 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32888 14240 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14240 6 6
    partners32888_14240
    (checked_append 14246 5 1 partners32888_14246 partners32888_14251)))

set_option maxRecDepth 20000 in
private theorem partners32889_14052 : (List.range' 14052 5).all (neighborCheck 32889)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32889_14057 : (List.range' 14057 6).all (neighborCheck 32889)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32889_14063 : (List.range' 14063 5).all (neighborCheck 32889)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32889 : (List.range' 32889 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32889 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 5 11
    partners32889_14052
    (checked_append 14057 6 5 partners32889_14057 partners32889_14063)))

theorem coverRun32888 : (List.range' 32888 2).all checkCoverage=true :=
  (checked_append 32888 1 1 cornerCoverage32888 cornerCoverage32889)
set_option maxRecDepth 20000 in
private theorem cornerBlock32890 : (List.range' 32890 1).all checkCoverage=true := indexed_coverage_range 32890 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32891_14750 : (List.range' 14750 6).all (neighborCheck 32891)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32891_14756 : (List.range' 14756 5).all (neighborCheck 32891)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32891_14761 : (List.range' 14761 5).all (neighborCheck 32891)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32891_14766 : (List.range' 14766 5).all (neighborCheck 32891)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32891 : (List.range' 32891 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32891 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 11 10
    (checked_append 14750 6 5 partners32891_14750 partners32891_14756)
    (checked_append 14761 5 5 partners32891_14761 partners32891_14766)))

theorem coverRun32890 : (List.range' 32890 2).all checkCoverage=true :=
  (checked_append 32890 1 1 cornerBlock32890 cornerCoverage32891)
theorem coverageStar60_31 (a : Nat) (lo : 32880≤a) (hi : a<32892) : checkCoverage a=true := by
  by_cases s32884 : a<32884
  ·
    by_cases s32881 : a<32881
    ·
      exact List.all_eq_true.mp coverRun32880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32883 : a<32883
      ·
        exact List.all_eq_true.mp coverRun32881 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32883 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32888 : a<32888
    ·
      exact List.all_eq_true.mp coverRun32884 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32890 : a<32890
      ·
        exact List.all_eq_true.mp coverRun32888 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32890 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
