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
private theorem partners32862_12714 : (List.range' 12714 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12719 : (List.range' 12719 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12724 : (List.range' 12724 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12729 : (List.range' 12729 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12734 : (List.range' 12734 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12739 : (List.range' 12739 6).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12745 : (List.range' 12745 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12750 : (List.range' 12750 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12755 : (List.range' 12755 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12760 : (List.range' 12760 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12765 : (List.range' 12765 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12770 : (List.range' 12770 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12775 : (List.range' 12775 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12780 : (List.range' 12780 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12785 : (List.range' 12785 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12790 : (List.range' 12790 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12795 : (List.range' 12795 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12800 : (List.range' 12800 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12805 : (List.range' 12805 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12810 : (List.range' 12810 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12815 : (List.range' 12815 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12820 : (List.range' 12820 5).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32862_12825 : (List.range' 12825 2).all (neighborCheck 32862)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32862 : (List.range' 32862 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32862 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 25 31
      (checked_append 12714 10 15
        (checked_append 12714 5 5 partners32862_12714 partners32862_12719)
        (checked_append 12724 5 10
          partners32862_12724
          (checked_append 12729 5 5 partners32862_12729 partners32862_12734)))
      (checked_append 12739 16 15
        (checked_append 12739 6 10
          partners32862_12739
          (checked_append 12745 5 5 partners32862_12745 partners32862_12750))
        (checked_append 12755 5 10
          partners32862_12755
          (checked_append 12760 5 5 partners32862_12760 partners32862_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32862_12770
          (checked_append 12775 5 5 partners32862_12775 partners32862_12780))
        (checked_append 12785 5 10
          partners32862_12785
          (checked_append 12790 5 5 partners32862_12790 partners32862_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32862_12800
          (checked_append 12805 5 5 partners32862_12805 partners32862_12810))
        (checked_append 12815 5 7
          partners32862_12815
          (checked_append 12820 5 2 partners32862_12820 partners32862_12825))))))

theorem coverRun32862 : (List.range' 32862 1).all checkCoverage=true :=
  cornerCoverage32862
set_option maxRecDepth 20000 in
private theorem partners32863_14750 : (List.range' 14750 6).all (neighborCheck 32863)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32863_14756 : (List.range' 14756 5).all (neighborCheck 32863)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32863_14761 : (List.range' 14761 5).all (neighborCheck 32863)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32863_14766 : (List.range' 14766 5).all (neighborCheck 32863)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32863 : (List.range' 32863 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32863 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 11 10
    (checked_append 14750 6 5 partners32863_14750 partners32863_14756)
    (checked_append 14761 5 5 partners32863_14761 partners32863_14766)))

theorem coverRun32863 : (List.range' 32863 1).all checkCoverage=true :=
  cornerCoverage32863
set_option maxRecDepth 20000 in
theorem coverRun32864 : (List.range' 32864 1).all checkCoverage=true := indexed_coverage_range 32864 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32865_12714 : (List.range' 12714 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12719 : (List.range' 12719 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12724 : (List.range' 12724 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12729 : (List.range' 12729 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12734 : (List.range' 12734 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12739 : (List.range' 12739 6).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12745 : (List.range' 12745 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12750 : (List.range' 12750 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12755 : (List.range' 12755 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12760 : (List.range' 12760 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12765 : (List.range' 12765 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12770 : (List.range' 12770 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12775 : (List.range' 12775 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12780 : (List.range' 12780 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12785 : (List.range' 12785 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12790 : (List.range' 12790 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12795 : (List.range' 12795 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12800 : (List.range' 12800 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12805 : (List.range' 12805 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12810 : (List.range' 12810 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12815 : (List.range' 12815 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12820 : (List.range' 12820 5).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32865_12825 : (List.range' 12825 2).all (neighborCheck 32865)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32865 : (List.range' 32865 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32865 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 25 31
      (checked_append 12714 10 15
        (checked_append 12714 5 5 partners32865_12714 partners32865_12719)
        (checked_append 12724 5 10
          partners32865_12724
          (checked_append 12729 5 5 partners32865_12729 partners32865_12734)))
      (checked_append 12739 16 15
        (checked_append 12739 6 10
          partners32865_12739
          (checked_append 12745 5 5 partners32865_12745 partners32865_12750))
        (checked_append 12755 5 10
          partners32865_12755
          (checked_append 12760 5 5 partners32865_12760 partners32865_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32865_12770
          (checked_append 12775 5 5 partners32865_12775 partners32865_12780))
        (checked_append 12785 5 10
          partners32865_12785
          (checked_append 12790 5 5 partners32865_12790 partners32865_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32865_12800
          (checked_append 12805 5 5 partners32865_12805 partners32865_12810))
        (checked_append 12815 5 7
          partners32865_12815
          (checked_append 12820 5 2 partners32865_12820 partners32865_12825))))))

theorem coverRun32865 : (List.range' 32865 1).all checkCoverage=true :=
  cornerCoverage32865
set_option maxRecDepth 20000 in
theorem coverRun32866 : (List.range' 32866 2).all checkCoverage=true := indexed_coverage_range 32866 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar60_28 (a : Nat) (lo : 32862≤a) (hi : a<32868) : checkCoverage a=true := by
  by_cases s32864 : a<32864
  ·
    by_cases s32863 : a<32863
    ·
      exact List.all_eq_true.mp coverRun32862 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32863 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32865 : a<32865
    ·
      exact List.all_eq_true.mp coverRun32864 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32866 : a<32866
      ·
        exact List.all_eq_true.mp coverRun32865 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32866 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
