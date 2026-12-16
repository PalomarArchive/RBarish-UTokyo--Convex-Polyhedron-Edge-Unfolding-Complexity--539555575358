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
private theorem partners32868_12714 : (List.range' 12714 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12719 : (List.range' 12719 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12724 : (List.range' 12724 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12729 : (List.range' 12729 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12734 : (List.range' 12734 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12739 : (List.range' 12739 6).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12745 : (List.range' 12745 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12750 : (List.range' 12750 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12755 : (List.range' 12755 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12760 : (List.range' 12760 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12765 : (List.range' 12765 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12770 : (List.range' 12770 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12775 : (List.range' 12775 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12780 : (List.range' 12780 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12785 : (List.range' 12785 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12790 : (List.range' 12790 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12795 : (List.range' 12795 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12800 : (List.range' 12800 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12805 : (List.range' 12805 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12810 : (List.range' 12810 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12815 : (List.range' 12815 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12820 : (List.range' 12820 5).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32868_12825 : (List.range' 12825 2).all (neighborCheck 32868)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32868 : (List.range' 32868 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32868 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 25 31
      (checked_append 12714 10 15
        (checked_append 12714 5 5 partners32868_12714 partners32868_12719)
        (checked_append 12724 5 10
          partners32868_12724
          (checked_append 12729 5 5 partners32868_12729 partners32868_12734)))
      (checked_append 12739 16 15
        (checked_append 12739 6 10
          partners32868_12739
          (checked_append 12745 5 5 partners32868_12745 partners32868_12750))
        (checked_append 12755 5 10
          partners32868_12755
          (checked_append 12760 5 5 partners32868_12760 partners32868_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32868_12770
          (checked_append 12775 5 5 partners32868_12775 partners32868_12780))
        (checked_append 12785 5 10
          partners32868_12785
          (checked_append 12790 5 5 partners32868_12790 partners32868_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32868_12800
          (checked_append 12805 5 5 partners32868_12805 partners32868_12810))
        (checked_append 12815 5 7
          partners32868_12815
          (checked_append 12820 5 2 partners32868_12820 partners32868_12825))))))

theorem coverRun32868 : (List.range' 32868 1).all checkCoverage=true :=
  cornerCoverage32868
set_option maxRecDepth 20000 in
theorem coverRun32869 : (List.range' 32869 2).all checkCoverage=true := indexed_coverage_range 32869 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32871_12714 : (List.range' 12714 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12719 : (List.range' 12719 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12724 : (List.range' 12724 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12729 : (List.range' 12729 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12734 : (List.range' 12734 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12739 : (List.range' 12739 6).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12745 : (List.range' 12745 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12750 : (List.range' 12750 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12755 : (List.range' 12755 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12760 : (List.range' 12760 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12765 : (List.range' 12765 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12770 : (List.range' 12770 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12775 : (List.range' 12775 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12780 : (List.range' 12780 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12785 : (List.range' 12785 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12790 : (List.range' 12790 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12795 : (List.range' 12795 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12800 : (List.range' 12800 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12805 : (List.range' 12805 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12810 : (List.range' 12810 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12815 : (List.range' 12815 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12820 : (List.range' 12820 5).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32871_12825 : (List.range' 12825 2).all (neighborCheck 32871)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32871 : (List.range' 32871 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32871 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 25 31
      (checked_append 12714 10 15
        (checked_append 12714 5 5 partners32871_12714 partners32871_12719)
        (checked_append 12724 5 10
          partners32871_12724
          (checked_append 12729 5 5 partners32871_12729 partners32871_12734)))
      (checked_append 12739 16 15
        (checked_append 12739 6 10
          partners32871_12739
          (checked_append 12745 5 5 partners32871_12745 partners32871_12750))
        (checked_append 12755 5 10
          partners32871_12755
          (checked_append 12760 5 5 partners32871_12760 partners32871_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32871_12770
          (checked_append 12775 5 5 partners32871_12775 partners32871_12780))
        (checked_append 12785 5 10
          partners32871_12785
          (checked_append 12790 5 5 partners32871_12790 partners32871_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32871_12800
          (checked_append 12805 5 5 partners32871_12805 partners32871_12810))
        (checked_append 12815 5 7
          partners32871_12815
          (checked_append 12820 5 2 partners32871_12820 partners32871_12825))))))

theorem coverRun32871 : (List.range' 32871 1).all checkCoverage=true :=
  cornerCoverage32871
set_option maxRecDepth 20000 in
theorem coverRun32872 : (List.range' 32872 2).all checkCoverage=true := indexed_coverage_range 32872 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar60_29 (a : Nat) (lo : 32868≤a) (hi : a<32874) : checkCoverage a=true := by
  by_cases s32871 : a<32871
  ·
    by_cases s32869 : a<32869
    ·
      exact List.all_eq_true.mp coverRun32868 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32869 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32872 : a<32872
    ·
      exact List.all_eq_true.mp coverRun32871 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32872 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
