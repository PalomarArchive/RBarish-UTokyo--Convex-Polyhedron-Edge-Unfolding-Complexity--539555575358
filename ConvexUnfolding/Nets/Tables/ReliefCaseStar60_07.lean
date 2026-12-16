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
private theorem partners32442_12714 : (List.range' 12714 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12719 : (List.range' 12719 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12724 : (List.range' 12724 6).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12730 : (List.range' 12730 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12735 : (List.range' 12735 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12740 : (List.range' 12740 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12745 : (List.range' 12745 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12750 : (List.range' 12750 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12755 : (List.range' 12755 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12760 : (List.range' 12760 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12765 : (List.range' 12765 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12770 : (List.range' 12770 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12775 : (List.range' 12775 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12780 : (List.range' 12780 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12785 : (List.range' 12785 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12790 : (List.range' 12790 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12795 : (List.range' 12795 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12800 : (List.range' 12800 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12805 : (List.range' 12805 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12810 : (List.range' 12810 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12815 : (List.range' 12815 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12820 : (List.range' 12820 5).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32442_12825 : (List.range' 12825 2).all (neighborCheck 32442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32442 : (List.range' 32442 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32442 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 10 16
        (checked_append 12714 5 5 partners32442_12714 partners32442_12719)
        (checked_append 12724 6 10
          partners32442_12724
          (checked_append 12730 5 5 partners32442_12730 partners32442_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32442_12740
          (checked_append 12745 5 5 partners32442_12745 partners32442_12750))
        (checked_append 12755 5 10
          partners32442_12755
          (checked_append 12760 5 5 partners32442_12760 partners32442_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32442_12770
          (checked_append 12775 5 5 partners32442_12775 partners32442_12780))
        (checked_append 12785 5 10
          partners32442_12785
          (checked_append 12790 5 5 partners32442_12790 partners32442_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32442_12800
          (checked_append 12805 5 5 partners32442_12805 partners32442_12810))
        (checked_append 12815 5 7
          partners32442_12815
          (checked_append 12820 5 2 partners32442_12820 partners32442_12825))))))

theorem coverRun32442 : (List.range' 32442 1).all checkCoverage=true :=
  cornerCoverage32442
set_option maxRecDepth 20000 in
theorem coverRun32443 : (List.range' 32443 2).all checkCoverage=true := indexed_coverage_range 32443 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32445_12714 : (List.range' 12714 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12719 : (List.range' 12719 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12724 : (List.range' 12724 6).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12730 : (List.range' 12730 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12735 : (List.range' 12735 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12740 : (List.range' 12740 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12745 : (List.range' 12745 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12750 : (List.range' 12750 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12755 : (List.range' 12755 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12760 : (List.range' 12760 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12765 : (List.range' 12765 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12770 : (List.range' 12770 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12775 : (List.range' 12775 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12780 : (List.range' 12780 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12785 : (List.range' 12785 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12790 : (List.range' 12790 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12795 : (List.range' 12795 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12800 : (List.range' 12800 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12805 : (List.range' 12805 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12810 : (List.range' 12810 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12815 : (List.range' 12815 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12820 : (List.range' 12820 5).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32445_12825 : (List.range' 12825 2).all (neighborCheck 32445)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32445 : (List.range' 32445 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32445 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 10 16
        (checked_append 12714 5 5 partners32445_12714 partners32445_12719)
        (checked_append 12724 6 10
          partners32445_12724
          (checked_append 12730 5 5 partners32445_12730 partners32445_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32445_12740
          (checked_append 12745 5 5 partners32445_12745 partners32445_12750))
        (checked_append 12755 5 10
          partners32445_12755
          (checked_append 12760 5 5 partners32445_12760 partners32445_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32445_12770
          (checked_append 12775 5 5 partners32445_12775 partners32445_12780))
        (checked_append 12785 5 10
          partners32445_12785
          (checked_append 12790 5 5 partners32445_12790 partners32445_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32445_12800
          (checked_append 12805 5 5 partners32445_12805 partners32445_12810))
        (checked_append 12815 5 7
          partners32445_12815
          (checked_append 12820 5 2 partners32445_12820 partners32445_12825))))))

theorem coverRun32445 : (List.range' 32445 1).all checkCoverage=true :=
  cornerCoverage32445
set_option maxRecDepth 20000 in
theorem coverRun32446 : (List.range' 32446 2).all checkCoverage=true := indexed_coverage_range 32446 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar60_7 (a : Nat) (lo : 32442≤a) (hi : a<32448) : checkCoverage a=true := by
  by_cases s32445 : a<32445
  ·
    by_cases s32443 : a<32443
    ·
      exact List.all_eq_true.mp coverRun32442 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32443 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32446 : a<32446
    ·
      exact List.all_eq_true.mp coverRun32445 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32446 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
