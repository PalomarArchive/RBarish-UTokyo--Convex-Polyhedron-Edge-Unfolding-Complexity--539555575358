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
private theorem partners19599_17365 : (List.range' 17365 5).all (neighborCheck 19599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19599_17370 : (List.range' 17370 10).all (neighborCheck 19599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19599_17380 : (List.range' 17380 10).all (neighborCheck 19599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19599_17390 : (List.range' 17390 10).all (neighborCheck 19599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19599_17400 : (List.range' 17400 10).all (neighborCheck 19599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19599_17410 : (List.range' 17410 10).all (neighborCheck 19599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19599_17420 : (List.range' 17420 10).all (neighborCheck 19599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19599_17430 : (List.range' 17430 10).all (neighborCheck 19599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19599_17440 : (List.range' 17440 10).all (neighborCheck 19599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19599_17450 : (List.range' 17450 10).all (neighborCheck 19599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19599 : (List.range' 19599 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19599 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19599_17365 partners19599_17370)
      (checked_append 17380 10 20
        partners19599_17380
        (checked_append 17390 10 10 partners19599_17390 partners19599_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19599_17410 partners19599_17420)
      (checked_append 17430 10 20
        partners19599_17430
        (checked_append 17440 10 10 partners19599_17440 partners19599_17450)))))

theorem coverRun19599 : (List.range' 19599 1).all checkCoverage=true :=
  cornerCoverage19599
set_option maxRecDepth 20000 in
theorem coverRun19600 : (List.range' 19600 2).all checkCoverage=true := indexed_coverage_range 19600 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19602_17365 : (List.range' 17365 5).all (neighborCheck 19602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19602_17370 : (List.range' 17370 10).all (neighborCheck 19602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19602_17380 : (List.range' 17380 10).all (neighborCheck 19602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19602_17390 : (List.range' 17390 10).all (neighborCheck 19602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19602_17400 : (List.range' 17400 10).all (neighborCheck 19602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19602_17410 : (List.range' 17410 10).all (neighborCheck 19602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19602_17420 : (List.range' 17420 10).all (neighborCheck 19602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19602_17430 : (List.range' 17430 10).all (neighborCheck 19602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19602_17440 : (List.range' 17440 10).all (neighborCheck 19602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19602_17450 : (List.range' 17450 10).all (neighborCheck 19602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19602 : (List.range' 19602 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19602 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19602_17365 partners19602_17370)
      (checked_append 17380 10 20
        partners19602_17380
        (checked_append 17390 10 10 partners19602_17390 partners19602_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19602_17410 partners19602_17420)
      (checked_append 17430 10 20
        partners19602_17430
        (checked_append 17440 10 10 partners19602_17440 partners19602_17450)))))

theorem coverRun19602 : (List.range' 19602 1).all checkCoverage=true :=
  cornerCoverage19602
set_option maxRecDepth 20000 in
theorem coverRun19603 : (List.range' 19603 2).all checkCoverage=true := indexed_coverage_range 19603 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19605_17365 : (List.range' 17365 5).all (neighborCheck 19605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19605_17370 : (List.range' 17370 10).all (neighborCheck 19605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19605_17380 : (List.range' 17380 10).all (neighborCheck 19605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19605_17390 : (List.range' 17390 10).all (neighborCheck 19605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19605_17400 : (List.range' 17400 10).all (neighborCheck 19605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19605_17410 : (List.range' 17410 10).all (neighborCheck 19605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19605_17420 : (List.range' 17420 10).all (neighborCheck 19605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19605_17430 : (List.range' 17430 10).all (neighborCheck 19605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19605_17440 : (List.range' 17440 10).all (neighborCheck 19605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19605_17450 : (List.range' 17450 10).all (neighborCheck 19605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19605 : (List.range' 19605 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19605 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19605_17365 partners19605_17370)
      (checked_append 17380 10 20
        partners19605_17380
        (checked_append 17390 10 10 partners19605_17390 partners19605_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19605_17410 partners19605_17420)
      (checked_append 17430 10 20
        partners19605_17430
        (checked_append 17440 10 10 partners19605_17440 partners19605_17450)))))

theorem coverRun19605 : (List.range' 19605 1).all checkCoverage=true :=
  cornerCoverage19605
set_option maxRecDepth 20000 in
theorem coverRun19606 : (List.range' 19606 2).all checkCoverage=true := indexed_coverage_range 19606 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19608_17365 : (List.range' 17365 5).all (neighborCheck 19608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19608_17370 : (List.range' 17370 10).all (neighborCheck 19608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19608_17380 : (List.range' 17380 10).all (neighborCheck 19608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19608_17390 : (List.range' 17390 10).all (neighborCheck 19608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19608_17400 : (List.range' 17400 10).all (neighborCheck 19608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19608_17410 : (List.range' 17410 10).all (neighborCheck 19608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19608_17420 : (List.range' 17420 10).all (neighborCheck 19608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19608_17430 : (List.range' 17430 10).all (neighborCheck 19608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19608_17440 : (List.range' 17440 10).all (neighborCheck 19608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19608_17450 : (List.range' 17450 10).all (neighborCheck 19608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19608 : (List.range' 19608 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19608 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19608_17365 partners19608_17370)
      (checked_append 17380 10 20
        partners19608_17380
        (checked_append 17390 10 10 partners19608_17390 partners19608_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19608_17410 partners19608_17420)
      (checked_append 17430 10 20
        partners19608_17430
        (checked_append 17440 10 10 partners19608_17440 partners19608_17450)))))

theorem coverRun19608 : (List.range' 19608 1).all checkCoverage=true :=
  cornerCoverage19608
set_option maxRecDepth 20000 in
theorem coverRun19609 : (List.range' 19609 2).all checkCoverage=true := indexed_coverage_range 19609 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19611_17365 : (List.range' 17365 5).all (neighborCheck 19611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19611_17370 : (List.range' 17370 10).all (neighborCheck 19611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19611_17380 : (List.range' 17380 10).all (neighborCheck 19611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19611_17390 : (List.range' 17390 10).all (neighborCheck 19611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19611_17400 : (List.range' 17400 10).all (neighborCheck 19611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19611_17410 : (List.range' 17410 10).all (neighborCheck 19611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19611_17420 : (List.range' 17420 10).all (neighborCheck 19611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19611_17430 : (List.range' 17430 10).all (neighborCheck 19611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19611_17440 : (List.range' 17440 10).all (neighborCheck 19611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19611_17450 : (List.range' 17450 10).all (neighborCheck 19611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19611 : (List.range' 19611 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19611 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19611_17365 partners19611_17370)
      (checked_append 17380 10 20
        partners19611_17380
        (checked_append 17390 10 10 partners19611_17390 partners19611_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19611_17410 partners19611_17420)
      (checked_append 17430 10 20
        partners19611_17430
        (checked_append 17440 10 10 partners19611_17440 partners19611_17450)))))

theorem coverRun19611 : (List.range' 19611 1).all checkCoverage=true :=
  cornerCoverage19611
set_option maxRecDepth 20000 in
theorem coverRun19612 : (List.range' 19612 16).all checkCoverage=true := indexed_coverage_range 19612 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19628 : (List.range' 19628 16).all checkCoverage=true := indexed_coverage_range 19628 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19644 : (List.range' 19644 16).all checkCoverage=true := indexed_coverage_range 19644 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19660 : (List.range' 19660 16).all checkCoverage=true := indexed_coverage_range 19660 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19676 : (List.range' 19676 16).all checkCoverage=true := indexed_coverage_range 19676 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19692 : (List.range' 19692 16).all checkCoverage=true := indexed_coverage_range 19692 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19708 : (List.range' 19708 16).all checkCoverage=true := indexed_coverage_range 19708 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19724 : (List.range' 19724 16).all checkCoverage=true := indexed_coverage_range 19724 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19740 : (List.range' 19740 16).all checkCoverage=true := indexed_coverage_range 19740 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19756 : (List.range' 19756 16).all checkCoverage=true := indexed_coverage_range 19756 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19772 : (List.range' 19772 7).all checkCoverage=true := indexed_coverage_range 19772 7 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar36_2 (a : Nat) (lo : 19599≤a) (hi : a<19779) : checkCoverage a=true := by
  by_cases s19628 : a<19628
  ·
    by_cases s19606 : a<19606
    ·
      by_cases s19602 : a<19602
      ·
        by_cases s19600 : a<19600
        ·
          exact List.all_eq_true.mp coverRun19599 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19603 : a<19603
        ·
          exact List.all_eq_true.mp coverRun19602 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19605 : a<19605
          ·
            exact List.all_eq_true.mp coverRun19603 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19605 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19609 : a<19609
      ·
        by_cases s19608 : a<19608
        ·
          exact List.all_eq_true.mp coverRun19606 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19608 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19611 : a<19611
        ·
          exact List.all_eq_true.mp coverRun19609 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19612 : a<19612
          ·
            exact List.all_eq_true.mp coverRun19611 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19612 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s19708 : a<19708
    ·
      by_cases s19660 : a<19660
      ·
        by_cases s19644 : a<19644
        ·
          exact List.all_eq_true.mp coverRun19628 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19676 : a<19676
        ·
          exact List.all_eq_true.mp coverRun19660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19692 : a<19692
          ·
            exact List.all_eq_true.mp coverRun19676 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19740 : a<19740
      ·
        by_cases s19724 : a<19724
        ·
          exact List.all_eq_true.mp coverRun19708 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19724 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19756 : a<19756
        ·
          exact List.all_eq_true.mp coverRun19740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19772 : a<19772
          ·
            exact List.all_eq_true.mp coverRun19756 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19772 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
