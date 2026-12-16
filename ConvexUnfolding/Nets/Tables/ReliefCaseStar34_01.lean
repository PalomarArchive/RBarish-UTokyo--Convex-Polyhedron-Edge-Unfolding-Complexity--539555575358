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
theorem coverRun18540 : (List.range' 18540 16).all checkCoverage=true := indexed_coverage_range 18540 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18556 : (List.range' 18556 16).all checkCoverage=true := indexed_coverage_range 18556 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18572 : (List.range' 18572 16).all checkCoverage=true := indexed_coverage_range 18572 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18588 : (List.range' 18588 16).all checkCoverage=true := indexed_coverage_range 18588 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18604 : (List.range' 18604 16).all checkCoverage=true := indexed_coverage_range 18604 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18620 : (List.range' 18620 16).all checkCoverage=true := indexed_coverage_range 18620 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18636 : (List.range' 18636 16).all checkCoverage=true := indexed_coverage_range 18636 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18652 : (List.range' 18652 16).all checkCoverage=true := indexed_coverage_range 18652 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18668 : (List.range' 18668 16).all checkCoverage=true := indexed_coverage_range 18668 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18684 : (List.range' 18684 1).all checkCoverage=true := indexed_coverage_range 18684 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners18685_17365 : (List.range' 17365 5).all (neighborCheck 18685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18685_17370 : (List.range' 17370 10).all (neighborCheck 18685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18685_17380 : (List.range' 17380 10).all (neighborCheck 18685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18685_17390 : (List.range' 17390 10).all (neighborCheck 18685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18685_17400 : (List.range' 17400 10).all (neighborCheck 18685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18685_17410 : (List.range' 17410 10).all (neighborCheck 18685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18685_17420 : (List.range' 17420 10).all (neighborCheck 18685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18685_17430 : (List.range' 17430 10).all (neighborCheck 18685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18685_17440 : (List.range' 17440 10).all (neighborCheck 18685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18685_17450 : (List.range' 17450 10).all (neighborCheck 18685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage18685 : (List.range' 18685 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 18685 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners18685_17365 partners18685_17370)
      (checked_append 17380 10 20
        partners18685_17380
        (checked_append 17390 10 10 partners18685_17390 partners18685_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners18685_17410 partners18685_17420)
      (checked_append 17430 10 20
        partners18685_17430
        (checked_append 17440 10 10 partners18685_17440 partners18685_17450)))))

theorem coverRun18685 : (List.range' 18685 1).all checkCoverage=true :=
  cornerCoverage18685
set_option maxRecDepth 20000 in
theorem coverRun18686 : (List.range' 18686 16).all checkCoverage=true := indexed_coverage_range 18686 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18702 : (List.range' 18702 6).all checkCoverage=true := indexed_coverage_range 18702 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners18708_17365 : (List.range' 17365 5).all (neighborCheck 18708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18708_17370 : (List.range' 17370 10).all (neighborCheck 18708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18708_17380 : (List.range' 17380 10).all (neighborCheck 18708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18708_17390 : (List.range' 17390 10).all (neighborCheck 18708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18708_17400 : (List.range' 17400 10).all (neighborCheck 18708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18708_17410 : (List.range' 17410 10).all (neighborCheck 18708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18708_17420 : (List.range' 17420 10).all (neighborCheck 18708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18708_17430 : (List.range' 17430 10).all (neighborCheck 18708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18708_17440 : (List.range' 17440 10).all (neighborCheck 18708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18708_17450 : (List.range' 17450 10).all (neighborCheck 18708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage18708 : (List.range' 18708 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 18708 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners18708_17365 partners18708_17370)
      (checked_append 17380 10 20
        partners18708_17380
        (checked_append 17390 10 10 partners18708_17390 partners18708_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners18708_17410 partners18708_17420)
      (checked_append 17430 10 20
        partners18708_17430
        (checked_append 17440 10 10 partners18708_17440 partners18708_17450)))))

theorem coverRun18708 : (List.range' 18708 1).all checkCoverage=true :=
  cornerCoverage18708
set_option maxRecDepth 20000 in
theorem coverRun18709 : (List.range' 18709 2).all checkCoverage=true := indexed_coverage_range 18709 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners18711_17365 : (List.range' 17365 5).all (neighborCheck 18711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18711_17370 : (List.range' 17370 10).all (neighborCheck 18711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18711_17380 : (List.range' 17380 10).all (neighborCheck 18711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18711_17390 : (List.range' 17390 10).all (neighborCheck 18711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18711_17400 : (List.range' 17400 10).all (neighborCheck 18711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18711_17410 : (List.range' 17410 10).all (neighborCheck 18711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18711_17420 : (List.range' 17420 10).all (neighborCheck 18711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18711_17430 : (List.range' 17430 10).all (neighborCheck 18711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18711_17440 : (List.range' 17440 10).all (neighborCheck 18711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18711_17450 : (List.range' 17450 10).all (neighborCheck 18711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage18711 : (List.range' 18711 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 18711 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners18711_17365 partners18711_17370)
      (checked_append 17380 10 20
        partners18711_17380
        (checked_append 17390 10 10 partners18711_17390 partners18711_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners18711_17410 partners18711_17420)
      (checked_append 17430 10 20
        partners18711_17430
        (checked_append 17440 10 10 partners18711_17440 partners18711_17450)))))

theorem coverRun18711 : (List.range' 18711 1).all checkCoverage=true :=
  cornerCoverage18711
set_option maxRecDepth 20000 in
theorem coverRun18712 : (List.range' 18712 2).all checkCoverage=true := indexed_coverage_range 18712 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners18714_17365 : (List.range' 17365 5).all (neighborCheck 18714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18714_17370 : (List.range' 17370 10).all (neighborCheck 18714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18714_17380 : (List.range' 17380 10).all (neighborCheck 18714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18714_17390 : (List.range' 17390 10).all (neighborCheck 18714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18714_17400 : (List.range' 17400 10).all (neighborCheck 18714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18714_17410 : (List.range' 17410 10).all (neighborCheck 18714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18714_17420 : (List.range' 17420 10).all (neighborCheck 18714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18714_17430 : (List.range' 17430 10).all (neighborCheck 18714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18714_17440 : (List.range' 17440 10).all (neighborCheck 18714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18714_17450 : (List.range' 17450 10).all (neighborCheck 18714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage18714 : (List.range' 18714 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 18714 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners18714_17365 partners18714_17370)
      (checked_append 17380 10 20
        partners18714_17380
        (checked_append 17390 10 10 partners18714_17390 partners18714_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners18714_17410 partners18714_17420)
      (checked_append 17430 10 20
        partners18714_17430
        (checked_append 17440 10 10 partners18714_17440 partners18714_17450)))))

theorem coverRun18714 : (List.range' 18714 1).all checkCoverage=true :=
  cornerCoverage18714
set_option maxRecDepth 20000 in
theorem coverRun18715 : (List.range' 18715 2).all checkCoverage=true := indexed_coverage_range 18715 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners18717_17365 : (List.range' 17365 5).all (neighborCheck 18717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18717_17370 : (List.range' 17370 10).all (neighborCheck 18717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18717_17380 : (List.range' 17380 10).all (neighborCheck 18717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18717_17390 : (List.range' 17390 10).all (neighborCheck 18717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18717_17400 : (List.range' 17400 10).all (neighborCheck 18717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18717_17410 : (List.range' 17410 10).all (neighborCheck 18717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18717_17420 : (List.range' 17420 10).all (neighborCheck 18717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18717_17430 : (List.range' 17430 10).all (neighborCheck 18717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18717_17440 : (List.range' 17440 10).all (neighborCheck 18717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18717_17450 : (List.range' 17450 10).all (neighborCheck 18717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage18717 : (List.range' 18717 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 18717 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners18717_17365 partners18717_17370)
      (checked_append 17380 10 20
        partners18717_17380
        (checked_append 17390 10 10 partners18717_17390 partners18717_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners18717_17410 partners18717_17420)
      (checked_append 17430 10 20
        partners18717_17430
        (checked_append 17440 10 10 partners18717_17440 partners18717_17450)))))

theorem coverRun18717 : (List.range' 18717 1).all checkCoverage=true :=
  cornerCoverage18717
set_option maxRecDepth 20000 in
theorem coverRun18718 : (List.range' 18718 2).all checkCoverage=true := indexed_coverage_range 18718 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar34_1 (a : Nat) (lo : 18540≤a) (hi : a<18720) : checkCoverage a=true := by
  by_cases s18685 : a<18685
  ·
    by_cases s18620 : a<18620
    ·
      by_cases s18572 : a<18572
      ·
        by_cases s18556 : a<18556
        ·
          exact List.all_eq_true.mp coverRun18540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18556 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18588 : a<18588
        ·
          exact List.all_eq_true.mp coverRun18572 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18604 : a<18604
          ·
            exact List.all_eq_true.mp coverRun18588 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun18604 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18652 : a<18652
      ·
        by_cases s18636 : a<18636
        ·
          exact List.all_eq_true.mp coverRun18620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18636 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18668 : a<18668
        ·
          exact List.all_eq_true.mp coverRun18652 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18684 : a<18684
          ·
            exact List.all_eq_true.mp coverRun18668 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun18684 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s18711 : a<18711
    ·
      by_cases s18702 : a<18702
      ·
        by_cases s18686 : a<18686
        ·
          exact List.all_eq_true.mp coverRun18685 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18686 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18708 : a<18708
        ·
          exact List.all_eq_true.mp coverRun18702 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18709 : a<18709
          ·
            exact List.all_eq_true.mp coverRun18708 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun18709 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18715 : a<18715
      ·
        by_cases s18712 : a<18712
        ·
          exact List.all_eq_true.mp coverRun18711 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18714 : a<18714
          ·
            exact List.all_eq_true.mp coverRun18712 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun18714 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18717 : a<18717
        ·
          exact List.all_eq_true.mp coverRun18715 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18718 : a<18718
          ·
            exact List.all_eq_true.mp coverRun18717 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun18718 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
