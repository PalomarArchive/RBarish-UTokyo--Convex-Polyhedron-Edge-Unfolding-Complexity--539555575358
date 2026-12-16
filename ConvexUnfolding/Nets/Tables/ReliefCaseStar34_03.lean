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
private theorem partners18738_17365 : (List.range' 17365 5).all (neighborCheck 18738)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18738_17370 : (List.range' 17370 10).all (neighborCheck 18738)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18738_17380 : (List.range' 17380 10).all (neighborCheck 18738)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18738_17390 : (List.range' 17390 10).all (neighborCheck 18738)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18738_17400 : (List.range' 17400 10).all (neighborCheck 18738)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18738_17410 : (List.range' 17410 10).all (neighborCheck 18738)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18738_17420 : (List.range' 17420 10).all (neighborCheck 18738)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18738_17430 : (List.range' 17430 10).all (neighborCheck 18738)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18738_17440 : (List.range' 17440 10).all (neighborCheck 18738)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18738_17450 : (List.range' 17450 10).all (neighborCheck 18738)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage18738 : (List.range' 18738 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 18738 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners18738_17365 partners18738_17370)
      (checked_append 17380 10 20
        partners18738_17380
        (checked_append 17390 10 10 partners18738_17390 partners18738_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners18738_17410 partners18738_17420)
      (checked_append 17430 10 20
        partners18738_17430
        (checked_append 17440 10 10 partners18738_17440 partners18738_17450)))))

theorem coverRun18738 : (List.range' 18738 1).all checkCoverage=true :=
  cornerCoverage18738
set_option maxRecDepth 20000 in
theorem coverRun18739 : (List.range' 18739 2).all checkCoverage=true := indexed_coverage_range 18739 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners18741_17365 : (List.range' 17365 5).all (neighborCheck 18741)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18741_17370 : (List.range' 17370 10).all (neighborCheck 18741)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18741_17380 : (List.range' 17380 10).all (neighborCheck 18741)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18741_17390 : (List.range' 17390 10).all (neighborCheck 18741)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18741_17400 : (List.range' 17400 10).all (neighborCheck 18741)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18741_17410 : (List.range' 17410 10).all (neighborCheck 18741)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18741_17420 : (List.range' 17420 10).all (neighborCheck 18741)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18741_17430 : (List.range' 17430 10).all (neighborCheck 18741)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18741_17440 : (List.range' 17440 10).all (neighborCheck 18741)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18741_17450 : (List.range' 17450 10).all (neighborCheck 18741)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage18741 : (List.range' 18741 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 18741 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners18741_17365 partners18741_17370)
      (checked_append 17380 10 20
        partners18741_17380
        (checked_append 17390 10 10 partners18741_17390 partners18741_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners18741_17410 partners18741_17420)
      (checked_append 17430 10 20
        partners18741_17430
        (checked_append 17440 10 10 partners18741_17440 partners18741_17450)))))

theorem coverRun18741 : (List.range' 18741 1).all checkCoverage=true :=
  cornerCoverage18741
set_option maxRecDepth 20000 in
theorem coverRun18742 : (List.range' 18742 2).all checkCoverage=true := indexed_coverage_range 18742 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners18744_17365 : (List.range' 17365 5).all (neighborCheck 18744)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18744_17370 : (List.range' 17370 10).all (neighborCheck 18744)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18744_17380 : (List.range' 17380 10).all (neighborCheck 18744)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18744_17390 : (List.range' 17390 10).all (neighborCheck 18744)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18744_17400 : (List.range' 17400 10).all (neighborCheck 18744)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18744_17410 : (List.range' 17410 10).all (neighborCheck 18744)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18744_17420 : (List.range' 17420 10).all (neighborCheck 18744)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18744_17430 : (List.range' 17430 10).all (neighborCheck 18744)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18744_17440 : (List.range' 17440 10).all (neighborCheck 18744)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18744_17450 : (List.range' 17450 10).all (neighborCheck 18744)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage18744 : (List.range' 18744 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 18744 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners18744_17365 partners18744_17370)
      (checked_append 17380 10 20
        partners18744_17380
        (checked_append 17390 10 10 partners18744_17390 partners18744_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners18744_17410 partners18744_17420)
      (checked_append 17430 10 20
        partners18744_17430
        (checked_append 17440 10 10 partners18744_17440 partners18744_17450)))))

theorem coverRun18744 : (List.range' 18744 1).all checkCoverage=true :=
  cornerCoverage18744
set_option maxRecDepth 20000 in
theorem coverRun18745 : (List.range' 18745 16).all checkCoverage=true := indexed_coverage_range 18745 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18761 : (List.range' 18761 16).all checkCoverage=true := indexed_coverage_range 18761 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18777 : (List.range' 18777 16).all checkCoverage=true := indexed_coverage_range 18777 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18793 : (List.range' 18793 16).all checkCoverage=true := indexed_coverage_range 18793 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18809 : (List.range' 18809 16).all checkCoverage=true := indexed_coverage_range 18809 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18825 : (List.range' 18825 16).all checkCoverage=true := indexed_coverage_range 18825 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18841 : (List.range' 18841 16).all checkCoverage=true := indexed_coverage_range 18841 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18857 : (List.range' 18857 16).all checkCoverage=true := indexed_coverage_range 18857 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18873 : (List.range' 18873 16).all checkCoverage=true := indexed_coverage_range 18873 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18889 : (List.range' 18889 11).all checkCoverage=true := indexed_coverage_range 18889 11 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar34_3 (a : Nat) (lo : 18738≤a) (hi : a<18900) : checkCoverage a=true := by
  by_cases s18777 : a<18777
  ·
    by_cases s18742 : a<18742
    ·
      by_cases s18739 : a<18739
      ·
        exact List.all_eq_true.mp coverRun18738 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18741 : a<18741
        ·
          exact List.all_eq_true.mp coverRun18739 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18741 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18745 : a<18745
      ·
        by_cases s18744 : a<18744
        ·
          exact List.all_eq_true.mp coverRun18742 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18761 : a<18761
        ·
          exact List.all_eq_true.mp coverRun18745 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18761 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s18841 : a<18841
    ·
      by_cases s18809 : a<18809
      ·
        by_cases s18793 : a<18793
        ·
          exact List.all_eq_true.mp coverRun18777 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18793 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18825 : a<18825
        ·
          exact List.all_eq_true.mp coverRun18809 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18825 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18873 : a<18873
      ·
        by_cases s18857 : a<18857
        ·
          exact List.all_eq_true.mp coverRun18841 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18857 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18889 : a<18889
        ·
          exact List.all_eq_true.mp coverRun18873 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18889 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
