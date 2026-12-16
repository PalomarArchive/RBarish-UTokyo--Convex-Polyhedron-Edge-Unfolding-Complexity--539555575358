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
private theorem partners31998_6467 : (List.range' 6467 5).all (neighborCheck 31998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31998_6472 : (List.range' 6472 5).all (neighborCheck 31998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31998_6477 : (List.range' 6477 5).all (neighborCheck 31998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31998_6482 : (List.range' 6482 5).all (neighborCheck 31998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31998_6487 : (List.range' 6487 5).all (neighborCheck 31998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31998_6492 : (List.range' 6492 5).all (neighborCheck 31998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31998_6497 : (List.range' 6497 7).all (neighborCheck 31998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31998_6504 : (List.range' 6504 10).all (neighborCheck 31998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31998_6514 : (List.range' 6514 10).all (neighborCheck 31998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31998_6524 : (List.range' 6524 10).all (neighborCheck 31998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31998_6534 : (List.range' 6534 10).all (neighborCheck 31998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31998_6544 : (List.range' 6544 10).all (neighborCheck 31998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31998_6554 : (List.range' 6554 10).all (neighborCheck 31998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31998_6564 : (List.range' 6564 6).all (neighborCheck 31998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31998 : (List.range' 31998 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31998 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners31998_6467
        (checked_append 6472 5 5 partners31998_6472 partners31998_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners31998_6482 partners31998_6487)
        (checked_append 6492 5 7 partners31998_6492 partners31998_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners31998_6504
        (checked_append 6514 10 10 partners31998_6514 partners31998_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners31998_6534 partners31998_6544)
        (checked_append 6554 10 6 partners31998_6554 partners31998_6564)))))

theorem coverRun31998 : (List.range' 31998 1).all checkCoverage=true :=
  cornerCoverage31998
set_option maxRecDepth 20000 in
theorem coverRun31999 : (List.range' 31999 2).all checkCoverage=true := indexed_coverage_range 31999 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32001_6467 : (List.range' 6467 5).all (neighborCheck 32001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32001_6472 : (List.range' 6472 5).all (neighborCheck 32001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32001_6477 : (List.range' 6477 5).all (neighborCheck 32001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32001_6482 : (List.range' 6482 5).all (neighborCheck 32001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32001_6487 : (List.range' 6487 5).all (neighborCheck 32001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32001_6492 : (List.range' 6492 5).all (neighborCheck 32001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32001_6497 : (List.range' 6497 7).all (neighborCheck 32001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32001_6504 : (List.range' 6504 10).all (neighborCheck 32001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32001_6514 : (List.range' 6514 10).all (neighborCheck 32001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32001_6524 : (List.range' 6524 10).all (neighborCheck 32001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32001_6534 : (List.range' 6534 10).all (neighborCheck 32001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32001_6544 : (List.range' 6544 10).all (neighborCheck 32001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32001_6554 : (List.range' 6554 10).all (neighborCheck 32001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32001_6564 : (List.range' 6564 6).all (neighborCheck 32001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32001 : (List.range' 32001 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32001 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners32001_6467
        (checked_append 6472 5 5 partners32001_6472 partners32001_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners32001_6482 partners32001_6487)
        (checked_append 6492 5 7 partners32001_6492 partners32001_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners32001_6504
        (checked_append 6514 10 10 partners32001_6514 partners32001_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners32001_6534 partners32001_6544)
        (checked_append 6554 10 6 partners32001_6554 partners32001_6564)))))

theorem coverRun32001 : (List.range' 32001 1).all checkCoverage=true :=
  cornerCoverage32001
set_option maxRecDepth 20000 in
theorem coverRun32002 : (List.range' 32002 2).all checkCoverage=true := indexed_coverage_range 32002 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32004_6467 : (List.range' 6467 5).all (neighborCheck 32004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32004_6472 : (List.range' 6472 5).all (neighborCheck 32004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32004_6477 : (List.range' 6477 5).all (neighborCheck 32004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32004_6482 : (List.range' 6482 5).all (neighborCheck 32004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32004_6487 : (List.range' 6487 5).all (neighborCheck 32004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32004_6492 : (List.range' 6492 5).all (neighborCheck 32004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32004_6497 : (List.range' 6497 7).all (neighborCheck 32004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32004_6504 : (List.range' 6504 10).all (neighborCheck 32004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32004_6514 : (List.range' 6514 10).all (neighborCheck 32004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32004_6524 : (List.range' 6524 10).all (neighborCheck 32004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32004_6534 : (List.range' 6534 10).all (neighborCheck 32004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32004_6544 : (List.range' 6544 10).all (neighborCheck 32004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32004_6554 : (List.range' 6554 10).all (neighborCheck 32004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32004_6564 : (List.range' 6564 6).all (neighborCheck 32004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32004 : (List.range' 32004 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32004 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners32004_6467
        (checked_append 6472 5 5 partners32004_6472 partners32004_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners32004_6482 partners32004_6487)
        (checked_append 6492 5 7 partners32004_6492 partners32004_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners32004_6504
        (checked_append 6514 10 10 partners32004_6514 partners32004_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners32004_6534 partners32004_6544)
        (checked_append 6554 10 6 partners32004_6554 partners32004_6564)))))

theorem coverRun32004 : (List.range' 32004 1).all checkCoverage=true :=
  cornerCoverage32004
set_option maxRecDepth 20000 in
theorem coverRun32005 : (List.range' 32005 2).all checkCoverage=true := indexed_coverage_range 32005 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32007_6467 : (List.range' 6467 5).all (neighborCheck 32007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32007_6472 : (List.range' 6472 5).all (neighborCheck 32007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32007_6477 : (List.range' 6477 5).all (neighborCheck 32007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32007_6482 : (List.range' 6482 5).all (neighborCheck 32007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32007_6487 : (List.range' 6487 5).all (neighborCheck 32007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32007_6492 : (List.range' 6492 5).all (neighborCheck 32007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32007_6497 : (List.range' 6497 7).all (neighborCheck 32007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32007_6504 : (List.range' 6504 10).all (neighborCheck 32007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32007_6514 : (List.range' 6514 10).all (neighborCheck 32007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32007_6524 : (List.range' 6524 10).all (neighborCheck 32007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32007_6534 : (List.range' 6534 10).all (neighborCheck 32007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32007_6544 : (List.range' 6544 10).all (neighborCheck 32007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32007_6554 : (List.range' 6554 10).all (neighborCheck 32007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32007_6564 : (List.range' 6564 6).all (neighborCheck 32007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32007 : (List.range' 32007 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32007 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners32007_6467
        (checked_append 6472 5 5 partners32007_6472 partners32007_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners32007_6482 partners32007_6487)
        (checked_append 6492 5 7 partners32007_6492 partners32007_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners32007_6504
        (checked_append 6514 10 10 partners32007_6514 partners32007_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners32007_6534 partners32007_6544)
        (checked_append 6554 10 6 partners32007_6554 partners32007_6564)))))

theorem coverRun32007 : (List.range' 32007 1).all checkCoverage=true :=
  cornerCoverage32007
set_option maxRecDepth 20000 in
theorem coverRun32008 : (List.range' 32008 2).all checkCoverage=true := indexed_coverage_range 32008 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar59_4 (a : Nat) (lo : 31998≤a) (hi : a<32010) : checkCoverage a=true := by
  by_cases s32004 : a<32004
  ·
    by_cases s32001 : a<32001
    ·
      by_cases s31999 : a<31999
      ·
        exact List.all_eq_true.mp coverRun31998 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31999 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32002 : a<32002
      ·
        exact List.all_eq_true.mp coverRun32001 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32002 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32007 : a<32007
    ·
      by_cases s32005 : a<32005
      ·
        exact List.all_eq_true.mp coverRun32004 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32005 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32008 : a<32008
      ·
        exact List.all_eq_true.mp coverRun32007 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32008 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
