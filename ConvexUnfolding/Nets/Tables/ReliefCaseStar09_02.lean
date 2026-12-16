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
private theorem partners5055_6467 : (List.range' 6467 5).all (neighborCheck 5055)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5055_6472 : (List.range' 6472 5).all (neighborCheck 5055)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5055_6477 : (List.range' 6477 5).all (neighborCheck 5055)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5055_6482 : (List.range' 6482 5).all (neighborCheck 5055)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5055_6487 : (List.range' 6487 5).all (neighborCheck 5055)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5055_6492 : (List.range' 6492 5).all (neighborCheck 5055)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5055_6497 : (List.range' 6497 8).all (neighborCheck 5055)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5055_6505 : (List.range' 6505 10).all (neighborCheck 5055)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5055_6515 : (List.range' 6515 10).all (neighborCheck 5055)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5055_6525 : (List.range' 6525 10).all (neighborCheck 5055)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5055_6535 : (List.range' 6535 10).all (neighborCheck 5055)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5055_6545 : (List.range' 6545 10).all (neighborCheck 5055)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5055_6555 : (List.range' 6555 10).all (neighborCheck 5055)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5055_6565 : (List.range' 6565 5).all (neighborCheck 5055)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5055 : (List.range' 5055 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5055 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5055_6467
        (checked_append 6472 5 5 partners5055_6472 partners5055_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5055_6482 partners5055_6487)
        (checked_append 6492 5 8 partners5055_6492 partners5055_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5055_6505
        (checked_append 6515 10 10 partners5055_6515 partners5055_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5055_6535 partners5055_6545)
        (checked_append 6555 10 5 partners5055_6555 partners5055_6565)))))

theorem coverRun5055 : (List.range' 5055 1).all checkCoverage=true :=
  cornerCoverage5055
set_option maxRecDepth 20000 in
theorem coverRun5056 : (List.range' 5056 2).all checkCoverage=true := indexed_coverage_range 5056 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners5058_6467 : (List.range' 6467 5).all (neighborCheck 5058)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5058_6472 : (List.range' 6472 5).all (neighborCheck 5058)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5058_6477 : (List.range' 6477 5).all (neighborCheck 5058)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5058_6482 : (List.range' 6482 5).all (neighborCheck 5058)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5058_6487 : (List.range' 6487 5).all (neighborCheck 5058)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5058_6492 : (List.range' 6492 5).all (neighborCheck 5058)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5058_6497 : (List.range' 6497 8).all (neighborCheck 5058)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5058_6505 : (List.range' 6505 10).all (neighborCheck 5058)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5058_6515 : (List.range' 6515 10).all (neighborCheck 5058)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5058_6525 : (List.range' 6525 10).all (neighborCheck 5058)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5058_6535 : (List.range' 6535 10).all (neighborCheck 5058)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5058_6545 : (List.range' 6545 10).all (neighborCheck 5058)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5058_6555 : (List.range' 6555 10).all (neighborCheck 5058)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5058_6565 : (List.range' 6565 5).all (neighborCheck 5058)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5058 : (List.range' 5058 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5058 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5058_6467
        (checked_append 6472 5 5 partners5058_6472 partners5058_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5058_6482 partners5058_6487)
        (checked_append 6492 5 8 partners5058_6492 partners5058_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5058_6505
        (checked_append 6515 10 10 partners5058_6515 partners5058_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5058_6535 partners5058_6545)
        (checked_append 6555 10 5 partners5058_6555 partners5058_6565)))))

theorem coverRun5058 : (List.range' 5058 1).all checkCoverage=true :=
  cornerCoverage5058
set_option maxRecDepth 20000 in
theorem coverRun5059 : (List.range' 5059 2).all checkCoverage=true := indexed_coverage_range 5059 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners5061_6467 : (List.range' 6467 5).all (neighborCheck 5061)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5061_6472 : (List.range' 6472 5).all (neighborCheck 5061)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5061_6477 : (List.range' 6477 5).all (neighborCheck 5061)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5061_6482 : (List.range' 6482 5).all (neighborCheck 5061)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5061_6487 : (List.range' 6487 5).all (neighborCheck 5061)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5061_6492 : (List.range' 6492 5).all (neighborCheck 5061)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5061_6497 : (List.range' 6497 8).all (neighborCheck 5061)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5061_6505 : (List.range' 6505 10).all (neighborCheck 5061)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5061_6515 : (List.range' 6515 10).all (neighborCheck 5061)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5061_6525 : (List.range' 6525 10).all (neighborCheck 5061)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5061_6535 : (List.range' 6535 10).all (neighborCheck 5061)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5061_6545 : (List.range' 6545 10).all (neighborCheck 5061)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5061_6555 : (List.range' 6555 10).all (neighborCheck 5061)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5061_6565 : (List.range' 6565 5).all (neighborCheck 5061)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5061 : (List.range' 5061 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5061 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5061_6467
        (checked_append 6472 5 5 partners5061_6472 partners5061_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5061_6482 partners5061_6487)
        (checked_append 6492 5 8 partners5061_6492 partners5061_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5061_6505
        (checked_append 6515 10 10 partners5061_6515 partners5061_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5061_6535 partners5061_6545)
        (checked_append 6555 10 5 partners5061_6555 partners5061_6565)))))

theorem coverRun5061 : (List.range' 5061 1).all checkCoverage=true :=
  cornerCoverage5061
set_option maxRecDepth 20000 in
theorem coverRun5062 : (List.range' 5062 2).all checkCoverage=true := indexed_coverage_range 5062 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners5064_6467 : (List.range' 6467 5).all (neighborCheck 5064)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5064_6472 : (List.range' 6472 5).all (neighborCheck 5064)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5064_6477 : (List.range' 6477 5).all (neighborCheck 5064)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5064_6482 : (List.range' 6482 5).all (neighborCheck 5064)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5064_6487 : (List.range' 6487 5).all (neighborCheck 5064)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5064_6492 : (List.range' 6492 5).all (neighborCheck 5064)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5064_6497 : (List.range' 6497 8).all (neighborCheck 5064)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5064_6505 : (List.range' 6505 10).all (neighborCheck 5064)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5064_6515 : (List.range' 6515 10).all (neighborCheck 5064)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5064_6525 : (List.range' 6525 10).all (neighborCheck 5064)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5064_6535 : (List.range' 6535 10).all (neighborCheck 5064)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5064_6545 : (List.range' 6545 10).all (neighborCheck 5064)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5064_6555 : (List.range' 6555 10).all (neighborCheck 5064)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5064_6565 : (List.range' 6565 5).all (neighborCheck 5064)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5064 : (List.range' 5064 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5064 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5064_6467
        (checked_append 6472 5 5 partners5064_6472 partners5064_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5064_6482 partners5064_6487)
        (checked_append 6492 5 8 partners5064_6492 partners5064_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5064_6505
        (checked_append 6515 10 10 partners5064_6515 partners5064_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5064_6535 partners5064_6545)
        (checked_append 6555 10 5 partners5064_6555 partners5064_6565)))))

theorem coverRun5064 : (List.range' 5064 1).all checkCoverage=true :=
  cornerCoverage5064
set_option maxRecDepth 20000 in
theorem coverRun5065 : (List.range' 5065 2).all checkCoverage=true := indexed_coverage_range 5065 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar9_2 (a : Nat) (lo : 5055≤a) (hi : a<5067) : checkCoverage a=true := by
  by_cases s5061 : a<5061
  ·
    by_cases s5058 : a<5058
    ·
      by_cases s5056 : a<5056
      ·
        exact List.all_eq_true.mp coverRun5055 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun5056 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5059 : a<5059
      ·
        exact List.all_eq_true.mp coverRun5058 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun5059 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5064 : a<5064
    ·
      by_cases s5062 : a<5062
      ·
        exact List.all_eq_true.mp coverRun5061 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun5062 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5065 : a<5065
      ·
        exact List.all_eq_true.mp coverRun5064 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun5065 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
