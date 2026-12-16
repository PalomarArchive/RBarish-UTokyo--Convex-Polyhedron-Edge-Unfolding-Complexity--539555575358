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
theorem coverRun20340 : (List.range' 20340 12).all checkCoverage=true := indexed_coverage_range 20340 12 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20352_17365 : (List.range' 17365 5).all (neighborCheck 20352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20352_17370 : (List.range' 17370 10).all (neighborCheck 20352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20352_17380 : (List.range' 17380 10).all (neighborCheck 20352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20352_17390 : (List.range' 17390 10).all (neighborCheck 20352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20352_17400 : (List.range' 17400 10).all (neighborCheck 20352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20352_17410 : (List.range' 17410 10).all (neighborCheck 20352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20352_17420 : (List.range' 17420 10).all (neighborCheck 20352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20352_17430 : (List.range' 17430 10).all (neighborCheck 20352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20352_17440 : (List.range' 17440 10).all (neighborCheck 20352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20352_17450 : (List.range' 17450 10).all (neighborCheck 20352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20352 : (List.range' 20352 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20352 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners20352_17365 partners20352_17370)
      (checked_append 17380 10 20
        partners20352_17380
        (checked_append 17390 10 10 partners20352_17390 partners20352_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners20352_17410 partners20352_17420)
      (checked_append 17430 10 20
        partners20352_17430
        (checked_append 17440 10 10 partners20352_17440 partners20352_17450)))))

theorem coverRun20352 : (List.range' 20352 1).all checkCoverage=true :=
  cornerCoverage20352
set_option maxRecDepth 20000 in
theorem coverRun20353 : (List.range' 20353 1).all checkCoverage=true := indexed_coverage_range 20353 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20354_12649 : (List.range' 12649 8).all (neighborCheck 20354)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20354_12657 : (List.range' 12657 10).all (neighborCheck 20354)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20354_12667 : (List.range' 12667 10).all (neighborCheck 20354)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20354_12677 : (List.range' 12677 10).all (neighborCheck 20354)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20354_12687 : (List.range' 12687 10).all (neighborCheck 20354)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20354_12697 : (List.range' 12697 10).all (neighborCheck 20354)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20354_12707 : (List.range' 12707 7).all (neighborCheck 20354)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20354 : (List.range' 20354 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20354 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 28 37
    (checked_append 12649 8 20
      partners20354_12649
      (checked_append 12657 10 10 partners20354_12657 partners20354_12667))
    (checked_append 12677 20 17
      (checked_append 12677 10 10 partners20354_12677 partners20354_12687)
      (checked_append 12697 10 7 partners20354_12697 partners20354_12707))))

theorem coverRun20354 : (List.range' 20354 1).all checkCoverage=true :=
  cornerCoverage20354
set_option maxRecDepth 20000 in
private theorem partners20355_17365 : (List.range' 17365 5).all (neighborCheck 20355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20355_17370 : (List.range' 17370 10).all (neighborCheck 20355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20355_17380 : (List.range' 17380 10).all (neighborCheck 20355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20355_17390 : (List.range' 17390 10).all (neighborCheck 20355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20355_17400 : (List.range' 17400 10).all (neighborCheck 20355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20355_17410 : (List.range' 17410 10).all (neighborCheck 20355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20355_17420 : (List.range' 17420 10).all (neighborCheck 20355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20355_17430 : (List.range' 17430 10).all (neighborCheck 20355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20355_17440 : (List.range' 17440 10).all (neighborCheck 20355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20355_17450 : (List.range' 17450 10).all (neighborCheck 20355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20355 : (List.range' 20355 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20355 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners20355_17365 partners20355_17370)
      (checked_append 17380 10 20
        partners20355_17380
        (checked_append 17390 10 10 partners20355_17390 partners20355_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners20355_17410 partners20355_17420)
      (checked_append 17430 10 20
        partners20355_17430
        (checked_append 17440 10 10 partners20355_17440 partners20355_17450)))))

theorem coverRun20355 : (List.range' 20355 1).all checkCoverage=true :=
  cornerCoverage20355
set_option maxRecDepth 20000 in
theorem coverRun20356 : (List.range' 20356 2).all checkCoverage=true := indexed_coverage_range 20356 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20358_17365 : (List.range' 17365 5).all (neighborCheck 20358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20358_17370 : (List.range' 17370 10).all (neighborCheck 20358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20358_17380 : (List.range' 17380 10).all (neighborCheck 20358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20358_17390 : (List.range' 17390 10).all (neighborCheck 20358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20358_17400 : (List.range' 17400 10).all (neighborCheck 20358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20358_17410 : (List.range' 17410 10).all (neighborCheck 20358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20358_17420 : (List.range' 17420 10).all (neighborCheck 20358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20358_17430 : (List.range' 17430 10).all (neighborCheck 20358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20358_17440 : (List.range' 17440 10).all (neighborCheck 20358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20358_17450 : (List.range' 17450 10).all (neighborCheck 20358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20358 : (List.range' 20358 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20358 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners20358_17365 partners20358_17370)
      (checked_append 17380 10 20
        partners20358_17380
        (checked_append 17390 10 10 partners20358_17390 partners20358_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners20358_17410 partners20358_17420)
      (checked_append 17430 10 20
        partners20358_17430
        (checked_append 17440 10 10 partners20358_17440 partners20358_17450)))))

theorem coverRun20358 : (List.range' 20358 1).all checkCoverage=true :=
  cornerCoverage20358
set_option maxRecDepth 20000 in
theorem coverRun20359 : (List.range' 20359 2).all checkCoverage=true := indexed_coverage_range 20359 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20361_17365 : (List.range' 17365 5).all (neighborCheck 20361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20361_17370 : (List.range' 17370 10).all (neighborCheck 20361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20361_17380 : (List.range' 17380 10).all (neighborCheck 20361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20361_17390 : (List.range' 17390 10).all (neighborCheck 20361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20361_17400 : (List.range' 17400 10).all (neighborCheck 20361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20361_17410 : (List.range' 17410 10).all (neighborCheck 20361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20361_17420 : (List.range' 17420 10).all (neighborCheck 20361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20361_17430 : (List.range' 17430 10).all (neighborCheck 20361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20361_17440 : (List.range' 17440 10).all (neighborCheck 20361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20361_17450 : (List.range' 17450 10).all (neighborCheck 20361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20361 : (List.range' 20361 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20361 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners20361_17365 partners20361_17370)
      (checked_append 17380 10 20
        partners20361_17380
        (checked_append 17390 10 10 partners20361_17390 partners20361_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners20361_17410 partners20361_17420)
      (checked_append 17430 10 20
        partners20361_17430
        (checked_append 17440 10 10 partners20361_17440 partners20361_17450)))))

theorem coverRun20361 : (List.range' 20361 1).all checkCoverage=true :=
  cornerCoverage20361
set_option maxRecDepth 20000 in
theorem coverRun20362 : (List.range' 20362 2).all checkCoverage=true := indexed_coverage_range 20362 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20364_17365 : (List.range' 17365 5).all (neighborCheck 20364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20364_17370 : (List.range' 17370 10).all (neighborCheck 20364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20364_17380 : (List.range' 17380 10).all (neighborCheck 20364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20364_17390 : (List.range' 17390 10).all (neighborCheck 20364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20364_17400 : (List.range' 17400 10).all (neighborCheck 20364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20364_17410 : (List.range' 17410 10).all (neighborCheck 20364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20364_17420 : (List.range' 17420 10).all (neighborCheck 20364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20364_17430 : (List.range' 17430 10).all (neighborCheck 20364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20364_17440 : (List.range' 17440 10).all (neighborCheck 20364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20364_17450 : (List.range' 17450 10).all (neighborCheck 20364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20364 : (List.range' 20364 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20364 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners20364_17365 partners20364_17370)
      (checked_append 17380 10 20
        partners20364_17380
        (checked_append 17390 10 10 partners20364_17390 partners20364_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners20364_17410 partners20364_17420)
      (checked_append 17430 10 20
        partners20364_17430
        (checked_append 17440 10 10 partners20364_17440 partners20364_17450)))))

theorem coverRun20364 : (List.range' 20364 1).all checkCoverage=true :=
  cornerCoverage20364
set_option maxRecDepth 20000 in
theorem coverRun20365 : (List.range' 20365 2).all checkCoverage=true := indexed_coverage_range 20365 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar37_2 (a : Nat) (lo : 20340≤a) (hi : a<20367) : checkCoverage a=true := by
  by_cases s20358 : a<20358
  ·
    by_cases s20354 : a<20354
    ·
      by_cases s20352 : a<20352
      ·
        exact List.all_eq_true.mp coverRun20340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20353 : a<20353
        ·
          exact List.all_eq_true.mp coverRun20352 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20353 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20355 : a<20355
      ·
        exact List.all_eq_true.mp coverRun20354 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20356 : a<20356
        ·
          exact List.all_eq_true.mp coverRun20355 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20356 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s20362 : a<20362
    ·
      by_cases s20359 : a<20359
      ·
        exact List.all_eq_true.mp coverRun20358 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20361 : a<20361
        ·
          exact List.all_eq_true.mp coverRun20359 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20361 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20364 : a<20364
      ·
        exact List.all_eq_true.mp coverRun20362 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20365 : a<20365
        ·
          exact List.all_eq_true.mp coverRun20364 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20365 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
