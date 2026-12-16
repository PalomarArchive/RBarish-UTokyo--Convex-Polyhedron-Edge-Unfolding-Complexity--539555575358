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
theorem coverRun33208 : (List.range' 33208 1).all checkCoverage=true := indexed_coverage_range 33208 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33209_6570 : (List.range' 6570 6).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6576 : (List.range' 6576 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6581 : (List.range' 6581 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6586 : (List.range' 6586 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6591 : (List.range' 6591 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6596 : (List.range' 6596 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6601 : (List.range' 6601 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6606 : (List.range' 6606 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6611 : (List.range' 6611 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6616 : (List.range' 6616 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6621 : (List.range' 6621 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6626 : (List.range' 6626 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6631 : (List.range' 6631 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6636 : (List.range' 6636 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6641 : (List.range' 6641 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6646 : (List.range' 6646 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6651 : (List.range' 6651 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6656 : (List.range' 6656 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6661 : (List.range' 6661 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6666 : (List.range' 6666 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6671 : (List.range' 6671 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6676 : (List.range' 6676 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6681 : (List.range' 6681 5).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33209_6686 : (List.range' 6686 3).all (neighborCheck 33209)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33209 : (List.range' 33209 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33209 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 6 10
          partners33209_6570
          (checked_append 6576 5 5 partners33209_6576 partners33209_6581))
        (checked_append 6586 5 10
          partners33209_6586
          (checked_append 6591 5 5 partners33209_6591 partners33209_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33209_6601
          (checked_append 6606 5 5 partners33209_6606 partners33209_6611))
        (checked_append 6616 5 10
          partners33209_6616
          (checked_append 6621 5 5 partners33209_6621 partners33209_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33209_6631
          (checked_append 6636 5 5 partners33209_6636 partners33209_6641))
        (checked_append 6646 5 10
          partners33209_6646
          (checked_append 6651 5 5 partners33209_6651 partners33209_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33209_6661
          (checked_append 6666 5 5 partners33209_6666 partners33209_6671))
        (checked_append 6676 5 8
          partners33209_6676
          (checked_append 6681 5 3 partners33209_6681 partners33209_6686))))))

theorem coverRun33209 : (List.range' 33209 1).all checkCoverage=true :=
  cornerCoverage33209
set_option maxRecDepth 20000 in
private theorem partners33210_9513 : (List.range' 9513 6).all (neighborCheck 33210)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33210_9519 : (List.range' 9519 5).all (neighborCheck 33210)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33210_9524 : (List.range' 9524 5).all (neighborCheck 33210)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33210_9529 : (List.range' 9529 3).all (neighborCheck 33210)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33210 : (List.range' 33210 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33210 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 11 8
    (checked_append 9513 6 5 partners33210_9513 partners33210_9519)
    (checked_append 9524 5 3 partners33210_9524 partners33210_9529)))

theorem coverRun33210 : (List.range' 33210 1).all checkCoverage=true :=
  cornerCoverage33210
set_option maxRecDepth 20000 in
private theorem partners33211_12827 : (List.range' 12827 6).all (neighborCheck 33211)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33211_12833 : (List.range' 12833 5).all (neighborCheck 33211)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33211_12838 : (List.range' 12838 5).all (neighborCheck 33211)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33211_12843 : (List.range' 12843 5).all (neighborCheck 33211)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33211_12848 : (List.range' 12848 1).all (neighborCheck 33211)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33211 : (List.range' 33211 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33211 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 11 11
    (checked_append 12827 6 5 partners33211_12827 partners33211_12833)
    (checked_append 12838 5 6
      partners33211_12838
      (checked_append 12843 5 1 partners33211_12843 partners33211_12848))))

theorem coverRun33211 : (List.range' 33211 1).all checkCoverage=true :=
  cornerCoverage33211
set_option maxRecDepth 20000 in
private theorem partners33212_11297 : (List.range' 11297 6).all (neighborCheck 33212)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33212_11303 : (List.range' 11303 5).all (neighborCheck 33212)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33212_11308 : (List.range' 11308 5).all (neighborCheck 33212)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33212 : (List.range' 33212 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33212 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 6 10
    partners33212_11297
    (checked_append 11303 5 5 partners33212_11303 partners33212_11308)))

theorem coverRun33212 : (List.range' 33212 1).all checkCoverage=true :=
  cornerCoverage33212
set_option maxRecDepth 20000 in
private theorem partners33213_9513 : (List.range' 9513 6).all (neighborCheck 33213)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33213_9519 : (List.range' 9519 5).all (neighborCheck 33213)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33213_9524 : (List.range' 9524 5).all (neighborCheck 33213)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33213_9529 : (List.range' 9529 3).all (neighborCheck 33213)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33213 : (List.range' 33213 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33213 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 11 8
    (checked_append 9513 6 5 partners33213_9513 partners33213_9519)
    (checked_append 9524 5 3 partners33213_9524 partners33213_9529)))

theorem coverRun33213 : (List.range' 33213 1).all checkCoverage=true :=
  cornerCoverage33213
set_option maxRecDepth 20000 in
private theorem partners33214_11297 : (List.range' 11297 6).all (neighborCheck 33214)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33214_11303 : (List.range' 11303 5).all (neighborCheck 33214)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33214_11308 : (List.range' 11308 5).all (neighborCheck 33214)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33214 : (List.range' 33214 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33214 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 6 10
    partners33214_11297
    (checked_append 11303 5 5 partners33214_11303 partners33214_11308)))

set_option maxRecDepth 20000 in
private theorem partners33215_11053 : (List.range' 11053 6).all (neighborCheck 33215)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33215_11059 : (List.range' 11059 5).all (neighborCheck 33215)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33215_11064 : (List.range' 11064 1).all (neighborCheck 33215)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33215 : (List.range' 33215 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33215 11053 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11053 6 6
    partners33215_11053
    (checked_append 11059 5 1 partners33215_11059 partners33215_11064)))

theorem coverRun33214 : (List.range' 33214 2).all checkCoverage=true :=
  (checked_append 33214 1 1 cornerCoverage33214 cornerCoverage33215)
set_option maxRecDepth 20000 in
private theorem partners33216_9513 : (List.range' 9513 5).all (neighborCheck 33216)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33216_9518 : (List.range' 9518 6).all (neighborCheck 33216)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33216_9524 : (List.range' 9524 5).all (neighborCheck 33216)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33216_9529 : (List.range' 9529 3).all (neighborCheck 33216)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33216 : (List.range' 33216 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33216 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 11 8
    (checked_append 9513 5 6 partners33216_9513 partners33216_9518)
    (checked_append 9524 5 3 partners33216_9524 partners33216_9529)))

theorem coverRun33216 : (List.range' 33216 1).all checkCoverage=true :=
  cornerCoverage33216
set_option maxRecDepth 20000 in
private theorem partners33217_11053 : (List.range' 11053 6).all (neighborCheck 33217)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33217_11059 : (List.range' 11059 5).all (neighborCheck 33217)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33217_11064 : (List.range' 11064 1).all (neighborCheck 33217)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33217 : (List.range' 33217 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33217 11053 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11053 6 6
    partners33217_11053
    (checked_append 11059 5 1 partners33217_11059 partners33217_11064)))

theorem coverRun33217 : (List.range' 33217 1).all checkCoverage=true :=
  cornerCoverage33217
set_option maxRecDepth 20000 in
private theorem partners33218_10847 : (List.range' 10847 6).all (neighborCheck 33218)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33218_10853 : (List.range' 10853 5).all (neighborCheck 33218)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33218_10858 : (List.range' 10858 5).all (neighborCheck 33218)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33218_10863 : (List.range' 10863 2).all (neighborCheck 33218)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33218 : (List.range' 33218 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33218 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 11 7
    (checked_append 10847 6 5 partners33218_10847 partners33218_10853)
    (checked_append 10858 5 2 partners33218_10858 partners33218_10863)))

theorem coverRun33218 : (List.range' 33218 1).all checkCoverage=true :=
  cornerCoverage33218
set_option maxRecDepth 20000 in
private theorem partners33219_9513 : (List.range' 9513 5).all (neighborCheck 33219)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33219_9518 : (List.range' 9518 6).all (neighborCheck 33219)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33219_9524 : (List.range' 9524 5).all (neighborCheck 33219)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33219_9529 : (List.range' 9529 3).all (neighborCheck 33219)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33219 : (List.range' 33219 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33219 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 11 8
    (checked_append 9513 5 6 partners33219_9513 partners33219_9518)
    (checked_append 9524 5 3 partners33219_9524 partners33219_9529)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33220 : (List.range' 33220 1).all checkCoverage=true := indexed_coverage_range 33220 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33219 : (List.range' 33219 2).all checkCoverage=true :=
  (checked_append 33219 1 1 cornerCoverage33219 cornerBlock33220)
set_option maxRecDepth 20000 in
theorem coverRun33221 : (List.range' 33221 1).all checkCoverage=true := indexed_coverage_range 33221 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar61_8 (a : Nat) (lo : 33208≤a) (hi : a<33222) : checkCoverage a=true := by
  by_cases s33214 : a<33214
  ·
    by_cases s33211 : a<33211
    ·
      by_cases s33209 : a<33209
      ·
        exact List.all_eq_true.mp coverRun33208 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33210 : a<33210
        ·
          exact List.all_eq_true.mp coverRun33209 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33210 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33212 : a<33212
      ·
        exact List.all_eq_true.mp coverRun33211 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33213 : a<33213
        ·
          exact List.all_eq_true.mp coverRun33212 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33213 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33218 : a<33218
    ·
      by_cases s33216 : a<33216
      ·
        exact List.all_eq_true.mp coverRun33214 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33217 : a<33217
        ·
          exact List.all_eq_true.mp coverRun33216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33217 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33219 : a<33219
      ·
        exact List.all_eq_true.mp coverRun33218 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33221 : a<33221
        ·
          exact List.all_eq_true.mp coverRun33219 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33221 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
