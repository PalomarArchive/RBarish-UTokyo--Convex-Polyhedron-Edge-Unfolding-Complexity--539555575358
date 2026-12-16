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
private theorem partners33264_6570 : (List.range' 6570 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6575 : (List.range' 6575 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6580 : (List.range' 6580 6).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6586 : (List.range' 6586 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6591 : (List.range' 6591 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6596 : (List.range' 6596 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6601 : (List.range' 6601 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6606 : (List.range' 6606 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6611 : (List.range' 6611 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6616 : (List.range' 6616 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6621 : (List.range' 6621 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6626 : (List.range' 6626 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6631 : (List.range' 6631 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6636 : (List.range' 6636 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6641 : (List.range' 6641 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6646 : (List.range' 6646 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6651 : (List.range' 6651 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6656 : (List.range' 6656 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6661 : (List.range' 6661 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6666 : (List.range' 6666 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6671 : (List.range' 6671 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6676 : (List.range' 6676 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6681 : (List.range' 6681 5).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33264_6686 : (List.range' 6686 3).all (neighborCheck 33264)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33264 : (List.range' 33264 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33264 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 5 11
          partners33264_6570
          (checked_append 6575 5 6 partners33264_6575 partners33264_6580))
        (checked_append 6586 5 10
          partners33264_6586
          (checked_append 6591 5 5 partners33264_6591 partners33264_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33264_6601
          (checked_append 6606 5 5 partners33264_6606 partners33264_6611))
        (checked_append 6616 5 10
          partners33264_6616
          (checked_append 6621 5 5 partners33264_6621 partners33264_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33264_6631
          (checked_append 6636 5 5 partners33264_6636 partners33264_6641))
        (checked_append 6646 5 10
          partners33264_6646
          (checked_append 6651 5 5 partners33264_6651 partners33264_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33264_6661
          (checked_append 6666 5 5 partners33264_6666 partners33264_6671))
        (checked_append 6676 5 8
          partners33264_6676
          (checked_append 6681 5 3 partners33264_6681 partners33264_6686))))))

theorem coverRun33264 : (List.range' 33264 1).all checkCoverage=true :=
  cornerCoverage33264
set_option maxRecDepth 20000 in
theorem coverRun33265 : (List.range' 33265 2).all checkCoverage=true := indexed_coverage_range 33265 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33267_6570 : (List.range' 6570 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6575 : (List.range' 6575 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6580 : (List.range' 6580 6).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6586 : (List.range' 6586 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6591 : (List.range' 6591 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6596 : (List.range' 6596 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6601 : (List.range' 6601 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6606 : (List.range' 6606 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6611 : (List.range' 6611 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6616 : (List.range' 6616 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6621 : (List.range' 6621 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6626 : (List.range' 6626 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6631 : (List.range' 6631 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6636 : (List.range' 6636 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6641 : (List.range' 6641 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6646 : (List.range' 6646 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6651 : (List.range' 6651 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6656 : (List.range' 6656 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6661 : (List.range' 6661 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6666 : (List.range' 6666 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6671 : (List.range' 6671 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6676 : (List.range' 6676 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6681 : (List.range' 6681 5).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33267_6686 : (List.range' 6686 3).all (neighborCheck 33267)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33267 : (List.range' 33267 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33267 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 5 11
          partners33267_6570
          (checked_append 6575 5 6 partners33267_6575 partners33267_6580))
        (checked_append 6586 5 10
          partners33267_6586
          (checked_append 6591 5 5 partners33267_6591 partners33267_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33267_6601
          (checked_append 6606 5 5 partners33267_6606 partners33267_6611))
        (checked_append 6616 5 10
          partners33267_6616
          (checked_append 6621 5 5 partners33267_6621 partners33267_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33267_6631
          (checked_append 6636 5 5 partners33267_6636 partners33267_6641))
        (checked_append 6646 5 10
          partners33267_6646
          (checked_append 6651 5 5 partners33267_6651 partners33267_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33267_6661
          (checked_append 6666 5 5 partners33267_6666 partners33267_6671))
        (checked_append 6676 5 8
          partners33267_6676
          (checked_append 6681 5 3 partners33267_6681 partners33267_6686))))))

theorem coverRun33267 : (List.range' 33267 1).all checkCoverage=true :=
  cornerCoverage33267
set_option maxRecDepth 20000 in
theorem coverRun33268 : (List.range' 33268 2).all checkCoverage=true := indexed_coverage_range 33268 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33270_12827 : (List.range' 12827 5).all (neighborCheck 33270)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33270_12832 : (List.range' 12832 6).all (neighborCheck 33270)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33270_12838 : (List.range' 12838 5).all (neighborCheck 33270)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33270_12843 : (List.range' 12843 5).all (neighborCheck 33270)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33270_12848 : (List.range' 12848 1).all (neighborCheck 33270)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33270 : (List.range' 33270 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33270 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 11 11
    (checked_append 12827 5 6 partners33270_12827 partners33270_12832)
    (checked_append 12838 5 6
      partners33270_12838
      (checked_append 12843 5 1 partners33270_12843 partners33270_12848))))

set_option maxRecDepth 20000 in
private theorem cornerBlock33271 : (List.range' 33271 1).all checkCoverage=true := indexed_coverage_range 33271 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33270 : (List.range' 33270 2).all checkCoverage=true :=
  (checked_append 33270 1 1 cornerCoverage33270 cornerBlock33271)
set_option maxRecDepth 20000 in
private theorem partners33272_11297 : (List.range' 11297 6).all (neighborCheck 33272)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33272_11303 : (List.range' 11303 5).all (neighborCheck 33272)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33272_11308 : (List.range' 11308 5).all (neighborCheck 33272)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33272 : (List.range' 33272 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33272 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 6 10
    partners33272_11297
    (checked_append 11303 5 5 partners33272_11303 partners33272_11308)))

theorem coverRun33272 : (List.range' 33272 1).all checkCoverage=true :=
  cornerCoverage33272
set_option maxRecDepth 20000 in
private theorem partners33273_12827 : (List.range' 12827 5).all (neighborCheck 33273)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33273_12832 : (List.range' 12832 6).all (neighborCheck 33273)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33273_12838 : (List.range' 12838 5).all (neighborCheck 33273)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33273_12843 : (List.range' 12843 5).all (neighborCheck 33273)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33273_12848 : (List.range' 12848 1).all (neighborCheck 33273)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33273 : (List.range' 33273 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33273 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 11 11
    (checked_append 12827 5 6 partners33273_12827 partners33273_12832)
    (checked_append 12838 5 6
      partners33273_12838
      (checked_append 12843 5 1 partners33273_12843 partners33273_12848))))

set_option maxRecDepth 20000 in
private theorem cornerBlock33274 : (List.range' 33274 1).all checkCoverage=true := indexed_coverage_range 33274 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33273 : (List.range' 33273 2).all checkCoverage=true :=
  (checked_append 33273 1 1 cornerCoverage33273 cornerBlock33274)
theorem coverageStar61_15 (a : Nat) (lo : 33264≤a) (hi : a<33275) : checkCoverage a=true := by
  by_cases s33268 : a<33268
  ·
    by_cases s33265 : a<33265
    ·
      exact List.all_eq_true.mp coverRun33264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33267 : a<33267
      ·
        exact List.all_eq_true.mp coverRun33265 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33267 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33272 : a<33272
    ·
      by_cases s33270 : a<33270
      ·
        exact List.all_eq_true.mp coverRun33268 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33270 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33273 : a<33273
      ·
        exact List.all_eq_true.mp coverRun33272 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33273 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
