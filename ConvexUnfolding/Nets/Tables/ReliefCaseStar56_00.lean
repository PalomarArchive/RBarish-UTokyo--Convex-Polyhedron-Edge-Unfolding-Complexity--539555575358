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
theorem coverRun30240 : (List.range' 30240 16).all checkCoverage=true := indexed_coverage_range 30240 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30256 : (List.range' 30256 16).all checkCoverage=true := indexed_coverage_range 30256 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30272 : (List.range' 30272 16).all checkCoverage=true := indexed_coverage_range 30272 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30288 : (List.range' 30288 1).all checkCoverage=true := indexed_coverage_range 30288 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30289_1681 : (List.range' 1681 6).all (neighborCheck 30289)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30289_1687 : (List.range' 1687 5).all (neighborCheck 30289)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30289_1692 : (List.range' 1692 5).all (neighborCheck 30289)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30289_1697 : (List.range' 1697 30).all (neighborCheck 30289)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30289_1727 : (List.range' 1727 26).all (neighborCheck 30289)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30289_1753 : (List.range' 1753 5).all (neighborCheck 30289)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30289_1758 : (List.range' 1758 5).all (neighborCheck 30289)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30289_1763 : (List.range' 1763 2).all (neighborCheck 30289)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30289 : (List.range' 30289 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30289 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30289_1681 partners30289_1687)
      (checked_append 1692 5 30 partners30289_1692 partners30289_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30289_1727 partners30289_1753)
      (checked_append 1758 5 2 partners30289_1758 partners30289_1763))))

theorem coverRun30289 : (List.range' 30289 1).all checkCoverage=true :=
  cornerCoverage30289
set_option maxRecDepth 20000 in
theorem coverRun30290 : (List.range' 30290 16).all checkCoverage=true := indexed_coverage_range 30290 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30306 : (List.range' 30306 6).all checkCoverage=true := indexed_coverage_range 30306 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30312_1681 : (List.range' 1681 6).all (neighborCheck 30312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30312_1687 : (List.range' 1687 5).all (neighborCheck 30312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30312_1692 : (List.range' 1692 5).all (neighborCheck 30312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30312_1697 : (List.range' 1697 30).all (neighborCheck 30312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30312_1727 : (List.range' 1727 26).all (neighborCheck 30312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30312_1753 : (List.range' 1753 5).all (neighborCheck 30312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30312_1758 : (List.range' 1758 5).all (neighborCheck 30312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30312_1763 : (List.range' 1763 2).all (neighborCheck 30312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30312 : (List.range' 30312 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30312 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30312_1681 partners30312_1687)
      (checked_append 1692 5 30 partners30312_1692 partners30312_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30312_1727 partners30312_1753)
      (checked_append 1758 5 2 partners30312_1758 partners30312_1763))))

theorem coverRun30312 : (List.range' 30312 1).all checkCoverage=true :=
  cornerCoverage30312
set_option maxRecDepth 20000 in
theorem coverRun30313 : (List.range' 30313 2).all checkCoverage=true := indexed_coverage_range 30313 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30315_1681 : (List.range' 1681 6).all (neighborCheck 30315)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30315_1687 : (List.range' 1687 5).all (neighborCheck 30315)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30315_1692 : (List.range' 1692 5).all (neighborCheck 30315)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30315_1697 : (List.range' 1697 30).all (neighborCheck 30315)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30315_1727 : (List.range' 1727 26).all (neighborCheck 30315)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30315_1753 : (List.range' 1753 5).all (neighborCheck 30315)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30315_1758 : (List.range' 1758 5).all (neighborCheck 30315)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30315_1763 : (List.range' 1763 2).all (neighborCheck 30315)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30315 : (List.range' 30315 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30315 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30315_1681 partners30315_1687)
      (checked_append 1692 5 30 partners30315_1692 partners30315_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30315_1727 partners30315_1753)
      (checked_append 1758 5 2 partners30315_1758 partners30315_1763))))

theorem coverRun30315 : (List.range' 30315 1).all checkCoverage=true :=
  cornerCoverage30315
set_option maxRecDepth 20000 in
theorem coverRun30316 : (List.range' 30316 2).all checkCoverage=true := indexed_coverage_range 30316 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30318_1681 : (List.range' 1681 6).all (neighborCheck 30318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30318_1687 : (List.range' 1687 5).all (neighborCheck 30318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30318_1692 : (List.range' 1692 5).all (neighborCheck 30318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30318_1697 : (List.range' 1697 30).all (neighborCheck 30318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30318_1727 : (List.range' 1727 26).all (neighborCheck 30318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30318_1753 : (List.range' 1753 5).all (neighborCheck 30318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30318_1758 : (List.range' 1758 5).all (neighborCheck 30318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30318_1763 : (List.range' 1763 2).all (neighborCheck 30318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30318 : (List.range' 30318 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30318 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30318_1681 partners30318_1687)
      (checked_append 1692 5 30 partners30318_1692 partners30318_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30318_1727 partners30318_1753)
      (checked_append 1758 5 2 partners30318_1758 partners30318_1763))))

theorem coverRun30318 : (List.range' 30318 1).all checkCoverage=true :=
  cornerCoverage30318
set_option maxRecDepth 20000 in
theorem coverRun30319 : (List.range' 30319 2).all checkCoverage=true := indexed_coverage_range 30319 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30321_1681 : (List.range' 1681 6).all (neighborCheck 30321)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30321_1687 : (List.range' 1687 5).all (neighborCheck 30321)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30321_1692 : (List.range' 1692 5).all (neighborCheck 30321)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30321_1697 : (List.range' 1697 30).all (neighborCheck 30321)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30321_1727 : (List.range' 1727 26).all (neighborCheck 30321)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30321_1753 : (List.range' 1753 5).all (neighborCheck 30321)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30321_1758 : (List.range' 1758 5).all (neighborCheck 30321)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30321_1763 : (List.range' 1763 2).all (neighborCheck 30321)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30321 : (List.range' 30321 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30321 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30321_1681 partners30321_1687)
      (checked_append 1692 5 30 partners30321_1692 partners30321_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30321_1727 partners30321_1753)
      (checked_append 1758 5 2 partners30321_1758 partners30321_1763))))

theorem coverRun30321 : (List.range' 30321 1).all checkCoverage=true :=
  cornerCoverage30321
set_option maxRecDepth 20000 in
theorem coverRun30322 : (List.range' 30322 2).all checkCoverage=true := indexed_coverage_range 30322 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30324_1681 : (List.range' 1681 6).all (neighborCheck 30324)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30324_1687 : (List.range' 1687 5).all (neighborCheck 30324)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30324_1692 : (List.range' 1692 5).all (neighborCheck 30324)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30324_1697 : (List.range' 1697 30).all (neighborCheck 30324)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30324_1727 : (List.range' 1727 26).all (neighborCheck 30324)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30324_1753 : (List.range' 1753 5).all (neighborCheck 30324)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30324_1758 : (List.range' 1758 5).all (neighborCheck 30324)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30324_1763 : (List.range' 1763 2).all (neighborCheck 30324)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30324 : (List.range' 30324 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30324 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30324_1681 partners30324_1687)
      (checked_append 1692 5 30 partners30324_1692 partners30324_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30324_1727 partners30324_1753)
      (checked_append 1758 5 2 partners30324_1758 partners30324_1763))))

theorem coverRun30324 : (List.range' 30324 1).all checkCoverage=true :=
  cornerCoverage30324
set_option maxRecDepth 20000 in
theorem coverRun30325 : (List.range' 30325 2).all checkCoverage=true := indexed_coverage_range 30325 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30327_1681 : (List.range' 1681 6).all (neighborCheck 30327)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30327_1687 : (List.range' 1687 5).all (neighborCheck 30327)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30327_1692 : (List.range' 1692 5).all (neighborCheck 30327)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30327_1697 : (List.range' 1697 30).all (neighborCheck 30327)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30327_1727 : (List.range' 1727 26).all (neighborCheck 30327)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30327_1753 : (List.range' 1753 5).all (neighborCheck 30327)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30327_1758 : (List.range' 1758 5).all (neighborCheck 30327)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30327_1763 : (List.range' 1763 2).all (neighborCheck 30327)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30327 : (List.range' 30327 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30327 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30327_1681 partners30327_1687)
      (checked_append 1692 5 30 partners30327_1692 partners30327_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30327_1727 partners30327_1753)
      (checked_append 1758 5 2 partners30327_1758 partners30327_1763))))

theorem coverRun30327 : (List.range' 30327 1).all checkCoverage=true :=
  cornerCoverage30327
set_option maxRecDepth 20000 in
theorem coverRun30328 : (List.range' 30328 2).all checkCoverage=true := indexed_coverage_range 30328 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30330_1681 : (List.range' 1681 6).all (neighborCheck 30330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30330_1687 : (List.range' 1687 5).all (neighborCheck 30330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30330_1692 : (List.range' 1692 5).all (neighborCheck 30330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30330_1697 : (List.range' 1697 30).all (neighborCheck 30330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30330_1727 : (List.range' 1727 26).all (neighborCheck 30330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30330_1753 : (List.range' 1753 5).all (neighborCheck 30330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30330_1758 : (List.range' 1758 5).all (neighborCheck 30330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30330_1763 : (List.range' 1763 2).all (neighborCheck 30330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30330 : (List.range' 30330 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30330 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30330_1681 partners30330_1687)
      (checked_append 1692 5 30 partners30330_1692 partners30330_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30330_1727 partners30330_1753)
      (checked_append 1758 5 2 partners30330_1758 partners30330_1763))))

theorem coverRun30330 : (List.range' 30330 1).all checkCoverage=true :=
  cornerCoverage30330
set_option maxRecDepth 20000 in
theorem coverRun30331 : (List.range' 30331 2).all checkCoverage=true := indexed_coverage_range 30331 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30333_1681 : (List.range' 1681 6).all (neighborCheck 30333)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30333_1687 : (List.range' 1687 5).all (neighborCheck 30333)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30333_1692 : (List.range' 1692 5).all (neighborCheck 30333)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30333_1697 : (List.range' 1697 30).all (neighborCheck 30333)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30333_1727 : (List.range' 1727 26).all (neighborCheck 30333)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30333_1753 : (List.range' 1753 5).all (neighborCheck 30333)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30333_1758 : (List.range' 1758 5).all (neighborCheck 30333)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30333_1763 : (List.range' 1763 2).all (neighborCheck 30333)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30333 : (List.range' 30333 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30333 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30333_1681 partners30333_1687)
      (checked_append 1692 5 30 partners30333_1692 partners30333_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30333_1727 partners30333_1753)
      (checked_append 1758 5 2 partners30333_1758 partners30333_1763))))

theorem coverRun30333 : (List.range' 30333 1).all checkCoverage=true :=
  cornerCoverage30333
set_option maxRecDepth 20000 in
theorem coverRun30334 : (List.range' 30334 2).all checkCoverage=true := indexed_coverage_range 30334 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar56_0 (a : Nat) (lo : 30240≤a) (hi : a<30336) : checkCoverage a=true := by
  by_cases s30318 : a<30318
  ·
    by_cases s30290 : a<30290
    ·
      by_cases s30272 : a<30272
      ·
        by_cases s30256 : a<30256
        ·
          exact List.all_eq_true.mp coverRun30240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30256 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30288 : a<30288
        ·
          exact List.all_eq_true.mp coverRun30272 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30289 : a<30289
          ·
            exact List.all_eq_true.mp coverRun30288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun30289 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30313 : a<30313
      ·
        by_cases s30306 : a<30306
        ·
          exact List.all_eq_true.mp coverRun30290 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30312 : a<30312
          ·
            exact List.all_eq_true.mp coverRun30306 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun30312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30315 : a<30315
        ·
          exact List.all_eq_true.mp coverRun30313 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30316 : a<30316
          ·
            exact List.all_eq_true.mp coverRun30315 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun30316 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s30327 : a<30327
    ·
      by_cases s30322 : a<30322
      ·
        by_cases s30319 : a<30319
        ·
          exact List.all_eq_true.mp coverRun30318 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30321 : a<30321
          ·
            exact List.all_eq_true.mp coverRun30319 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun30321 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30324 : a<30324
        ·
          exact List.all_eq_true.mp coverRun30322 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30325 : a<30325
          ·
            exact List.all_eq_true.mp coverRun30324 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun30325 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30331 : a<30331
      ·
        by_cases s30328 : a<30328
        ·
          exact List.all_eq_true.mp coverRun30327 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30330 : a<30330
          ·
            exact List.all_eq_true.mp coverRun30328 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun30330 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30333 : a<30333
        ·
          exact List.all_eq_true.mp coverRun30331 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30334 : a<30334
          ·
            exact List.all_eq_true.mp coverRun30333 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun30334 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
