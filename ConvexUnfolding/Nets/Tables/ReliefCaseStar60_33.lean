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
private theorem cornerBlock32935 : (List.range' 32935 2).all checkCoverage=true := indexed_coverage_range 32935 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32937_14240 : (List.range' 14240 5).all (neighborCheck 32937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32937_14245 : (List.range' 14245 5).all (neighborCheck 32937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32937_14250 : (List.range' 14250 2).all (neighborCheck 32937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32937 : (List.range' 32937 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32937 14240 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14240 5 7
    partners32937_14240
    (checked_append 14245 5 2 partners32937_14245 partners32937_14250)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32938 : (List.range' 32938 2).all checkCoverage=true := indexed_coverage_range 32938 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32935 : (List.range' 32935 5).all checkCoverage=true :=
  (checked_append 32935 2 3
    cornerBlock32935
    (checked_append 32937 1 2 cornerCoverage32937 cornerBlock32938))
theorem coverageStar60_33 (a : Nat) (lo : 32935≤a) (hi : a<32940) : checkCoverage a=true := by
  exact List.all_eq_true.mp coverRun32935 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
