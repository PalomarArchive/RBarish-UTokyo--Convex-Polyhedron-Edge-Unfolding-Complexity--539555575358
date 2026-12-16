module
public import ConvexUnfolding.Nets.Tables.ReliefLookupPair
public import ConvexUnfolding.Nets.Tables.ReliefIndexedCorners
public import ConvexUnfolding.Nets.Tables.ReliefContactCoverageCheck
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem coverRun14568 : (List.range' 14568 12).all checkCoverage=true := indexed_coverage_range 14568 12 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar26_4 (a : Nat) (lo : 14568≤a) (hi : a<14580) : checkCoverage a=true := by
  exact List.all_eq_true.mp coverRun14568 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
