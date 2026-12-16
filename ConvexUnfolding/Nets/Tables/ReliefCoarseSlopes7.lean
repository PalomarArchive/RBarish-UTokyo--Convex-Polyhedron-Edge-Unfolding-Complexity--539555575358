module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefCoarseProfile

/-! Fixed raw gradient comparison, reused for every decoded layout. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
set_option maxRecDepth 30000
theorem coarse_range_1680 : coarseSlopeRange 1680 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_1720 : coarseSlopeRange 1720 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_1760 : coarseSlopeRange 1760 37=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
end ConvexUnfolding.SectionK.ReliefPackets
