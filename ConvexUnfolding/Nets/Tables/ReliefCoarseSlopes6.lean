module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefCoarseProfile

/-! Fixed raw gradient comparison, reused for every decoded layout. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
set_option maxRecDepth 30000
theorem coarse_range_1440 : coarseSlopeRange 1440 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_1480 : coarseSlopeRange 1480 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_1520 : coarseSlopeRange 1520 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_1560 : coarseSlopeRange 1560 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_1600 : coarseSlopeRange 1600 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_1640 : coarseSlopeRange 1640 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
end ConvexUnfolding.SectionK.ReliefPackets
