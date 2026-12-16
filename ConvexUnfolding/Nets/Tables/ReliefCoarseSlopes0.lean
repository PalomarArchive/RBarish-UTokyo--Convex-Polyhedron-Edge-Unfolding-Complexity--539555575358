module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefCoarseProfile

/-! Fixed raw gradient comparison, reused for every decoded layout. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
set_option maxRecDepth 30000
theorem coarse_range_0 : coarseSlopeRange 0 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_40 : coarseSlopeRange 40 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_80 : coarseSlopeRange 80 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_120 : coarseSlopeRange 120 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_160 : coarseSlopeRange 160 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_200 : coarseSlopeRange 200 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
end ConvexUnfolding.SectionK.ReliefPackets
