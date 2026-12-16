module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefCoarseProfile

/-! Fixed raw gradient comparison, reused for every decoded layout. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
set_option maxRecDepth 30000
theorem coarse_range_480 : coarseSlopeRange 480 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_520 : coarseSlopeRange 520 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_560 : coarseSlopeRange 560 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_600 : coarseSlopeRange 600 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_640 : coarseSlopeRange 640 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_680 : coarseSlopeRange 680 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
end ConvexUnfolding.SectionK.ReliefPackets
