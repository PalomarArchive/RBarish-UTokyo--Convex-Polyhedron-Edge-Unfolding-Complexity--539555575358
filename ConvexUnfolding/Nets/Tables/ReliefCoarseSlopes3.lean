module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefCoarseProfile

/-! Fixed raw gradient comparison, reused for every decoded layout. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
set_option maxRecDepth 30000
theorem coarse_range_720 : coarseSlopeRange 720 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_760 : coarseSlopeRange 760 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_800 : coarseSlopeRange 800 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_840 : coarseSlopeRange 840 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_880 : coarseSlopeRange 880 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
theorem coarse_range_920 : coarseSlopeRange 920 40=true := by rw [coarseSlopeRange, ← Winding.Lookup.coarseSlopeCheckF_eq]; decide +kernel
end ConvexUnfolding.SectionK.ReliefPackets
