module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarData

@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Tiny
set_option maxRecDepth 16000 in
theorem sc600 : slopeChunk 600 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc615 : slopeChunk 615 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc630 : slopeChunk 630 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc645 : slopeChunk 645 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc660 : slopeChunk 660 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
end ConvexUnfolding.SectionK.ReliefPackets.Tiny
