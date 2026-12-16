module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarData

@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Tiny
set_option maxRecDepth 16000 in
theorem sc1050 : slopeChunk 1050 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc1065 : slopeChunk 1065 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc1080 : slopeChunk 1080 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc1095 : slopeChunk 1095 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc1110 : slopeChunk 1110 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
end ConvexUnfolding.SectionK.ReliefPackets.Tiny
