module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarData

@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Tiny
set_option maxRecDepth 16000 in
theorem sc1200 : slopeChunk 1200 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc1215 : slopeChunk 1215 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc1230 : slopeChunk 1230 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc1245 : slopeChunk 1245 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc1260 : slopeChunk 1260 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
end ConvexUnfolding.SectionK.ReliefPackets.Tiny
