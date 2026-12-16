module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarData

@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Tiny
set_option maxRecDepth 16000 in
theorem sc1425 : slopeChunk 1425 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc1440 : slopeChunk 1440 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc1455 : slopeChunk 1455 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc1470 : slopeChunk 1470 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc1485 : slopeChunk 1485 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
end ConvexUnfolding.SectionK.ReliefPackets.Tiny
