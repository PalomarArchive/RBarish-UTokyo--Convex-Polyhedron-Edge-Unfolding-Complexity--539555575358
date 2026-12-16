module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarData

@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Tiny
set_option maxRecDepth 16000 in
theorem sc750 : slopeChunk 750 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc765 : slopeChunk 765 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc780 : slopeChunk 780 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc795 : slopeChunk 795 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
theorem sc810 : slopeChunk 810 15=true := by rw [slopeChunk, ← Winding.Lookup.slopeCheckF_eq]; decide +kernel
end ConvexUnfolding.SectionK.ReliefPackets.Tiny
