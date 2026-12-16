module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 0, edges 272 through 338
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_272 : partCheck (edgeCheck 0) 272 2=true :=
  grouped_part 0 272 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_274 : partCheck (edgeCheck 0) 274 2=true :=
  grouped_part 0 274 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_276 : partCheck (edgeCheck 0) 276 5=true :=
  grouped_part 0 276 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_281 : partCheck (edgeCheck 0) 281 4=true :=
  grouped_part 0 281 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_285 : partCheck (edgeCheck 0) 285 4=true :=
  grouped_part 0 285 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_289 : partCheck (edgeCheck 0) 289 9=true :=
  grouped_part 0 289 9 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_298 : partCheck (edgeCheck 0) 298 38=true :=
  grouped_part 0 298 38 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_336 : partCheck (edgeCheck 0) 336 3=true :=
  grouped_part 0 336 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_0_3 (z : Nat) (hlo : 272≤z) (hhi : z<339) : edgeCheck 0 z=true := by
  by_cases h0 : z<274
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_272 z (by omega) h0
  by_cases h1 : z<276
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_274 z (by omega) h1
  by_cases h2 : z<281
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_276 z (by omega) h2
  by_cases h3 : z<285
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_281 z (by omega) h3
  by_cases h4 : z<289
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_285 z (by omega) h4
  by_cases h5 : z<298
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_289 z (by omega) h5
  by_cases h6 : z<336
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_298 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_0_336 z (by omega) hhi

#print axioms edgeCheck_block_0_3
end ConvexUnfolding.SectionK.ExteriorAtlas
