module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 3, edges 271 through 299
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_271 : partCheck (edgeCheck 3) 271 5=true :=
  grouped_part 3 271 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_276 : partCheck (edgeCheck 3) 276 3=true :=
  grouped_part 3 276 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_279 : partCheck (edgeCheck 3) 279 3=true :=
  grouped_part 3 279 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_282 : partCheck (edgeCheck 3) 282 3=true :=
  grouped_part 3 282 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_285 : partCheck (edgeCheck 3) 285 3=true :=
  grouped_part 3 285 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_288 : partCheck (edgeCheck 3) 288 3=true :=
  grouped_part 3 288 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_291 : partCheck (edgeCheck 3) 291 4=true :=
  grouped_part 3 291 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_295 : partCheck (edgeCheck 3) 295 5=true :=
  grouped_part 3 295 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_3_2 (z : Nat) (hlo : 271≤z) (hhi : z<300) : edgeCheck 3 z=true := by
  by_cases h0 : z<276
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_271 z (by omega) h0
  by_cases h1 : z<279
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_276 z (by omega) h1
  by_cases h2 : z<282
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_279 z (by omega) h2
  by_cases h3 : z<285
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_282 z (by omega) h3
  by_cases h4 : z<288
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_285 z (by omega) h4
  by_cases h5 : z<291
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_288 z (by omega) h5
  by_cases h6 : z<295
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_291 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_3_295 z (by omega) hhi

#print axioms edgeCheck_block_3_2
end ConvexUnfolding.SectionK.ExteriorAtlas
