module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 2, edges 268 through 360
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_268 : partCheck (edgeCheck 2) 268 3=true :=
  grouped_part 2 268 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_271 : partCheck (edgeCheck 2) 271 3=true :=
  grouped_part 2 271 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_274 : partCheck (edgeCheck 2) 274 7=true :=
  grouped_part 2 274 7 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_281 : partCheck (edgeCheck 2) 281 12=true :=
  grouped_part 2 281 12 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_293 : partCheck (edgeCheck 2) 293 10=true :=
  grouped_part 2 293 10 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_303 : partCheck (edgeCheck 2) 303 38=true :=
  grouped_part 2 303 38 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_341 : partCheck (edgeCheck 2) 341 12=true :=
  grouped_part 2 341 12 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_353 : partCheck (edgeCheck 2) 353 8=true :=
  grouped_part 2 353 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_2_2 (z : Nat) (hlo : 268≤z) (hhi : z<361) : edgeCheck 2 z=true := by
  by_cases h0 : z<271
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_268 z (by omega) h0
  by_cases h1 : z<274
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_271 z (by omega) h1
  by_cases h2 : z<281
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_274 z (by omega) h2
  by_cases h3 : z<293
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_281 z (by omega) h3
  by_cases h4 : z<303
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_293 z (by omega) h4
  by_cases h5 : z<341
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_303 z (by omega) h5
  by_cases h6 : z<353
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_341 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_2_353 z (by omega) hhi

#print axioms edgeCheck_block_2_2
end ConvexUnfolding.SectionK.ExteriorAtlas
