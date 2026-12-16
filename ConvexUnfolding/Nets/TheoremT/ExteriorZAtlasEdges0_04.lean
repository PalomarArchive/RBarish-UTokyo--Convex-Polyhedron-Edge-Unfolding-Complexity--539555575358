module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 0, edges 339 through 360
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_339 : partCheck (edgeCheck 0) 339 3=true :=
  grouped_part 0 339 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_342 : partCheck (edgeCheck 0) 342 3=true :=
  grouped_part 0 342 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_345 : partCheck (edgeCheck 0) 345 3=true :=
  grouped_part 0 345 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_348 : partCheck (edgeCheck 0) 348 3=true :=
  grouped_part 0 348 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_351 : partCheck (edgeCheck 0) 351 3=true :=
  grouped_part 0 351 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_354 : partCheck (edgeCheck 0) 354 2=true :=
  grouped_part 0 354 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_356 : partCheck (edgeCheck 0) 356 2=true :=
  grouped_part 0 356 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_358 : partCheck (edgeCheck 0) 358 3=true :=
  grouped_part 0 358 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_0_4 (z : Nat) (hlo : 339≤z) (hhi : z<361) : edgeCheck 0 z=true := by
  by_cases h0 : z<342
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_339 z (by omega) h0
  by_cases h1 : z<345
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_342 z (by omega) h1
  by_cases h2 : z<348
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_345 z (by omega) h2
  by_cases h3 : z<351
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_348 z (by omega) h3
  by_cases h4 : z<354
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_351 z (by omega) h4
  by_cases h5 : z<356
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_354 z (by omega) h5
  by_cases h6 : z<358
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_356 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_0_358 z (by omega) hhi

#print axioms edgeCheck_block_0_4
end ConvexUnfolding.SectionK.ExteriorAtlas
