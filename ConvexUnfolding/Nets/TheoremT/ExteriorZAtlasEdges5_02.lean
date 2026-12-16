module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 5, edges 289 through 557
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_289 : partCheck (edgeCheck 5) 289 14=true :=
  grouped_part 5 289 14 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_303 : partCheck (edgeCheck 5) 303 36=true :=
  grouped_part 5 303 36 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_339 : partCheck (edgeCheck 5) 339 6=true :=
  grouped_part 5 339 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_345 : partCheck (edgeCheck 5) 345 6=true :=
  grouped_part 5 345 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_351 : partCheck (edgeCheck 5) 351 5=true :=
  grouped_part 5 351 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_356 : partCheck (edgeCheck 5) 356 5=true :=
  grouped_part 5 356 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_361 : partCheck (edgeCheck 5) 361 5=true :=
  grouped_part 5 361 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_366 : partCheck (edgeCheck 5) 366 192=true :=
  grouped_part 5 366 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_5_2 (z : Nat) (hlo : 289≤z) (hhi : z<558) : edgeCheck 5 z=true := by
  by_cases h0 : z<303
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_289 z (by omega) h0
  by_cases h1 : z<339
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_303 z (by omega) h1
  by_cases h2 : z<345
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_339 z (by omega) h2
  by_cases h3 : z<351
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_345 z (by omega) h3
  by_cases h4 : z<356
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_351 z (by omega) h4
  by_cases h5 : z<361
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_356 z (by omega) h5
  by_cases h6 : z<366
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_361 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_5_366 z (by omega) hhi

#print axioms edgeCheck_block_5_2
end ConvexUnfolding.SectionK.ExteriorAtlas
