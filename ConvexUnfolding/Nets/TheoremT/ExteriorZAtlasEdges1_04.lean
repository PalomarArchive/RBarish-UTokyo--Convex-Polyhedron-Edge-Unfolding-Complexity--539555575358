module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 1, edges 337 through 357
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_337 : partCheck (edgeCheck 1) 337 3=true :=
  grouped_part 1 337 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_340 : partCheck (edgeCheck 1) 340 3=true :=
  grouped_part 1 340 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_343 : partCheck (edgeCheck 1) 343 3=true :=
  grouped_part 1 343 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_346 : partCheck (edgeCheck 1) 346 3=true :=
  grouped_part 1 346 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_349 : partCheck (edgeCheck 1) 349 3=true :=
  grouped_part 1 349 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_352 : partCheck (edgeCheck 1) 352 2=true :=
  grouped_part 1 352 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_354 : partCheck (edgeCheck 1) 354 2=true :=
  grouped_part 1 354 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_356 : partCheck (edgeCheck 1) 356 2=true :=
  grouped_part 1 356 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_1_4 (z : Nat) (hlo : 337≤z) (hhi : z<358) : edgeCheck 1 z=true := by
  by_cases h0 : z<340
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_337 z (by omega) h0
  by_cases h1 : z<343
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_340 z (by omega) h1
  by_cases h2 : z<346
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_343 z (by omega) h2
  by_cases h3 : z<349
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_346 z (by omega) h3
  by_cases h4 : z<352
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_349 z (by omega) h4
  by_cases h5 : z<354
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_352 z (by omega) h5
  by_cases h6 : z<356
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_354 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_1_356 z (by omega) hhi

#print axioms edgeCheck_block_1_4
end ConvexUnfolding.SectionK.ExteriorAtlas
