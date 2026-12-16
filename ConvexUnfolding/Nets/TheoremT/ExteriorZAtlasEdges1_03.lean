module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 1, edges 270 through 336
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_270 : partCheck (edgeCheck 1) 270 3=true :=
  grouped_part 1 270 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_273 : partCheck (edgeCheck 1) 273 2=true :=
  grouped_part 1 273 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_275 : partCheck (edgeCheck 1) 275 4=true :=
  grouped_part 1 275 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_279 : partCheck (edgeCheck 1) 279 4=true :=
  grouped_part 1 279 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_283 : partCheck (edgeCheck 1) 283 4=true :=
  grouped_part 1 283 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_287 : partCheck (edgeCheck 1) 287 4=true :=
  grouped_part 1 287 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_291 : partCheck (edgeCheck 1) 291 44=true :=
  grouped_part 1 291 44 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_335 : partCheck (edgeCheck 1) 335 2=true :=
  grouped_part 1 335 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_1_3 (z : Nat) (hlo : 270≤z) (hhi : z<337) : edgeCheck 1 z=true := by
  by_cases h0 : z<273
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_270 z (by omega) h0
  by_cases h1 : z<275
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_273 z (by omega) h1
  by_cases h2 : z<279
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_275 z (by omega) h2
  by_cases h3 : z<283
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_279 z (by omega) h3
  by_cases h4 : z<287
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_283 z (by omega) h4
  by_cases h5 : z<291
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_287 z (by omega) h5
  by_cases h6 : z<335
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_291 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_1_335 z (by omega) hhi

#print axioms edgeCheck_block_1_3
end ConvexUnfolding.SectionK.ExteriorAtlas
