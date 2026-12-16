module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 4, edges 301 through 376
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_301 : partCheck (edgeCheck 4) 301 3=true :=
  grouped_part 4 301 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_304 : partCheck (edgeCheck 4) 304 3=true :=
  grouped_part 4 304 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_307 : partCheck (edgeCheck 4) 307 34=true :=
  grouped_part 4 307 34 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_341 : partCheck (edgeCheck 4) 341 8=true :=
  grouped_part 4 341 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_349 : partCheck (edgeCheck 4) 349 10=true :=
  grouped_part 4 349 10 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_359 : partCheck (edgeCheck 4) 359 9=true :=
  grouped_part 4 359 9 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_368 : partCheck (edgeCheck 4) 368 4=true :=
  grouped_part 4 368 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_372 : partCheck (edgeCheck 4) 372 5=true :=
  grouped_part 4 372 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_4_4 (z : Nat) (hlo : 301≤z) (hhi : z<377) : edgeCheck 4 z=true := by
  by_cases h0 : z<304
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_301 z (by omega) h0
  by_cases h1 : z<307
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_304 z (by omega) h1
  by_cases h2 : z<341
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_307 z (by omega) h2
  by_cases h3 : z<349
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_341 z (by omega) h3
  by_cases h4 : z<359
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_349 z (by omega) h4
  by_cases h5 : z<368
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_359 z (by omega) h5
  by_cases h6 : z<372
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_368 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_4_372 z (by omega) hhi

#print axioms edgeCheck_block_4_4
end ConvexUnfolding.SectionK.ExteriorAtlas
