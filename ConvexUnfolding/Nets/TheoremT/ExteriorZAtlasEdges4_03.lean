module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 4, edges 282 through 300
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_282 : partCheck (edgeCheck 4) 282 2=true :=
  grouped_part 4 282 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_284 : partCheck (edgeCheck 4) 284 2=true :=
  grouped_part 4 284 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_286 : partCheck (edgeCheck 4) 286 2=true :=
  grouped_part 4 286 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_288 : partCheck (edgeCheck 4) 288 2=true :=
  grouped_part 4 288 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_290 : partCheck (edgeCheck 4) 290 2=true :=
  grouped_part 4 290 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_292 : partCheck (edgeCheck 4) 292 3=true :=
  grouped_part 4 292 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_295 : partCheck (edgeCheck 4) 295 3=true :=
  grouped_part 4 295 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_298 : partCheck (edgeCheck 4) 298 3=true :=
  grouped_part 4 298 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_4_3 (z : Nat) (hlo : 282≤z) (hhi : z<301) : edgeCheck 4 z=true := by
  by_cases h0 : z<284
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_282 z (by omega) h0
  by_cases h1 : z<286
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_284 z (by omega) h1
  by_cases h2 : z<288
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_286 z (by omega) h2
  by_cases h3 : z<290
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_288 z (by omega) h3
  by_cases h4 : z<292
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_290 z (by omega) h4
  by_cases h5 : z<295
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_292 z (by omega) h5
  by_cases h6 : z<298
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_295 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_4_298 z (by omega) hhi

#print axioms edgeCheck_block_4_3
end ConvexUnfolding.SectionK.ExteriorAtlas
