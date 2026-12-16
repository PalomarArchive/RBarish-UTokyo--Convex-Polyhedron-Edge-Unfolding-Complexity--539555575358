module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 3, edges 203 through 270
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_203 : partCheck (edgeCheck 3) 203 5=true :=
  grouped_part 3 203 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_208 : partCheck (edgeCheck 3) 208 5=true :=
  grouped_part 3 208 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_213 : partCheck (edgeCheck 3) 213 15=true :=
  grouped_part 3 213 15 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_228 : partCheck (edgeCheck 3) 228 8=true :=
  grouped_part 3 228 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_236 : partCheck (edgeCheck 3) 236 6=true :=
  grouped_part 3 236 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_242 : partCheck (edgeCheck 3) 242 10=true :=
  grouped_part 3 242 10 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_252 : partCheck (edgeCheck 3) 252 14=true :=
  grouped_part 3 252 14 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_266 : partCheck (edgeCheck 3) 266 5=true :=
  grouped_part 3 266 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_3_1 (z : Nat) (hlo : 203≤z) (hhi : z<271) : edgeCheck 3 z=true := by
  by_cases h0 : z<208
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_203 z (by omega) h0
  by_cases h1 : z<213
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_208 z (by omega) h1
  by_cases h2 : z<228
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_213 z (by omega) h2
  by_cases h3 : z<236
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_228 z (by omega) h3
  by_cases h4 : z<242
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_236 z (by omega) h4
  by_cases h5 : z<252
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_242 z (by omega) h5
  by_cases h6 : z<266
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_252 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_3_266 z (by omega) hhi

#print axioms edgeCheck_block_3_1
end ConvexUnfolding.SectionK.ExteriorAtlas
