module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 1, edges 228 through 269
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_228 : partCheck (edgeCheck 1) 228 5=true :=
  grouped_part 1 228 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_233 : partCheck (edgeCheck 1) 233 13=true :=
  grouped_part 1 233 13 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_246 : partCheck (edgeCheck 1) 246 7=true :=
  grouped_part 1 246 7 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_253 : partCheck (edgeCheck 1) 253 7=true :=
  grouped_part 1 253 7 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_260 : partCheck (edgeCheck 1) 260 4=true :=
  grouped_part 1 260 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_264 : partCheck (edgeCheck 1) 264 2=true :=
  grouped_part 1 264 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_266 : partCheck (edgeCheck 1) 266 2=true :=
  grouped_part 1 266 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_268 : partCheck (edgeCheck 1) 268 2=true :=
  grouped_part 1 268 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_1_2 (z : Nat) (hlo : 228≤z) (hhi : z<270) : edgeCheck 1 z=true := by
  by_cases h0 : z<233
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_228 z (by omega) h0
  by_cases h1 : z<246
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_233 z (by omega) h1
  by_cases h2 : z<253
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_246 z (by omega) h2
  by_cases h3 : z<260
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_253 z (by omega) h3
  by_cases h4 : z<264
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_260 z (by omega) h4
  by_cases h5 : z<266
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_264 z (by omega) h5
  by_cases h6 : z<268
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_266 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_1_268 z (by omega) hhi

#print axioms edgeCheck_block_1_2
end ConvexUnfolding.SectionK.ExteriorAtlas
