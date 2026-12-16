module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 2, edges 217 through 267
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_217 : partCheck (edgeCheck 2) 217 5=true :=
  grouped_part 2 217 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_222 : partCheck (edgeCheck 2) 222 6=true :=
  grouped_part 2 222 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_228 : partCheck (edgeCheck 2) 228 5=true :=
  grouped_part 2 228 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_233 : partCheck (edgeCheck 2) 233 10=true :=
  grouped_part 2 233 10 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_243 : partCheck (edgeCheck 2) 243 9=true :=
  grouped_part 2 243 9 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_252 : partCheck (edgeCheck 2) 252 8=true :=
  grouped_part 2 252 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_260 : partCheck (edgeCheck 2) 260 5=true :=
  grouped_part 2 260 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_265 : partCheck (edgeCheck 2) 265 3=true :=
  grouped_part 2 265 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_2_1 (z : Nat) (hlo : 217≤z) (hhi : z<268) : edgeCheck 2 z=true := by
  by_cases h0 : z<222
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_217 z (by omega) h0
  by_cases h1 : z<228
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_222 z (by omega) h1
  by_cases h2 : z<233
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_228 z (by omega) h2
  by_cases h3 : z<243
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_233 z (by omega) h3
  by_cases h4 : z<252
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_243 z (by omega) h4
  by_cases h5 : z<260
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_252 z (by omega) h5
  by_cases h6 : z<265
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_260 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_2_265 z (by omega) hhi

#print axioms edgeCheck_block_2_1
end ConvexUnfolding.SectionK.ExteriorAtlas
