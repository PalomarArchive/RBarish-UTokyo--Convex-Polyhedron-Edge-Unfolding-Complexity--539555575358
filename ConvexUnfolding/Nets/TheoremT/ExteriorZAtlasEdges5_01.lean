module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 5, edges 169 through 288
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_169 : partCheck (edgeCheck 5) 169 47=true :=
  grouped_part 5 169 47 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_216 : partCheck (edgeCheck 5) 216 12=true :=
  grouped_part 5 216 12 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_228 : partCheck (edgeCheck 5) 228 24=true :=
  grouped_part 5 228 24 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_252 : partCheck (edgeCheck 5) 252 15=true :=
  grouped_part 5 252 15 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_267 : partCheck (edgeCheck 5) 267 8=true :=
  grouped_part 5 267 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_275 : partCheck (edgeCheck 5) 275 7=true :=
  grouped_part 5 275 7 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_282 : partCheck (edgeCheck 5) 282 4=true :=
  grouped_part 5 282 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_286 : partCheck (edgeCheck 5) 286 3=true :=
  grouped_part 5 286 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_5_1 (z : Nat) (hlo : 169≤z) (hhi : z<289) : edgeCheck 5 z=true := by
  by_cases h0 : z<216
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_169 z (by omega) h0
  by_cases h1 : z<228
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_216 z (by omega) h1
  by_cases h2 : z<252
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_228 z (by omega) h2
  by_cases h3 : z<267
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_252 z (by omega) h3
  by_cases h4 : z<275
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_267 z (by omega) h4
  by_cases h5 : z<282
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_275 z (by omega) h5
  by_cases h6 : z<286
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_282 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_5_286 z (by omega) hhi

#print axioms edgeCheck_block_5_1
end ConvexUnfolding.SectionK.ExteriorAtlas
