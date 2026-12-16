module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 6, edges 911 through 2356
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_911 : partCheck (edgeCheck 6) 911 102=true :=
  grouped_part 6 911 102 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_1013 : partCheck (edgeCheck 6) 1013 192=true :=
  grouped_part 6 1013 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_1205 : partCheck (edgeCheck 6) 1205 192=true :=
  grouped_part 6 1205 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_1397 : partCheck (edgeCheck 6) 1397 192=true :=
  grouped_part 6 1397 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_1589 : partCheck (edgeCheck 6) 1589 192=true :=
  grouped_part 6 1589 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_1781 : partCheck (edgeCheck 6) 1781 192=true :=
  grouped_part 6 1781 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_1973 : partCheck (edgeCheck 6) 1973 192=true :=
  grouped_part 6 1973 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_2165 : partCheck (edgeCheck 6) 2165 192=true :=
  grouped_part 6 2165 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_6_5 (z : Nat) (hlo : 911≤z) (hhi : z<2357) : edgeCheck 6 z=true := by
  by_cases h0 : z<1013
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_911 z (by omega) h0
  by_cases h1 : z<1205
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_1013 z (by omega) h1
  by_cases h2 : z<1397
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_1205 z (by omega) h2
  by_cases h3 : z<1589
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_1397 z (by omega) h3
  by_cases h4 : z<1781
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_1589 z (by omega) h4
  by_cases h5 : z<1973
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_1781 z (by omega) h5
  by_cases h6 : z<2165
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_1973 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_6_2165 z (by omega) hhi

#print axioms edgeCheck_block_6_5
end ConvexUnfolding.SectionK.ExteriorAtlas
