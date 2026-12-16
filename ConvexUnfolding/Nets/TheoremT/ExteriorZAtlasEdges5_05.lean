module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 5, edges 1178 through 2539
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1178 : partCheck (edgeCheck 5) 1178 192=true :=
  grouped_part 5 1178 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1370 : partCheck (edgeCheck 5) 1370 192=true :=
  grouped_part 5 1370 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1562 : partCheck (edgeCheck 5) 1562 192=true :=
  grouped_part 5 1562 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1754 : partCheck (edgeCheck 5) 1754 192=true :=
  grouped_part 5 1754 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1946 : partCheck (edgeCheck 5) 1946 192=true :=
  grouped_part 5 1946 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_2138 : partCheck (edgeCheck 5) 2138 192=true :=
  grouped_part 5 2138 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_2330 : partCheck (edgeCheck 5) 2330 94=true :=
  grouped_part 5 2330 94 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_2424 : partCheck (edgeCheck 5) 2424 116=true :=
  grouped_part 5 2424 116 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_5_5 (z : Nat) (hlo : 1178≤z) (hhi : z<2540) : edgeCheck 5 z=true := by
  by_cases h0 : z<1370
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1178 z (by omega) h0
  by_cases h1 : z<1562
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1370 z (by omega) h1
  by_cases h2 : z<1754
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1562 z (by omega) h2
  by_cases h3 : z<1946
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1754 z (by omega) h3
  by_cases h4 : z<2138
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1946 z (by omega) h4
  by_cases h5 : z<2330
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_2138 z (by omega) h5
  by_cases h6 : z<2424
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_2330 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_5_2424 z (by omega) hhi

#print axioms edgeCheck_block_5_5
end ConvexUnfolding.SectionK.ExteriorAtlas
