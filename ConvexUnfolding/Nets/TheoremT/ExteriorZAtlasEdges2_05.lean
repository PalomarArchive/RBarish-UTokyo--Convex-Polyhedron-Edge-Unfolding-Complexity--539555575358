module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 2, edges 1178 through 2500
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1178 : partCheck (edgeCheck 2) 1178 192=true :=
  grouped_part 2 1178 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1370 : partCheck (edgeCheck 2) 1370 192=true :=
  grouped_part 2 1370 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1562 : partCheck (edgeCheck 2) 1562 129=true :=
  grouped_part 2 1562 129 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1691 : partCheck (edgeCheck 2) 1691 64=true :=
  grouped_part 2 1691 64 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1755 : partCheck (edgeCheck 2) 1755 170=true :=
  grouped_part 2 1755 170 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1925 : partCheck (edgeCheck 2) 1925 192=true :=
  grouped_part 2 1925 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_2117 : partCheck (edgeCheck 2) 2117 192=true :=
  grouped_part 2 2117 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_2309 : partCheck (edgeCheck 2) 2309 192=true :=
  grouped_part 2 2309 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_2_5 (z : Nat) (hlo : 1178≤z) (hhi : z<2501) : edgeCheck 2 z=true := by
  by_cases h0 : z<1370
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1178 z (by omega) h0
  by_cases h1 : z<1562
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1370 z (by omega) h1
  by_cases h2 : z<1691
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1562 z (by omega) h2
  by_cases h3 : z<1755
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1691 z (by omega) h3
  by_cases h4 : z<1925
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1755 z (by omega) h4
  by_cases h5 : z<2117
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1925 z (by omega) h5
  by_cases h6 : z<2309
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_2117 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_2_2309 z (by omega) hhi

#print axioms edgeCheck_block_2_5
end ConvexUnfolding.SectionK.ExteriorAtlas
