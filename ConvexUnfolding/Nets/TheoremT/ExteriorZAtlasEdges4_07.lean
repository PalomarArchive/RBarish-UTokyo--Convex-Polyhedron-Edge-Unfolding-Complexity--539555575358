module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 4, edges 1177 through 2335
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1177 : partCheck (edgeCheck 4) 1177 63=true :=
  grouped_part 4 1177 63 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1240 : partCheck (edgeCheck 4) 1240 192=true :=
  grouped_part 4 1240 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1432 : partCheck (edgeCheck 4) 1432 147=true :=
  grouped_part 4 1432 147 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1579 : partCheck (edgeCheck 4) 1579 118=true :=
  grouped_part 4 1579 118 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1697 : partCheck (edgeCheck 4) 1697 166=true :=
  grouped_part 4 1697 166 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1863 : partCheck (edgeCheck 4) 1863 89=true :=
  grouped_part 4 1863 89 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1952 : partCheck (edgeCheck 4) 1952 192=true :=
  grouped_part 4 1952 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_2144 : partCheck (edgeCheck 4) 2144 192=true :=
  grouped_part 4 2144 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_4_7 (z : Nat) (hlo : 1177≤z) (hhi : z<2336) : edgeCheck 4 z=true := by
  by_cases h0 : z<1240
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1177 z (by omega) h0
  by_cases h1 : z<1432
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1240 z (by omega) h1
  by_cases h2 : z<1579
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1432 z (by omega) h2
  by_cases h3 : z<1697
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1579 z (by omega) h3
  by_cases h4 : z<1863
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1697 z (by omega) h4
  by_cases h5 : z<1952
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1863 z (by omega) h5
  by_cases h6 : z<2144
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1952 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_4_2144 z (by omega) hhi

#print axioms edgeCheck_block_4_7
end ConvexUnfolding.SectionK.ExteriorAtlas
