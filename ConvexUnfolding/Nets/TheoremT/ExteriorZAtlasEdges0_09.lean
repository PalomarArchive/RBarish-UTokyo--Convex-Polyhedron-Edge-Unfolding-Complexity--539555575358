module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 0, edges 2073 through 2696
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_2073 : partCheck (edgeCheck 0) 2073 178=true :=
  grouped_part 0 2073 178 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_2251 : partCheck (edgeCheck 0) 2251 151=true :=
  grouped_part 0 2251 151 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_2402 : partCheck (edgeCheck 0) 2402 27=true :=
  grouped_part 0 2402 27 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_2429 : partCheck (edgeCheck 0) 2429 110=true :=
  grouped_part 0 2429 110 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_2539 : partCheck (edgeCheck 0) 2539 93=true :=
  grouped_part 0 2539 93 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_2632 : partCheck (edgeCheck 0) 2632 65=true :=
  grouped_part 0 2632 65 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_0_9 (z : Nat) (hlo : 2073≤z) (hhi : z<2697) : edgeCheck 0 z=true := by
  by_cases h0 : z<2251
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_2073 z (by omega) h0
  by_cases h1 : z<2402
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_2251 z (by omega) h1
  by_cases h2 : z<2429
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_2402 z (by omega) h2
  by_cases h3 : z<2539
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_2429 z (by omega) h3
  by_cases h4 : z<2632
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_2539 z (by omega) h4
  exact partCheck_at _ _ _ edgeCheck_chunk_0_2632 z (by omega) hhi

#print axioms edgeCheck_block_0_9
end ConvexUnfolding.SectionK.ExteriorAtlas
