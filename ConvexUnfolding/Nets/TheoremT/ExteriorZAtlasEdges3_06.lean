module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 3, edges 1701 through 2696
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1701 : partCheck (edgeCheck 3) 1701 165=true :=
  grouped_part 3 1701 165 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1866 : partCheck (edgeCheck 3) 1866 92=true :=
  grouped_part 3 1866 92 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1958 : partCheck (edgeCheck 3) 1958 192=true :=
  grouped_part 3 1958 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_2150 : partCheck (edgeCheck 3) 2150 192=true :=
  grouped_part 3 2150 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_2342 : partCheck (edgeCheck 3) 2342 94=true :=
  grouped_part 3 2342 94 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_2436 : partCheck (edgeCheck 3) 2436 141=true :=
  grouped_part 3 2436 141 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_2577 : partCheck (edgeCheck 3) 2577 61=true :=
  grouped_part 3 2577 61 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_2638 : partCheck (edgeCheck 3) 2638 59=true :=
  grouped_part 3 2638 59 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_3_6 (z : Nat) (hlo : 1701≤z) (hhi : z<2697) : edgeCheck 3 z=true := by
  by_cases h0 : z<1866
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_1701 z (by omega) h0
  by_cases h1 : z<1958
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_1866 z (by omega) h1
  by_cases h2 : z<2150
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_1958 z (by omega) h2
  by_cases h3 : z<2342
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_2150 z (by omega) h3
  by_cases h4 : z<2436
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_2342 z (by omega) h4
  by_cases h5 : z<2577
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_2436 z (by omega) h5
  by_cases h6 : z<2638
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_2577 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_3_2638 z (by omega) hhi

#print axioms edgeCheck_block_3_6
end ConvexUnfolding.SectionK.ExteriorAtlas
