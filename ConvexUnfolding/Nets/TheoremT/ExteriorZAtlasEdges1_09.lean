module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 1, edges 1916 through 2696
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1916 : partCheck (edgeCheck 1) 1916 166=true :=
  grouped_part 1 1916 166 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_2082 : partCheck (edgeCheck 1) 2082 178=true :=
  grouped_part 1 2082 178 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_2260 : partCheck (edgeCheck 1) 2260 148=true :=
  grouped_part 1 2260 148 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_2408 : partCheck (edgeCheck 1) 2408 22=true :=
  grouped_part 1 2408 22 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_2430 : partCheck (edgeCheck 1) 2430 112=true :=
  grouped_part 1 2430 112 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_2542 : partCheck (edgeCheck 1) 2542 102=true :=
  grouped_part 1 2542 102 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_2644 : partCheck (edgeCheck 1) 2644 53=true :=
  grouped_part 1 2644 53 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_1_9 (z : Nat) (hlo : 1916≤z) (hhi : z<2697) : edgeCheck 1 z=true := by
  by_cases h0 : z<2082
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_1916 z (by omega) h0
  by_cases h1 : z<2260
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_2082 z (by omega) h1
  by_cases h2 : z<2408
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_2260 z (by omega) h2
  by_cases h3 : z<2430
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_2408 z (by omega) h3
  by_cases h4 : z<2542
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_2430 z (by omega) h4
  by_cases h5 : z<2644
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_2542 z (by omega) h5
  exact partCheck_at _ _ _ edgeCheck_chunk_1_2644 z (by omega) hhi

#print axioms edgeCheck_block_1_9
end ConvexUnfolding.SectionK.ExteriorAtlas
