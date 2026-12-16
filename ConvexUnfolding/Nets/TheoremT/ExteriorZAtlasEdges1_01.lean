module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 1, edges 155 through 227
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_155 : partCheck (edgeCheck 1) 155 3=true :=
  grouped_part 1 155 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_158 : partCheck (edgeCheck 1) 158 3=true :=
  grouped_part 1 158 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_161 : partCheck (edgeCheck 1) 161 12=true :=
  grouped_part 1 161 12 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_173 : partCheck (edgeCheck 1) 173 9=true :=
  grouped_part 1 173 9 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_182 : partCheck (edgeCheck 1) 182 35=true :=
  grouped_part 1 182 35 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_217 : partCheck (edgeCheck 1) 217 3=true :=
  grouped_part 1 217 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_220 : partCheck (edgeCheck 1) 220 4=true :=
  grouped_part 1 220 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_224 : partCheck (edgeCheck 1) 224 4=true :=
  grouped_part 1 224 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_1_1 (z : Nat) (hlo : 155≤z) (hhi : z<228) : edgeCheck 1 z=true := by
  by_cases h0 : z<158
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_155 z (by omega) h0
  by_cases h1 : z<161
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_158 z (by omega) h1
  by_cases h2 : z<173
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_161 z (by omega) h2
  by_cases h3 : z<182
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_173 z (by omega) h3
  by_cases h4 : z<217
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_182 z (by omega) h4
  by_cases h5 : z<220
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_217 z (by omega) h5
  by_cases h6 : z<224
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_220 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_1_224 z (by omega) hhi

#print axioms edgeCheck_block_1_1
end ConvexUnfolding.SectionK.ExteriorAtlas
