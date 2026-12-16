module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 0, edges 155 through 227
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_155 : partCheck (edgeCheck 0) 155 3=true :=
  grouped_part 0 155 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_158 : partCheck (edgeCheck 0) 158 3=true :=
  grouped_part 0 158 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_161 : partCheck (edgeCheck 0) 161 12=true :=
  grouped_part 0 161 12 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_173 : partCheck (edgeCheck 0) 173 9=true :=
  grouped_part 0 173 9 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_182 : partCheck (edgeCheck 0) 182 35=true :=
  grouped_part 0 182 35 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_217 : partCheck (edgeCheck 0) 217 3=true :=
  grouped_part 0 217 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_220 : partCheck (edgeCheck 0) 220 4=true :=
  grouped_part 0 220 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_224 : partCheck (edgeCheck 0) 224 4=true :=
  grouped_part 0 224 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_0_1 (z : Nat) (hlo : 155≤z) (hhi : z<228) : edgeCheck 0 z=true := by
  by_cases h0 : z<158
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_155 z (by omega) h0
  by_cases h1 : z<161
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_158 z (by omega) h1
  by_cases h2 : z<173
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_161 z (by omega) h2
  by_cases h3 : z<182
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_173 z (by omega) h3
  by_cases h4 : z<217
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_182 z (by omega) h4
  by_cases h5 : z<220
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_217 z (by omega) h5
  by_cases h6 : z<224
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_220 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_0_224 z (by omega) hhi

#print axioms edgeCheck_block_0_1
end ConvexUnfolding.SectionK.ExteriorAtlas
