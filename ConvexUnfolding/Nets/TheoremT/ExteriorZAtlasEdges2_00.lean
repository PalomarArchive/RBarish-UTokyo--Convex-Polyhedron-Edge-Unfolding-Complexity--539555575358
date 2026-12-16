module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 2, edges 0 through 216
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_0 : partCheck (edgeCheck 2) 0 94=true :=
  grouped_part 2 0 94 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_94 : partCheck (edgeCheck 2) 94 54=true :=
  grouped_part 2 94 54 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_148 : partCheck (edgeCheck 2) 148 8=true :=
  grouped_part 2 148 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_156 : partCheck (edgeCheck 2) 156 13=true :=
  grouped_part 2 156 13 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_169 : partCheck (edgeCheck 2) 169 4=true :=
  grouped_part 2 169 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_173 : partCheck (edgeCheck 2) 173 5=true :=
  grouped_part 2 173 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_178 : partCheck (edgeCheck 2) 178 5=true :=
  grouped_part 2 178 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_183 : partCheck (edgeCheck 2) 183 34=true :=
  grouped_part 2 183 34 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_2_0 (z : Nat) (hlo : 0≤z) (hhi : z<217) : edgeCheck 2 z=true := by
  by_cases h0 : z<94
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_0 z (by omega) h0
  by_cases h1 : z<148
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_94 z (by omega) h1
  by_cases h2 : z<156
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_148 z (by omega) h2
  by_cases h3 : z<169
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_156 z (by omega) h3
  by_cases h4 : z<173
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_169 z (by omega) h4
  by_cases h5 : z<178
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_173 z (by omega) h5
  by_cases h6 : z<183
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_178 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_2_183 z (by omega) hhi

#print axioms edgeCheck_block_2_0
end ConvexUnfolding.SectionK.ExteriorAtlas
