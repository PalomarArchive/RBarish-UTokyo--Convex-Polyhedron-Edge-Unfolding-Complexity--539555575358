module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 0, edges 1127 through 1171
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1127 : partCheck (edgeCheck 0) 1127 3=true :=
  grouped_part 0 1127 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1130 : partCheck (edgeCheck 0) 1130 4=true :=
  grouped_part 0 1130 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1134 : partCheck (edgeCheck 0) 1134 4=true :=
  grouped_part 0 1134 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1138 : partCheck (edgeCheck 0) 1138 4=true :=
  grouped_part 0 1138 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1142 : partCheck (edgeCheck 0) 1142 4=true :=
  grouped_part 0 1142 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1146 : partCheck (edgeCheck 0) 1146 11=true :=
  grouped_part 0 1146 11 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1157 : partCheck (edgeCheck 0) 1157 8=true :=
  grouped_part 0 1157 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1165 : partCheck (edgeCheck 0) 1165 7=true :=
  grouped_part 0 1165 7 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_0_7 (z : Nat) (hlo : 1127≤z) (hhi : z<1172) : edgeCheck 0 z=true := by
  by_cases h0 : z<1130
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1127 z (by omega) h0
  by_cases h1 : z<1134
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1130 z (by omega) h1
  by_cases h2 : z<1138
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1134 z (by omega) h2
  by_cases h3 : z<1142
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1138 z (by omega) h3
  by_cases h4 : z<1146
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1142 z (by omega) h4
  by_cases h5 : z<1157
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1146 z (by omega) h5
  by_cases h6 : z<1165
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1157 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_0_1165 z (by omega) hhi

#print axioms edgeCheck_block_0_7
end ConvexUnfolding.SectionK.ExteriorAtlas
