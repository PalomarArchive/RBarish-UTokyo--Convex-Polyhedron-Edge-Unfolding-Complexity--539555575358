module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 1, edges 1111 through 1165
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1111 : partCheck (edgeCheck 1) 1111 16=true :=
  grouped_part 1 1111 16 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1127 : partCheck (edgeCheck 1) 1127 4=true :=
  grouped_part 1 1127 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1131 : partCheck (edgeCheck 1) 1131 4=true :=
  grouped_part 1 1131 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1135 : partCheck (edgeCheck 1) 1135 4=true :=
  grouped_part 1 1135 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1139 : partCheck (edgeCheck 1) 1139 4=true :=
  grouped_part 1 1139 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1143 : partCheck (edgeCheck 1) 1143 4=true :=
  grouped_part 1 1143 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1147 : partCheck (edgeCheck 1) 1147 11=true :=
  grouped_part 1 1147 11 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1158 : partCheck (edgeCheck 1) 1158 8=true :=
  grouped_part 1 1158 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_1_7 (z : Nat) (hlo : 1111≤z) (hhi : z<1166) : edgeCheck 1 z=true := by
  by_cases h0 : z<1127
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_1111 z (by omega) h0
  by_cases h1 : z<1131
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_1127 z (by omega) h1
  by_cases h2 : z<1135
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_1131 z (by omega) h2
  by_cases h3 : z<1139
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_1135 z (by omega) h3
  by_cases h4 : z<1143
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_1139 z (by omega) h4
  by_cases h5 : z<1147
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_1143 z (by omega) h5
  by_cases h6 : z<1158
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_1147 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_1_1158 z (by omega) hhi

#print axioms edgeCheck_block_1_7
end ConvexUnfolding.SectionK.ExteriorAtlas
