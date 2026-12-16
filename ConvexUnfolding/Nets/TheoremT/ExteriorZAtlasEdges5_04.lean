module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 5, edges 1101 through 1177
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1101 : partCheck (edgeCheck 5) 1101 26=true :=
  grouped_part 5 1101 26 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1127 : partCheck (edgeCheck 5) 1127 10=true :=
  grouped_part 5 1127 10 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1137 : partCheck (edgeCheck 5) 1137 6=true :=
  grouped_part 5 1137 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1143 : partCheck (edgeCheck 5) 1143 4=true :=
  grouped_part 5 1143 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1147 : partCheck (edgeCheck 5) 1147 11=true :=
  grouped_part 5 1147 11 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1158 : partCheck (edgeCheck 5) 1158 5=true :=
  grouped_part 5 1158 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1163 : partCheck (edgeCheck 5) 1163 5=true :=
  grouped_part 5 1163 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_1168 : partCheck (edgeCheck 5) 1168 10=true :=
  grouped_part 5 1168 10 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_5_4 (z : Nat) (hlo : 1101≤z) (hhi : z<1178) : edgeCheck 5 z=true := by
  by_cases h0 : z<1127
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1101 z (by omega) h0
  by_cases h1 : z<1137
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1127 z (by omega) h1
  by_cases h2 : z<1143
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1137 z (by omega) h2
  by_cases h3 : z<1147
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1143 z (by omega) h3
  by_cases h4 : z<1158
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1147 z (by omega) h4
  by_cases h5 : z<1163
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1158 z (by omega) h5
  by_cases h6 : z<1168
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_1163 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_5_1168 z (by omega) hhi

#print axioms edgeCheck_block_5_4
end ConvexUnfolding.SectionK.ExteriorAtlas
