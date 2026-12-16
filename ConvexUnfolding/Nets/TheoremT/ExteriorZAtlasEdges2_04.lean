module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 2, edges 1102 through 1177
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1102 : partCheck (edgeCheck 2) 1102 3=true :=
  grouped_part 2 1102 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1105 : partCheck (edgeCheck 2) 1105 22=true :=
  grouped_part 2 1105 22 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1127 : partCheck (edgeCheck 2) 1127 4=true :=
  grouped_part 2 1127 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1131 : partCheck (edgeCheck 2) 1131 3=true :=
  grouped_part 2 1131 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1134 : partCheck (edgeCheck 2) 1134 4=true :=
  grouped_part 2 1134 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1138 : partCheck (edgeCheck 2) 1138 6=true :=
  grouped_part 2 1138 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1144 : partCheck (edgeCheck 2) 1144 13=true :=
  grouped_part 2 1144 13 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1157 : partCheck (edgeCheck 2) 1157 21=true :=
  grouped_part 2 1157 21 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_2_4 (z : Nat) (hlo : 1102≤z) (hhi : z<1178) : edgeCheck 2 z=true := by
  by_cases h0 : z<1105
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1102 z (by omega) h0
  by_cases h1 : z<1127
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1105 z (by omega) h1
  by_cases h2 : z<1131
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1127 z (by omega) h2
  by_cases h3 : z<1134
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1131 z (by omega) h3
  by_cases h4 : z<1138
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1134 z (by omega) h4
  by_cases h5 : z<1144
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1138 z (by omega) h5
  by_cases h6 : z<1157
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1144 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_2_1157 z (by omega) hhi

#print axioms edgeCheck_block_2_4
end ConvexUnfolding.SectionK.ExteriorAtlas
