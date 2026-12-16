module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 3, edges 760 through 1121
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_760 : partCheck (edgeCheck 3) 760 192=true :=
  grouped_part 3 760 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_952 : partCheck (edgeCheck 3) 952 121=true :=
  grouped_part 3 952 121 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1073 : partCheck (edgeCheck 3) 1073 7=true :=
  grouped_part 3 1073 7 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1080 : partCheck (edgeCheck 3) 1080 8=true :=
  grouped_part 3 1080 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1088 : partCheck (edgeCheck 3) 1088 8=true :=
  grouped_part 3 1088 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1096 : partCheck (edgeCheck 3) 1096 8=true :=
  grouped_part 3 1096 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1104 : partCheck (edgeCheck 3) 1104 11=true :=
  grouped_part 3 1104 11 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1115 : partCheck (edgeCheck 3) 1115 7=true :=
  grouped_part 3 1115 7 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_3_4 (z : Nat) (hlo : 760≤z) (hhi : z<1122) : edgeCheck 3 z=true := by
  by_cases h0 : z<952
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_760 z (by omega) h0
  by_cases h1 : z<1073
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_952 z (by omega) h1
  by_cases h2 : z<1080
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_1073 z (by omega) h2
  by_cases h3 : z<1088
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_1080 z (by omega) h3
  by_cases h4 : z<1096
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_1088 z (by omega) h4
  by_cases h5 : z<1104
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_1096 z (by omega) h5
  by_cases h6 : z<1115
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_1104 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_3_1115 z (by omega) hhi

#print axioms edgeCheck_block_3_4
end ConvexUnfolding.SectionK.ExteriorAtlas
