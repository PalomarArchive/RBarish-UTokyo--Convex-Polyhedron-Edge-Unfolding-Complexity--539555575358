module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 4, edges 1097 through 1176
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1097 : partCheck (edgeCheck 4) 1097 6=true :=
  grouped_part 4 1097 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1103 : partCheck (edgeCheck 4) 1103 10=true :=
  grouped_part 4 1103 10 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1113 : partCheck (edgeCheck 4) 1113 5=true :=
  grouped_part 4 1113 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1118 : partCheck (edgeCheck 4) 1118 12=true :=
  grouped_part 4 1118 12 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1130 : partCheck (edgeCheck 4) 1130 13=true :=
  grouped_part 4 1130 13 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1143 : partCheck (edgeCheck 4) 1143 7=true :=
  grouped_part 4 1143 7 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1150 : partCheck (edgeCheck 4) 1150 4=true :=
  grouped_part 4 1150 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1154 : partCheck (edgeCheck 4) 1154 23=true :=
  grouped_part 4 1154 23 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_4_6 (z : Nat) (hlo : 1097≤z) (hhi : z<1177) : edgeCheck 4 z=true := by
  by_cases h0 : z<1103
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1097 z (by omega) h0
  by_cases h1 : z<1113
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1103 z (by omega) h1
  by_cases h2 : z<1118
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1113 z (by omega) h2
  by_cases h3 : z<1130
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1118 z (by omega) h3
  by_cases h4 : z<1143
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1130 z (by omega) h4
  by_cases h5 : z<1150
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1143 z (by omega) h5
  by_cases h6 : z<1154
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1150 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_4_1154 z (by omega) hhi

#print axioms edgeCheck_block_4_6
end ConvexUnfolding.SectionK.ExteriorAtlas
