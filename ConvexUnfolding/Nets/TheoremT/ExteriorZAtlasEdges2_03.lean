module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 2, edges 361 through 1101
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_361 : partCheck (edgeCheck 2) 361 192=true :=
  grouped_part 2 361 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_553 : partCheck (edgeCheck 2) 553 192=true :=
  grouped_part 2 553 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_745 : partCheck (edgeCheck 2) 745 192=true :=
  grouped_part 2 745 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_937 : partCheck (edgeCheck 2) 937 144=true :=
  grouped_part 2 937 144 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1081 : partCheck (edgeCheck 2) 1081 11=true :=
  grouped_part 2 1081 11 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1092 : partCheck (edgeCheck 2) 1092 3=true :=
  grouped_part 2 1092 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1095 : partCheck (edgeCheck 2) 1095 3=true :=
  grouped_part 2 1095 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_1098 : partCheck (edgeCheck 2) 1098 4=true :=
  grouped_part 2 1098 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_2_3 (z : Nat) (hlo : 361≤z) (hhi : z<1102) : edgeCheck 2 z=true := by
  by_cases h0 : z<553
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_361 z (by omega) h0
  by_cases h1 : z<745
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_553 z (by omega) h1
  by_cases h2 : z<937
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_745 z (by omega) h2
  by_cases h3 : z<1081
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_937 z (by omega) h3
  by_cases h4 : z<1092
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1081 z (by omega) h4
  by_cases h5 : z<1095
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1092 z (by omega) h5
  by_cases h6 : z<1098
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_1095 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_2_1098 z (by omega) hhi

#print axioms edgeCheck_block_2_3
end ConvexUnfolding.SectionK.ExteriorAtlas
