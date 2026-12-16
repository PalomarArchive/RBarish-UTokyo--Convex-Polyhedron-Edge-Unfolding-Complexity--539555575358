module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 3, edges 1122 through 1700
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1122 : partCheck (edgeCheck 3) 1122 15=true :=
  grouped_part 3 1122 15 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1137 : partCheck (edgeCheck 3) 1137 11=true :=
  grouped_part 3 1137 11 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1148 : partCheck (edgeCheck 3) 1148 5=true :=
  grouped_part 3 1148 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1153 : partCheck (edgeCheck 3) 1153 21=true :=
  grouped_part 3 1153 21 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1174 : partCheck (edgeCheck 3) 1174 77=true :=
  grouped_part 3 1174 77 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1251 : partCheck (edgeCheck 3) 1251 192=true :=
  grouped_part 3 1251 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1443 : partCheck (edgeCheck 3) 1443 137=true :=
  grouped_part 3 1443 137 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_1580 : partCheck (edgeCheck 3) 1580 121=true :=
  grouped_part 3 1580 121 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_3_5 (z : Nat) (hlo : 1122≤z) (hhi : z<1701) : edgeCheck 3 z=true := by
  by_cases h0 : z<1137
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_1122 z (by omega) h0
  by_cases h1 : z<1148
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_1137 z (by omega) h1
  by_cases h2 : z<1153
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_1148 z (by omega) h2
  by_cases h3 : z<1174
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_1153 z (by omega) h3
  by_cases h4 : z<1251
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_1174 z (by omega) h4
  by_cases h5 : z<1443
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_1251 z (by omega) h5
  by_cases h6 : z<1580
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_1443 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_3_1580 z (by omega) hhi

#print axioms edgeCheck_block_3_5
end ConvexUnfolding.SectionK.ExteriorAtlas
