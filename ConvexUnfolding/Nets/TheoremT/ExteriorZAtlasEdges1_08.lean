module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 1, edges 1166 through 1915
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1166 : partCheck (edgeCheck 1) 1166 8=true :=
  grouped_part 1 1166 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1174 : partCheck (edgeCheck 1) 1174 7=true :=
  grouped_part 1 1174 7 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1181 : partCheck (edgeCheck 1) 1181 60=true :=
  grouped_part 1 1181 60 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1241 : partCheck (edgeCheck 1) 1241 166=true :=
  grouped_part 1 1241 166 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1407 : partCheck (edgeCheck 1) 1407 132=true :=
  grouped_part 1 1407 132 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1539 : partCheck (edgeCheck 1) 1539 182=true :=
  grouped_part 1 1539 182 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1721 : partCheck (edgeCheck 1) 1721 42=true :=
  grouped_part 1 1721 42 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_1763 : partCheck (edgeCheck 1) 1763 153=true :=
  grouped_part 1 1763 153 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_1_8 (z : Nat) (hlo : 1166≤z) (hhi : z<1916) : edgeCheck 1 z=true := by
  by_cases h0 : z<1174
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_1166 z (by omega) h0
  by_cases h1 : z<1181
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_1174 z (by omega) h1
  by_cases h2 : z<1241
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_1181 z (by omega) h2
  by_cases h3 : z<1407
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_1241 z (by omega) h3
  by_cases h4 : z<1539
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_1407 z (by omega) h4
  by_cases h5 : z<1721
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_1539 z (by omega) h5
  by_cases h6 : z<1763
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_1721 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_1_1763 z (by omega) hhi

#print axioms edgeCheck_block_1_8
end ConvexUnfolding.SectionK.ExteriorAtlas
