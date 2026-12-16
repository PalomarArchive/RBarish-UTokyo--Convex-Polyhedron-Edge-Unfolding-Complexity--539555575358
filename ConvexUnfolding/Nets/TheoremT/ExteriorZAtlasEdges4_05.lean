module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 4, edges 377 through 1096
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_377 : partCheck (edgeCheck 4) 377 192=true :=
  grouped_part 4 377 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_569 : partCheck (edgeCheck 4) 569 192=true :=
  grouped_part 4 569 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_761 : partCheck (edgeCheck 4) 761 192=true :=
  grouped_part 4 761 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_953 : partCheck (edgeCheck 4) 953 120=true :=
  grouped_part 4 953 120 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1073 : partCheck (edgeCheck 4) 1073 6=true :=
  grouped_part 4 1073 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1079 : partCheck (edgeCheck 4) 1079 6=true :=
  grouped_part 4 1079 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1085 : partCheck (edgeCheck 4) 1085 6=true :=
  grouped_part 4 1085 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_1091 : partCheck (edgeCheck 4) 1091 6=true :=
  grouped_part 4 1091 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_4_5 (z : Nat) (hlo : 377≤z) (hhi : z<1097) : edgeCheck 4 z=true := by
  by_cases h0 : z<569
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_377 z (by omega) h0
  by_cases h1 : z<761
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_569 z (by omega) h1
  by_cases h2 : z<953
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_761 z (by omega) h2
  by_cases h3 : z<1073
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_953 z (by omega) h3
  by_cases h4 : z<1079
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1073 z (by omega) h4
  by_cases h5 : z<1085
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1079 z (by omega) h5
  by_cases h6 : z<1091
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_1085 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_4_1091 z (by omega) hhi

#print axioms edgeCheck_block_4_5
end ConvexUnfolding.SectionK.ExteriorAtlas
