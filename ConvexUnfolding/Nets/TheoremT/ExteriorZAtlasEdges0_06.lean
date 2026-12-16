module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 0, edges 1079 through 1126
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1079 : partCheck (edgeCheck 0) 1079 4=true :=
  grouped_part 0 1079 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1083 : partCheck (edgeCheck 0) 1083 4=true :=
  grouped_part 0 1083 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1087 : partCheck (edgeCheck 0) 1087 4=true :=
  grouped_part 0 1087 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1091 : partCheck (edgeCheck 0) 1091 4=true :=
  grouped_part 0 1091 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1095 : partCheck (edgeCheck 0) 1095 5=true :=
  grouped_part 0 1095 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1100 : partCheck (edgeCheck 0) 1100 5=true :=
  grouped_part 0 1100 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1105 : partCheck (edgeCheck 0) 1105 6=true :=
  grouped_part 0 1105 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1111 : partCheck (edgeCheck 0) 1111 16=true :=
  grouped_part 0 1111 16 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_0_6 (z : Nat) (hlo : 1079≤z) (hhi : z<1127) : edgeCheck 0 z=true := by
  by_cases h0 : z<1083
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1079 z (by omega) h0
  by_cases h1 : z<1087
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1083 z (by omega) h1
  by_cases h2 : z<1091
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1087 z (by omega) h2
  by_cases h3 : z<1095
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1091 z (by omega) h3
  by_cases h4 : z<1100
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1095 z (by omega) h4
  by_cases h5 : z<1105
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1100 z (by omega) h5
  by_cases h6 : z<1111
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_1105 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_0_1111 z (by omega) hhi

#print axioms edgeCheck_block_0_6
end ConvexUnfolding.SectionK.ExteriorAtlas
