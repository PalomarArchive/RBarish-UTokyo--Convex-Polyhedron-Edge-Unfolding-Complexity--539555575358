module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 4, edges 0 through 173
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_0 : partCheck (edgeCheck 4) 0 81=true :=
  grouped_part 4 0 81 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_81 : partCheck (edgeCheck 4) 81 16=true :=
  grouped_part 4 81 16 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_97 : partCheck (edgeCheck 4) 97 4=true :=
  grouped_part 4 97 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_101 : partCheck (edgeCheck 4) 101 6=true :=
  grouped_part 4 101 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_107 : partCheck (edgeCheck 4) 107 5=true :=
  grouped_part 4 107 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_112 : partCheck (edgeCheck 4) 112 39=true :=
  grouped_part 4 112 39 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_151 : partCheck (edgeCheck 4) 151 11=true :=
  grouped_part 4 151 11 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_162 : partCheck (edgeCheck 4) 162 12=true :=
  grouped_part 4 162 12 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_4_0 (z : Nat) (hlo : 0≤z) (hhi : z<174) : edgeCheck 4 z=true := by
  by_cases h0 : z<81
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_0 z (by omega) h0
  by_cases h1 : z<97
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_81 z (by omega) h1
  by_cases h2 : z<101
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_97 z (by omega) h2
  by_cases h3 : z<107
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_101 z (by omega) h3
  by_cases h4 : z<112
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_107 z (by omega) h4
  by_cases h5 : z<151
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_112 z (by omega) h5
  by_cases h6 : z<162
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_151 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_4_162 z (by omega) hhi

#print axioms edgeCheck_block_4_0
end ConvexUnfolding.SectionK.ExteriorAtlas
