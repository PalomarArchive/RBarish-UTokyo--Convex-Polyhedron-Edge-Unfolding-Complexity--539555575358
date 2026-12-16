module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 5, edges 0 through 168
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_0 : partCheck (edgeCheck 5) 0 83=true :=
  grouped_part 5 0 83 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_83 : partCheck (edgeCheck 5) 83 8=true :=
  grouped_part 5 83 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_91 : partCheck (edgeCheck 5) 91 14=true :=
  grouped_part 5 91 14 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_105 : partCheck (edgeCheck 5) 105 44=true :=
  grouped_part 5 105 44 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_149 : partCheck (edgeCheck 5) 149 3=true :=
  grouped_part 5 149 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_152 : partCheck (edgeCheck 5) 152 3=true :=
  grouped_part 5 152 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_155 : partCheck (edgeCheck 5) 155 3=true :=
  grouped_part 5 155 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_158 : partCheck (edgeCheck 5) 158 11=true :=
  grouped_part 5 158 11 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_5_0 (z : Nat) (hlo : 0≤z) (hhi : z<169) : edgeCheck 5 z=true := by
  by_cases h0 : z<83
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_0 z (by omega) h0
  by_cases h1 : z<91
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_83 z (by omega) h1
  by_cases h2 : z<105
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_91 z (by omega) h2
  by_cases h3 : z<149
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_105 z (by omega) h3
  by_cases h4 : z<152
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_149 z (by omega) h4
  by_cases h5 : z<155
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_152 z (by omega) h5
  by_cases h6 : z<158
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_155 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_5_158 z (by omega) hhi

#print axioms edgeCheck_block_5_0
end ConvexUnfolding.SectionK.ExteriorAtlas
