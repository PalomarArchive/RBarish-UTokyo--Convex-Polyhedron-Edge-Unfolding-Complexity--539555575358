module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 6, edges 121 through 307
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_121 : partCheck (edgeCheck 6) 121 9=true :=
  grouped_part 6 121 9 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_130 : partCheck (edgeCheck 6) 130 7=true :=
  grouped_part 6 130 7 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_137 : partCheck (edgeCheck 6) 137 49=true :=
  grouped_part 6 137 49 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_186 : partCheck (edgeCheck 6) 186 3=true :=
  grouped_part 6 186 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_189 : partCheck (edgeCheck 6) 189 4=true :=
  grouped_part 6 189 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_193 : partCheck (edgeCheck 6) 193 4=true :=
  grouped_part 6 193 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_197 : partCheck (edgeCheck 6) 197 34=true :=
  grouped_part 6 197 34 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_231 : partCheck (edgeCheck 6) 231 77=true :=
  grouped_part 6 231 77 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_6_2 (z : Nat) (hlo : 121≤z) (hhi : z<308) : edgeCheck 6 z=true := by
  by_cases h0 : z<130
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_121 z (by omega) h0
  by_cases h1 : z<137
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_130 z (by omega) h1
  by_cases h2 : z<186
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_137 z (by omega) h2
  by_cases h3 : z<189
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_186 z (by omega) h3
  by_cases h4 : z<193
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_189 z (by omega) h4
  by_cases h5 : z<197
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_193 z (by omega) h5
  by_cases h6 : z<231
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_197 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_6_231 z (by omega) hhi

#print axioms edgeCheck_block_6_2
end ConvexUnfolding.SectionK.ExteriorAtlas
