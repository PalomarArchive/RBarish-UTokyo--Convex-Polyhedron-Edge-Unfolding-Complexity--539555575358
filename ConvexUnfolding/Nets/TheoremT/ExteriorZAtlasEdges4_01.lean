module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 4, edges 174 through 238
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_174 : partCheck (edgeCheck 4) 174 25=true :=
  grouped_part 4 174 25 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_199 : partCheck (edgeCheck 4) 199 4=true :=
  grouped_part 4 199 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_203 : partCheck (edgeCheck 4) 203 5=true :=
  grouped_part 4 203 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_208 : partCheck (edgeCheck 4) 208 5=true :=
  grouped_part 4 208 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_213 : partCheck (edgeCheck 4) 213 9=true :=
  grouped_part 4 213 9 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_222 : partCheck (edgeCheck 4) 222 7=true :=
  grouped_part 4 222 7 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_229 : partCheck (edgeCheck 4) 229 6=true :=
  grouped_part 4 229 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_235 : partCheck (edgeCheck 4) 235 4=true :=
  grouped_part 4 235 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_4_1 (z : Nat) (hlo : 174≤z) (hhi : z<239) : edgeCheck 4 z=true := by
  by_cases h0 : z<199
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_174 z (by omega) h0
  by_cases h1 : z<203
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_199 z (by omega) h1
  by_cases h2 : z<208
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_203 z (by omega) h2
  by_cases h3 : z<213
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_208 z (by omega) h3
  by_cases h4 : z<222
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_213 z (by omega) h4
  by_cases h5 : z<229
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_222 z (by omega) h5
  by_cases h6 : z<235
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_229 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_4_235 z (by omega) hhi

#print axioms edgeCheck_block_4_1
end ConvexUnfolding.SectionK.ExteriorAtlas
