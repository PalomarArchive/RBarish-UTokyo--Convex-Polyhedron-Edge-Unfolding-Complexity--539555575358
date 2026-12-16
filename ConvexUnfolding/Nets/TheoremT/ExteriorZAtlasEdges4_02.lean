module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 4, edges 239 through 281
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_239 : partCheck (edgeCheck 4) 239 5=true :=
  grouped_part 4 239 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_244 : partCheck (edgeCheck 4) 244 15=true :=
  grouped_part 4 244 15 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_259 : partCheck (edgeCheck 4) 259 8=true :=
  grouped_part 4 259 8 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_267 : partCheck (edgeCheck 4) 267 4=true :=
  grouped_part 4 267 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_271 : partCheck (edgeCheck 4) 271 4=true :=
  grouped_part 4 271 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_275 : partCheck (edgeCheck 4) 275 3=true :=
  grouped_part 4 275 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_278 : partCheck (edgeCheck 4) 278 2=true :=
  grouped_part 4 278 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_280 : partCheck (edgeCheck 4) 280 2=true :=
  grouped_part 4 280 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_4_2 (z : Nat) (hlo : 239≤z) (hhi : z<282) : edgeCheck 4 z=true := by
  by_cases h0 : z<244
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_239 z (by omega) h0
  by_cases h1 : z<259
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_244 z (by omega) h1
  by_cases h2 : z<267
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_259 z (by omega) h2
  by_cases h3 : z<271
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_267 z (by omega) h3
  by_cases h4 : z<275
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_271 z (by omega) h4
  by_cases h5 : z<278
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_275 z (by omega) h5
  by_cases h6 : z<280
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_278 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_4_280 z (by omega) hhi

#print axioms edgeCheck_block_4_2
end ConvexUnfolding.SectionK.ExteriorAtlas
