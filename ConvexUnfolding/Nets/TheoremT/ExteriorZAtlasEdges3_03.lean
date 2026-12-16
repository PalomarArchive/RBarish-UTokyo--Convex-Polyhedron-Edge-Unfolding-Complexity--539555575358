module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 3, edges 300 through 759
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_300 : partCheck (edgeCheck 3) 300 5=true :=
  grouped_part 3 300 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_305 : partCheck (edgeCheck 3) 305 35=true :=
  grouped_part 3 305 35 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_340 : partCheck (edgeCheck 3) 340 11=true :=
  grouped_part 3 340 11 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_351 : partCheck (edgeCheck 3) 351 14=true :=
  grouped_part 3 351 14 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_365 : partCheck (edgeCheck 3) 365 5=true :=
  grouped_part 3 365 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_370 : partCheck (edgeCheck 3) 370 6=true :=
  grouped_part 3 370 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_376 : partCheck (edgeCheck 3) 376 192=true :=
  grouped_part 3 376 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_3_568 : partCheck (edgeCheck 3) 568 192=true :=
  grouped_part 3 568 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_3_3 (z : Nat) (hlo : 300≤z) (hhi : z<760) : edgeCheck 3 z=true := by
  by_cases h0 : z<305
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_300 z (by omega) h0
  by_cases h1 : z<340
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_305 z (by omega) h1
  by_cases h2 : z<351
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_340 z (by omega) h2
  by_cases h3 : z<365
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_351 z (by omega) h3
  by_cases h4 : z<370
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_365 z (by omega) h4
  by_cases h5 : z<376
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_370 z (by omega) h5
  by_cases h6 : z<568
  · exact partCheck_at _ _ _ edgeCheck_chunk_3_376 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_3_568 z (by omega) hhi

#print axioms edgeCheck_block_3_3
end ConvexUnfolding.SectionK.ExteriorAtlas
