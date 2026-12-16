module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 1, edges 358 through 1072
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_358 : partCheck (edgeCheck 1) 358 3=true :=
  grouped_part 1 358 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_361 : partCheck (edgeCheck 1) 361 2=true :=
  grouped_part 1 361 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_363 : partCheck (edgeCheck 1) 363 2=true :=
  grouped_part 1 363 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_365 : partCheck (edgeCheck 1) 365 11=true :=
  grouped_part 1 365 11 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_376 : partCheck (edgeCheck 1) 376 192=true :=
  grouped_part 1 376 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_568 : partCheck (edgeCheck 1) 568 192=true :=
  grouped_part 1 568 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_760 : partCheck (edgeCheck 1) 760 192=true :=
  grouped_part 1 760 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_952 : partCheck (edgeCheck 1) 952 121=true :=
  grouped_part 1 952 121 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_1_5 (z : Nat) (hlo : 358≤z) (hhi : z<1073) : edgeCheck 1 z=true := by
  by_cases h0 : z<361
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_358 z (by omega) h0
  by_cases h1 : z<363
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_361 z (by omega) h1
  by_cases h2 : z<365
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_363 z (by omega) h2
  by_cases h3 : z<376
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_365 z (by omega) h3
  by_cases h4 : z<568
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_376 z (by omega) h4
  by_cases h5 : z<760
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_568 z (by omega) h5
  by_cases h6 : z<952
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_760 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_1_952 z (by omega) hhi

#print axioms edgeCheck_block_1_5
end ConvexUnfolding.SectionK.ExteriorAtlas
