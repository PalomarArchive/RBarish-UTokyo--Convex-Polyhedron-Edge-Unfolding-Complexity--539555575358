module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 0, edges 361 through 1078
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_361 : partCheck (edgeCheck 0) 361 2=true :=
  grouped_part 0 361 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_363 : partCheck (edgeCheck 0) 363 2=true :=
  grouped_part 0 363 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_365 : partCheck (edgeCheck 0) 365 10=true :=
  grouped_part 0 365 10 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_375 : partCheck (edgeCheck 0) 375 192=true :=
  grouped_part 0 375 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_567 : partCheck (edgeCheck 0) 567 192=true :=
  grouped_part 0 567 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_759 : partCheck (edgeCheck 0) 759 192=true :=
  grouped_part 0 759 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_951 : partCheck (edgeCheck 0) 951 122=true :=
  grouped_part 0 951 122 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_0_1073 : partCheck (edgeCheck 0) 1073 6=true :=
  grouped_part 0 1073 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_0_5 (z : Nat) (hlo : 361≤z) (hhi : z<1079) : edgeCheck 0 z=true := by
  by_cases h0 : z<363
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_361 z (by omega) h0
  by_cases h1 : z<365
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_363 z (by omega) h1
  by_cases h2 : z<375
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_365 z (by omega) h2
  by_cases h3 : z<567
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_375 z (by omega) h3
  by_cases h4 : z<759
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_567 z (by omega) h4
  by_cases h5 : z<951
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_759 z (by omega) h5
  by_cases h6 : z<1073
  · exact partCheck_at _ _ _ edgeCheck_chunk_0_951 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_0_1073 z (by omega) hhi

#print axioms edgeCheck_block_0_5
end ConvexUnfolding.SectionK.ExteriorAtlas
