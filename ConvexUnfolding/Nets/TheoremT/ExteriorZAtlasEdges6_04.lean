module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 6, edges 385 through 910
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_385 : partCheck (edgeCheck 6) 385 7=true :=
  grouped_part 6 385 7 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_392 : partCheck (edgeCheck 6) 392 56=true :=
  grouped_part 6 392 56 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_448 : partCheck (edgeCheck 6) 448 15=true :=
  grouped_part 6 448 15 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_463 : partCheck (edgeCheck 6) 463 138=true :=
  grouped_part 6 463 138 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_601 : partCheck (edgeCheck 6) 601 44=true :=
  grouped_part 6 601 44 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_645 : partCheck (edgeCheck 6) 645 137=true :=
  grouped_part 6 645 137 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_782 : partCheck (edgeCheck 6) 782 17=true :=
  grouped_part 6 782 17 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_799 : partCheck (edgeCheck 6) 799 112=true :=
  grouped_part 6 799 112 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_6_4 (z : Nat) (hlo : 385≤z) (hhi : z<911) : edgeCheck 6 z=true := by
  by_cases h0 : z<392
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_385 z (by omega) h0
  by_cases h1 : z<448
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_392 z (by omega) h1
  by_cases h2 : z<463
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_448 z (by omega) h2
  by_cases h3 : z<601
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_463 z (by omega) h3
  by_cases h4 : z<645
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_601 z (by omega) h4
  by_cases h5 : z<782
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_645 z (by omega) h5
  by_cases h6 : z<799
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_782 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_6_799 z (by omega) hhi

#print axioms edgeCheck_block_6_4
end ConvexUnfolding.SectionK.ExteriorAtlas
