module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 4, edges 2336 through 2696
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_2336 : partCheck (edgeCheck 4) 2336 100=true :=
  grouped_part 4 2336 100 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_2436 : partCheck (edgeCheck 4) 2436 141=true :=
  grouped_part 4 2436 141 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_2577 : partCheck (edgeCheck 4) 2577 61=true :=
  grouped_part 4 2577 61 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_4_2638 : partCheck (edgeCheck 4) 2638 59=true :=
  grouped_part 4 2638 59 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_4_8 (z : Nat) (hlo : 2336≤z) (hhi : z<2697) : edgeCheck 4 z=true := by
  by_cases h0 : z<2436
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_2336 z (by omega) h0
  by_cases h1 : z<2577
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_2436 z (by omega) h1
  by_cases h2 : z<2638
  · exact partCheck_at _ _ _ edgeCheck_chunk_4_2577 z (by omega) h2
  exact partCheck_at _ _ _ edgeCheck_chunk_4_2638 z (by omega) hhi

#print axioms edgeCheck_block_4_8
end ConvexUnfolding.SectionK.ExteriorAtlas
